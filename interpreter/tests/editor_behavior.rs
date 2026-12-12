//! Execute workspace.feature with the real controller, document and child
//! processes. Only the toolkit is replaced, so these scenarios need no display.
#[path = "../src/editor/desktop.rs"]
mod desktop;
#[path = "../src/editor/document.rs"]
mod document;
#[path = "../src/editor/session.rs"]
mod session;

use desktop::Editor;
use risp_interpreter::{HostIo, ProcessHost};
use std::{
    fs,
    path::PathBuf,
    thread,
    time::{Duration, Instant},
};

mod widgets {
    use std::cell::{Cell, RefCell};
    #[derive(Default)]
    pub struct Widgets {
        pub selection: Cell<(usize, usize)>,
        pub draft: RefCell<String>,
        pub pending: RefCell<String>,
        pub output: RefCell<String>,
        pub review: RefCell<String>,
        pub notation: RefCell<String>,
        pub mode: Cell<i32>,
        pub confirmation: Cell<Option<bool>>,
        pub selected: Cell<Option<String>>,
    }
    impl Widgets {
        pub fn open(_: String, _: String) -> Result<Self, std::ffi::NulError> {
            Ok(Self {
                notation: RefCell::new("source".into()),
                ..Self::default()
            })
        }
        pub fn source(&self) -> String {
            self.draft.borrow().clone()
        }
        pub fn set_source(&self, s: &str) {
            self.draft.replace(s.into());
        }
        pub fn input(&self) -> String {
            self.pending.borrow().clone()
        }
        pub fn set_input(&self, s: &str) {
            self.pending.replace(s.into());
        }
        pub fn clear_output(&self) {
            self.output.borrow_mut().clear();
        }
        pub fn append(&self, s: &str) {
            self.output.borrow_mut().push_str(s);
        }
        pub fn set_review(&self, s: &str) {
            self.review.replace(s.into());
        }
        pub fn cursor(&self) -> usize {
            self.selection.get().0
        }
        pub fn select(&self, start: usize, end: usize) {
            self.selection.set((start, end));
        }
        pub fn set_review_mode(&self, _: &str) {}
        pub fn set_notation(&self, mode: &str) {
            self.notation.replace(mode.to_owned());
        }
        pub fn set_mode(&self, mode: i32) {
            self.mode.set(mode);
        }
        pub fn confirm_access(&self) -> bool {
            self.confirmation.take().expect("unexpected access prompt")
        }
        pub fn choose(&self, _: bool, _: &str) -> Option<String> {
            self.selected.take()
        }
        pub fn ask_save(&self) -> i32 {
            panic!("unexpected save prompt")
        }
        pub fn title(&self, _: &str) {}
        pub fn status(&self, _: &str) {}
        pub fn controls(&self, _: bool, _: bool) {}
        pub fn focus(&self) {}
    }
}

fn wait_for(editor: &mut Editor, condition: impl Fn(&widgets::Widgets) -> bool) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !condition(&editor.view) {
        editor.poll_session().unwrap();
        assert!(
            Instant::now() < deadline,
            "timeout, transcript {:?}, review {:?}",
            editor.view.output,
            editor.view.review
        );
        thread::sleep(Duration::from_millis(5));
    }
}

fn scenario(name: &str, steps: &[&str]) {
    let mut tmp = ProcessHost::default();
    let path = tmp.temp_file().unwrap();
    let note = tmp.temp_file().unwrap();
    let original = "(def hello () () Unit (print \"greeting\")) (hello)";
    fs::write(&path, original).unwrap();
    fs::write(&note, "original").unwrap();
    let draft = |s: &str| format!("(write-file {note:?} \"{s}\")");
    let mut editor = Editor::open(PathBuf::from(env!("CARGO_BIN_EXE_risp"))).unwrap();
    editor.view.selected.set(Some(path.clone()));
    editor.dispatch("open").unwrap();
    assert!(
        steps.first().is_some_and(|s| s.starts_with("Given ")),
        "{name}"
    );
    assert!(steps.iter().any(|s| s.starts_with("When ")), "{name}");
    assert!(steps.iter().any(|s| s.starts_with("Then ")), "{name}");
    let call = editor.view.source().rfind("hello").unwrap() + 1;
    let staged = include_str!("../../examples/generated-inc.risp");
    for &step in steps {
        eprintln!("{name} / {step}");
        match step {
            "Given a restricted session with a greeting and pending input" => {
                editor.dispatch("run").unwrap();
                wait_for(&mut editor, |v| v.output.borrow().contains("greeting"));
                editor.view.set_input("(hello)");
            }
            "Given a draft that writes a file" => {
                editor.view.set_source(&draft("approved"));
                editor.dispatch("changed").unwrap();
            }
            "When I check a draft that writes a file" => {
                editor.view.set_source(&draft("checked"));
                editor.dispatch("changed").unwrap();
                editor.dispatch("check").unwrap();
            }
            "Then the review shows the write effect" => {
                wait_for(&mut editor, |v| v.review.borrow().contains("(write-file)"));
                assert_eq!(editor.view.source(), draft("checked"));
            }
            "When I change the draft" => {
                editor.view.set_source("(unit)");
                editor.dispatch("changed").unwrap();
            }
            "When I close the review immediately" | "And I close the review immediately" => {
                editor.dispatch("hide-review").unwrap()
            }
            "Then the review is hidden" => {
                editor.poll_session().unwrap();
                assert!(editor.view.review.borrow().is_empty());
            }
            "When I decline Run with Full Access" | "When I approve Run with Full Access" => {
                editor.view.confirmation.set(Some(step.contains("approve")));
                editor.dispatch("run-full").unwrap();
                assert!(
                    editor.view.confirmation.get().is_none(),
                    "skipped access prompt"
                );
            }
            "Then the original session and my input are intact"
            | "And the original session and my input are intact" => {
                assert_eq!(editor.view.mode.get(), 1);
                assert_eq!(editor.view.input(), "(hello)");
                editor.dispatch("send").unwrap();
                wait_for(&mut editor, |v| {
                    v.output.borrow().matches("greeting").count() == 2
                });
            }
            "And the file is untouched" => {
                assert_eq!(fs::read_to_string(&note).unwrap(), "original")
            }
            "Then the full access session writes the file" => {
                assert_eq!(editor.view.mode.get(), 2);
                wait_for(&mut editor, |_| {
                    fs::read_to_string(&note).unwrap() == "approved"
                });
            }
            "When I use ordinary Run on a different draft" => {
                editor.view.set_source(&draft("denied"));
                editor.dispatch("changed").unwrap();
                editor.dispatch("run").unwrap();
                assert_eq!(editor.view.mode.get(), 1);
                wait_for(&mut editor, |v| v.mode.get() == 0);
            }
            "Then the file keeps its previous contents" => {
                assert_eq!(fs::read_to_string(&note).unwrap(), "approved")
            }
            "And the interaction shows a denial" => assert!(editor
                .view
                .output
                .borrow()
                .contains("permission denied: write-file")),
            "Given an open document" => {
                wait_for(&mut editor, |v| v.review.borrow().contains("Checked"))
            }
            "When I add an import and an unused file writer"
            | "And I add an import and an unused file writer" => {
                editor.view.set_source(&format!(
                    "(import \"std/test\" expect)\n(def unused () () Unit {})\n(print \"safe\")",
                    draft("unused")
                ));
                editor.dispatch("changed").unwrap();
            }
            "Then the overview includes the import and all possible effects" => {
                wait_for(&mut editor, |v| {
                    let r = v.review.borrow();
                    r.contains("std/test") && r.contains("Whole program  (print write-file)")
                })
            }
            "Then the previous effects disappear immediately" => {
                assert!(!editor.view.review.borrow().contains("write-file"))
            }
            "And the new overview has no effects" => wait_for(&mut editor, |v| {
                v.review.borrow().contains("Whole program  ()")
            }),
            "When I ask about whitespace" => {
                editor.view.select(0, 0);
                editor.dispatch("definition").unwrap();
            }
            "Then I see a hint about placing the cursor" => wait_for(&mut editor, |v| {
                v.review.borrow().contains("Place the cursor")
            }),
            "And the effects overview is restored" => {
                wait_for(&mut editor, |v| v.review.borrow().contains("Whole program"))
            }
            "When I jump from the greeting call" => {
                editor.view.select(call, call);
                editor.dispatch("definition").unwrap();
            }
            "Then the function name in its definition is selected" => wait_for(&mut editor, |v| {
                v.selection.get() == (5, 10) && v.review.borrow().contains("line 1")
            }),
            "When I go back" => editor.dispatch("back").unwrap(),
            "Then I am at the greeting call again" => assert_eq!(editor.view.cursor(), call),
            "When I ask about print" => {
                let pos = editor.view.source().find("print").unwrap() + 1;
                editor.view.select(pos, pos);
                editor.dispatch("explain").unwrap();
            }
            "Then I see its console behavior" => {
                wait_for(&mut editor, |v| v.review.borrow().contains("stdout"))
            }
            "When I inspect a staged draft" => {
                editor.view.set_source(staged);
                editor.dispatch("changed").unwrap();
                editor.dispatch("stages").unwrap();
            }
            "Then I see an intermediate definition and the residual program" => {
                wait_for(&mut editor, |v| {
                    let r = v.review.borrow();
                    r.contains("Stage 1")
                        && r.contains("(add x (__risp_stage_")
                        && r.contains("Residual")
                        && r.contains("(def inc")
                })
            }
            "When I switch Definitions to Blocks" | "And I switch Definitions to Blocks" => {
                editor.dispatch("blocks").unwrap();
                assert_eq!(*editor.view.notation.borrow(), "blocks");
            }
            "And Definitions still shows Blocks" => {
                assert_eq!(*editor.view.notation.borrow(), "blocks");
            }
            "And I send the retired view commands" => {
                for mode in ["dom", "hands", "ellipsis"] {
                    editor.dispatch(mode).unwrap();
                    assert_eq!(*editor.view.notation.borrow(), "blocks");
                    assert_eq!(editor.view.source(), original);
                }
            }
            "And I replace the greeting literal" => {
                // Simulate the widget's byte-range replacement in the document buffer.
                let literal = "\"greeting\"";
                let offset = editor.view.source().find(literal).unwrap();
                let mut draft = editor.view.draft.borrow_mut();
                draft.replace_range(offset..offset + literal.len(), "\"雪 (new)\"");
                drop(draft);
                editor.dispatch("changed").unwrap();
            }
            "Then the new greeting appears in the transcript before saving" => {
                wait_for(&mut editor, |v| v.output.borrow().contains("雪 (new)"));
                assert_eq!(fs::read_to_string(&path).unwrap(), original);
            }
            "When I save from Blocks" => editor.dispatch("save").unwrap(),
            "Then only the greeting literal has changed on disk" => {
                assert_eq!(
                    fs::read_to_string(&path).unwrap(),
                    original.replace("greeting", "雪 (new)")
                );
            }
            "When I select a form in the staged draft" => {
                let form = "(add x (splice () U32 (lift U32 1)))";
                let offset = staged.find(form).unwrap();
                editor.view.select(offset, offset + form.len());
            }
            "Then each notation in Definitions keeps the selected form and the staged inspector" => {
                let selection = editor.view.selection.get();
                let inspector = editor.view.review.borrow().clone();
                for mode in ["blocks", "indent", "math", "category", "source"] {
                    editor.dispatch(mode).unwrap();
                    assert_eq!(*editor.view.notation.borrow(), mode);
                    assert_eq!(*editor.view.review.borrow(), inspector);
                    assert_eq!(editor.view.selection.get(), selection);
                    assert_eq!(editor.view.source(), staged);
                }
            }
            "And my staged draft remains intact" => assert_eq!(editor.view.source(), staged),
            "When I request modules for a local import" => {
                editor.view.set_source("(import \"private.risp\" secret)");
                editor.dispatch("changed").unwrap();
                editor.dispatch("modules").unwrap();
            }
            "Then I see the dependency marked as blocked" => wait_for(&mut editor, |v| {
                let r = v.review.borrow();
                r.contains("private.risp") && r.contains("blocked") && r.contains("secret")
            }),
            "Given a draft with exponential computation" => {
                editor.view.set_source(
                    "(def work () ((n U32)) U32 (if (is-zero n) 1
                  (add (work (add n 4294967295)) (work (add n 4294967295))))) (work 45)",
                );
                editor.dispatch("changed").unwrap();
            }
            "Given a draft requesting a very large string" => {
                let part = "a".repeat(17000);
                editor.view.set_source(&format!(
                    r#"(begin (drop (string-join (string-split "{part}" "") "{part}")) (unit))"#
                ));
                editor.dispatch("changed").unwrap();
            }
            "When I use Restricted Run" => editor.dispatch("run").unwrap(),
            "Then the transcript explains the CPU limit"
            | "Then the transcript explains the memory limit" => {
                let reason = if step.contains("CPU") {
                    "CPU limit reached"
                } else {
                    "Memory limit reached"
                };
                wait_for(&mut editor, |v| {
                    v.mode.get() == 0 && !v.output.borrow().is_empty()
                });
                assert!(
                    editor.view.output.borrow().contains(reason),
                    "{:?}",
                    editor.view.output
                );
            }
            "And I can run the greeting again" => {
                editor.view.set_source("(print \"recovered\")");
                editor.dispatch("changed").unwrap();
                editor.dispatch("run").unwrap();
                wait_for(&mut editor, |v| v.output.borrow().contains("recovered"));
            }
            _ => panic!("unimplemented editor step {step}"),
        }
    }
}

#[test]
fn workspace_feature() {
    let feature = include_str!("../editor/workspace.feature");
    let mut blocks = feature.trim().split("\n\n");
    assert!(blocks.next().unwrap().starts_with("Feature: "));
    let mut count = 0;
    for block in blocks {
        let mut lines = block.lines().map(str::trim);
        let name = lines
            .next()
            .unwrap()
            .strip_prefix("Scenario: ")
            .expect("expected Scenario");
        scenario(name, &lines.collect::<Vec<_>>());
        count += 1;
    }
    assert!(count > 0);
}
