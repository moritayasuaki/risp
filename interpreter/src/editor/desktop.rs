use super::{
    document::Document,
    session::{Purpose, Session},
    widgets::Widgets,
};
use risp_interpreter::{HostIo, ProcessHost, Ready, Value};
use std::{
    env,
    path::PathBuf,
    process::ExitStatus,
    time::{Duration, Instant},
};

fn failure(purpose: Purpose, status: ExitStatus) -> String {
    if purpose != Purpose::Full {
        let reason = match status.code() {
            Some(123) => Some("Memory limit reached · 256 MiB"),
            Some(124) => Some("CPU limit reached · 5 seconds"),
            Some(125) => Some("Restricted worker stopped · isolation unavailable"),
            _ => None,
        };
        if let Some(message) = reason {
            return message.into();
        }
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            if status.signal() == Some(24) {
                return "CPU limit reached · 5 seconds".into();
            }
        }
    }
    status.to_string()
}

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SOURCE: &str = include_str!("../../editor/editor.risp");

fn string(value: Value) -> Result<String> {
    match value {
        Value::String(s) => Ok(s),
        _ => Err("expected String from editor controller".into()),
    }
}

// The review child has no interactive input. Replacing or closing this job
// drops its output receiver and private snapshot along with the process.
struct Review {
    child: Session,
    output: String,
    previous: Option<&'static str>,
    remember: bool,
}

pub(super) struct Editor {
    controller: Ready,
    pub(super) view: Widgets,
    executable: PathBuf,
    document: Option<Document>,
    saved: String,
    session: Option<Session>,
    review: Option<Review>,
    inspection: Option<&'static str>,
    pending: Option<Instant>,
    focus_offset: usize,
    history: Vec<(usize, Option<&'static str>)>,
    pub(super) closed: bool,
}

impl Editor {
    pub(super) fn open(executable: PathBuf) -> Result<Self> {
        let controller = risp_interpreter::prepare(SOURCE)?;
        let starter = string(controller.invoke("editor-startup", &[], vec![])?)?;
        let keywords = string(controller.invoke("editor-keywords", &[], vec![])?)?;
        let types = string(controller.invoke("editor-types", &[], vec![])?)?;
        let mut editor = Self {
            controller,
            view: Widgets::open(keywords, types)?,
            executable,
            document: None,
            saved: starter,
            session: None,
            review: None,
            inspection: None,
            pending: None,
            focus_offset: 0,
            history: Vec::new(),
            closed: false,
        };
        editor.view.set_source(&editor.saved);
        editor.dispatch("opened")?;
        Ok(editor)
    }

    pub(super) fn dispatch(&mut self, action: &'static str) -> Result<()> {
        let result = self.apply(action);
        self.controls();
        result
    }

    fn apply(&mut self, action: &'static str) -> Result<()> {
        let dirty = self.view.source() != self.saved;
        let requests = self.controller.invoke(
            "editor-action",
            &[],
            vec![
                Value::String(action.into()),
                Value::Bool(dirty),
                Value::Bool(self.session.is_some()),
                Value::Bool(self.session.as_ref().is_some_and(Session::accepting)),
            ],
        )?;
        let Value::List(requests) = requests else {
            return Err("expected editor command list".into());
        };
        // Dialog results never outlive an action. In particular, canceling or
        // failing a full-access run cannot grant the next run permission.
        let mut selected = None;
        let mut approved = None;
        for request in requests {
            let request = string(request)?;
            match request.as_str() {
                "choose-open" => {
                    selected = self.view.choose(false, "").map(PathBuf::from);
                    if selected.is_none() {
                        break;
                    }
                }
                "confirm-save" => match self.view.ask_save() {
                    1 => {}
                    2 if self.save(false)? => {}
                    _ => break,
                },
                "confirm-access" => {
                    let draft = self.view.source();
                    if action != "run-full"
                        || !self.view.confirm_access()
                        || draft != self.view.source()
                    {
                        break;
                    }
                    approved = Some(draft);
                }
                "load-document" => self.load(selected.take().ok_or("no document selected")?)?,
                "new-document" => {
                    self.hide_review();
                    self.document = None;
                    self.saved.clear();
                    self.view.set_source("");
                }
                "save-document" | "save-document-as" => {
                    if !self.save(request == "save-document-as")? {
                        break;
                    }
                }
                "open-review" => {
                    self.inspection = Some("check");
                    self.refresh_review();
                }
                "start-review" => self.inspect("check"),
                "inspect" => self.inspect(action),
                "go-back" => {
                    if let Some((offset, mode)) = self.history.pop() {
                        self.view.select(offset, offset);
                        match mode {
                            None => self.hide_review(),
                            Some("definition" | "explain") => {
                                self.begin_inspection("explain", false)
                            }
                            Some(m) => self.inspect(m),
                        }
                    } else {
                        self.view.status("No earlier location");
                    }
                }
                "hide-review" => self.hide_review(),
                "refresh-review" => {
                    self.refresh_review();
                    if self.session.is_some() {
                        self.view.status("Source changed · Run to refresh");
                    }
                }
                "start-session" => {
                    self.session = Some(self.spawn(Purpose::Restricted, self.view.source())?);
                    self.dispatch("started")?;
                }
                "start-full-session" => {
                    let draft = approved.take().ok_or("Full access needs confirmation")?;
                    self.session = Some(self.spawn(Purpose::Full, draft)?);
                    self.dispatch("started")?;
                }
                "stop-session" => {
                    self.session.take();
                }
                "close-input" => {
                    if let Some(s) = &mut self.session {
                        s.eof();
                    }
                }
                "send-input" => {
                    let text = self.view.input();
                    let line = self.controller.invoke(
                        "editor-send",
                        &[],
                        vec![Value::String(text.clone())],
                    )?;
                    self.session
                        .as_ref()
                        .ok_or("session ended")?
                        .send(string(line)?)?;
                    self.view.append(&format!("› {text}\n"));
                    self.view.set_input("");
                }
                "clear-interactions" => {
                    self.view.clear_output();
                    self.view.set_input("");
                }
                "refresh-title" => {
                    let name = self
                        .document
                        .as_ref()
                        .and_then(|doc| doc.path().file_name())
                        .and_then(|n| n.to_str())
                        .unwrap_or("Untitled.risp");
                    let title = self.controller.invoke(
                        "editor-title",
                        &[],
                        vec![
                            Value::String(name.into()),
                            Value::Bool(self.view.source() != self.saved),
                        ],
                    )?;
                    self.view.title(&string(title)?);
                }
                "focus-input" => {
                    self.controls();
                    self.view.focus();
                }
                "status-ready" => self.view.status("Ready"),
                "status-running" => self.view.status("Running"),
                "status-stopped" => self.view.status("Stopped"),
                "status-ended" => self.view.status("Session ended"),
                "status-input-closed" => self.view.status("Input closed"),
                "status-failed" => self.view.status("Session failed"),
                "close-window" => self.closed = true,
                other => return Err(format!("unknown editor request: {other}").into()),
            }
        }
        Ok(())
    }

    fn controls(&self) {
        self.view.controls(
            self.session.is_some(),
            self.session.as_ref().is_some_and(Session::accepting),
        );
        // A background Check must never obscure an active full-access REPL.
        self.view
            .set_mode(match self.session.as_ref().map(|s| s.purpose) {
                Some(Purpose::Full) => 2,
                Some(Purpose::Restricted) => 1,
                _ if self.review.is_some() => 3,
                _ => 0,
            });
    }
    pub(super) fn load(&mut self, path: PathBuf) -> Result<()> {
        let (doc, text) = Document::open(&self.controller, &path)?;
        self.hide_review();
        self.saved = text;
        self.document = Some(doc);
        self.view.set_source(&self.saved);
        self.dispatch("opened")
    }
    fn save(&mut self, save_as: bool) -> Result<bool> {
        let path = match (&self.document, save_as) {
            (Some(doc), false) => doc.path().to_owned(),
            _ => {
                let suggestion = self
                    .document
                    .as_ref()
                    .and_then(|doc| doc.path().to_str())
                    .unwrap_or("untitled.risp");
                let Some(selected) = self.view.choose(true, suggestion) else {
                    return Ok(false);
                };
                env::current_dir()?.join(selected)
            }
        };
        let text = self.view.source();
        let previous = self.document.as_ref().map(|doc| (doc, self.saved.as_str()));
        let next = Document::save(&self.controller, &path, text.clone(), previous)?;
        if self.document.as_ref().map(Document::path) != Some(next.path()) {
            self.refresh_review();
        }
        self.saved = text;
        self.document = Some(next);
        self.dispatch("saved")?;
        Ok(true)
    }
    fn spawn(&self, purpose: Purpose, source: String) -> Result<Session> {
        let document = match &self.document {
            Some(doc) => doc.path().to_owned(),
            None => env::current_dir()?.join("untitled.risp"),
        };
        let mut host = ProcessHost::default();
        let snapshot = host.temp_file()?;
        match self.controller.invoke_with_host(
            "editor-write",
            &[],
            vec![Value::String(snapshot.clone()), Value::String(source)],
            None,
            &mut host,
        )? {
            Value::Success(_) => (),
            Value::Failure(msg) => return Err(msg.into()),
            _ => return Err("expected a Result from editor-write".into()),
        }
        Ok(Session::start(
            &self.executable,
            &document,
            &snapshot,
            host,
            purpose,
        )?)
    }

    fn hide_review(&mut self) {
        self.pending = None;
        self.inspection = None;
        self.review.take();
        self.view.set_review("");
    }

    fn refresh_review(&mut self) {
        // Positions are only meaningful in the snapshot they came from.
        self.history.clear();
        if matches!(self.inspection, Some("definition" | "explain")) {
            self.inspection = Some("check");
        }
        if self.inspection.is_some() {
            self.defer_inspection();
        }
    }

    fn defer_inspection(&mut self) {
        self.review.take();
        self.focus_offset = self.view.cursor();
        self.pending = Some(Instant::now() + Duration::from_millis(250));
        self.view
            .set_review_mode(self.inspection.unwrap_or("check"));
        self.view.set_review("Waiting for changes…");
    }

    fn inspect(&mut self, mode: &'static str) {
        self.begin_inspection(mode, true)
    }

    fn begin_inspection(&mut self, mode: &'static str, remember: bool) {
        self.pending = None;
        self.review.take();
        // Keep the previous view until navigation succeeds. A missed or
        // cancelled lookup must not consume a Back step.
        let previous = self.inspection;
        self.inspection = Some(mode);
        self.focus_offset = self.view.cursor();
        let purpose = if mode == "check" {
            Purpose::Check
        } else {
            Purpose::Inspect(mode, self.focus_offset)
        };
        self.view.set_review_mode(mode);
        self.view.set_review("Checking…");
        let child = match self.spawn(purpose, self.view.source()) {
            Ok(s) => s,
            Err(e) => {
                self.view.set_review(&format!("Review unavailable · {e}"));
                self.inspection = previous;
                return;
            }
        };
        self.review = Some(Review {
            child,
            output: String::new(),
            previous,
            remember,
        });
    }

    fn show_review(&mut self, review: &Review) {
        let report = &review.output;
        if let Purpose::Inspect(mode @ ("definition" | "explain"), cursor) = review.child.purpose {
            let Some((header, text)) = report.split_once('\n') else {
                self.view.set_review("Invalid symbol report");
                return;
            };
            if review.remember {
                if self.history.len() >= 64 {
                    self.history.remove(0);
                }
                self.history.push((cursor, review.previous));
            }
            if mode == "definition" && self.view.cursor() == cursor {
                let mut words = header.split_ascii_whitespace();
                if let (Some("JUMP"), Some(a), Some(b), None) =
                    (words.next(), words.next(), words.next(), words.next())
                {
                    if let (Ok(start), Ok(end)) = (a.parse::<usize>(), b.parse::<usize>()) {
                        if self.view.source().get(start..end).is_some() {
                            self.view.select(start, end);
                        }
                    }
                }
            }
            self.view.set_review(text);
        } else {
            self.view.set_review(report);
        }
    }

    fn poll_review(&mut self) {
        if self.inspection == Some("ellipsis") && self.view.cursor() != self.focus_offset {
            self.defer_inspection();
        }
        if let Some(mode) = self.inspection {
            if self.pending.is_some_and(|time| time <= Instant::now()) {
                self.inspect(mode);
                self.controls();
            }
        }
        let Some(Review {
            child,
            output,
            previous,
            ..
        }) = &mut self.review
        else {
            return;
        };
        let done = child.poll(|text| output.push_str(&text));
        if output.len() > 256 * 1024 {
            self.view
                .set_review("Review exceeds 256 KiB. Check a smaller module.");
        } else {
            match done {
                Ok(None) => return,
                Ok(Some(status)) if status.success() => {
                    let review = self.review.take().unwrap();
                    self.show_review(&review);
                }
                Ok(Some(status)) => {
                    if matches!(child.purpose, Purpose::Inspect("definition" | "explain", _)) {
                        self.inspection = *previous;
                    }
                    if status.code() == Some(1) && !output.is_empty() {
                        self.view.set_review(output);
                    } else {
                        self.view.set_review(&format!(
                            "Check failed · {}\n\n{output}",
                            failure(child.purpose, status)
                        ));
                    }
                }
                Err(e) => self.view.set_review(&format!("Check failed · {e}")),
            }
        }
        self.review.take();
        self.controls();
    }

    pub(super) fn poll_session(&mut self) -> Result<()> {
        self.poll_review();
        if let Some(s) = &mut self.session {
            let exit = match s.poll(|text| self.view.append(&text)) {
                Ok(exit) => exit,
                Err(e) => {
                    self.session.take();
                    self.dispatch("failed")?;
                    return Err(e.into());
                }
            };
            if let Some(status) = exit {
                let purpose = s.purpose;
                self.session.take();
                if !status.success() {
                    self.view
                        .append(&format!("\n{}\n", failure(purpose, status)));
                }
                self.dispatch(if status.success() { "exited" } else { "failed" })?;
            }
        }
        Ok(())
    }
}
