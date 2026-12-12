//! Executable save scenarios using the same controller as the desktop.
#[path = "../src/editor/document.rs"]
mod document;

use document::Document;
use risp_interpreter::{prepare, HostIo, ProcessHost, Ready};
use std::fs;
use std::path::{Path, PathBuf};

fn given_document() -> (ProcessHost, Ready, Document, String) {
    let mut owner = ProcessHost::default();
    let path = PathBuf::from(owner.temp_file().unwrap());
    fs::write(&path, "before").unwrap();
    let controller = prepare(include_str!("../editor/editor.risp")).unwrap();
    let (doc, saved) = Document::open(&controller, &path).unwrap();
    assert_eq!(saved, "before");
    (owner, controller, doc, saved)
}

fn expect_conflict(controller: &Ready, doc: &Document, saved: &str) {
    let result = Document::save(controller, doc.path(), "mine".into(), Some((doc, saved)));
    let error = result.err().expect("Save must report the conflict");
    assert!(error.to_string().contains("Save As"), "{error}");
    assert_clean(doc.path());
}

fn assert_clean(path: &Path) {
    for entry in fs::read_dir(path.parent().unwrap()).unwrap() {
        assert!(!entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".risp-save-"));
    }
}

#[test]
fn given_external_edits_when_saving_then_preserve_the_disk_and_allow_a_copy() {
    let (mut owner, controller, doc, saved) = given_document();
    fs::write(doc.path(), "theirs").unwrap(); // Same length as the original.
    expect_conflict(&controller, &doc, &saved);
    let copy = PathBuf::from(owner.temp_file().unwrap());
    fs::remove_file(&copy).unwrap();
    let new = Document::save(&controller, &copy, "mine".into(), Some((&doc, &saved))).unwrap();
    assert_eq!(fs::read_to_string(doc.path()).unwrap(), "theirs");
    assert_eq!(fs::read_to_string(new.path()).unwrap(), "mine");
    assert_clean(&copy);
}

#[test]
fn given_a_removed_document_when_saving_then_do_not_recreate_it() {
    let (_owner, controller, doc, saved) = given_document();
    fs::remove_file(doc.path()).unwrap();
    expect_conflict(&controller, &doc, &saved);
    assert!(!doc.path().exists());
}

#[cfg(unix)]
#[test]
fn given_replacement_with_identical_bytes_when_saving_then_protect_the_new_owner() {
    let (mut owner, controller, doc, saved) = given_document();
    let other = owner.temp_file().unwrap();
    fs::write(&other, &saved).unwrap();
    fs::rename(other, doc.path()).unwrap();
    expect_conflict(&controller, &doc, &saved);
    assert_eq!(fs::read_to_string(doc.path()).unwrap(), saved);
}

#[cfg(unix)]
#[test]
fn given_a_redirected_document_when_saving_then_leave_the_other_target_alone() {
    let (mut owner, controller, doc, saved) = given_document();
    let other = owner.temp_file().unwrap();
    fs::write(&other, "neighbor").unwrap();
    fs::remove_file(doc.path()).unwrap();
    std::os::unix::fs::symlink(&other, doc.path()).unwrap();
    expect_conflict(&controller, &doc, &saved);
    assert_eq!(fs::read_to_string(other).unwrap(), "neighbor");
    assert!(doc.path().is_symlink());
}

#[cfg(unix)]
#[test]
fn given_an_executable_opened_by_link_when_saving_twice_then_keep_the_link_and_mode() {
    use std::os::unix::fs::{symlink, PermissionsExt};
    let (mut owner, controller, doc, _) = given_document();
    fs::set_permissions(doc.path(), fs::Permissions::from_mode(0o751)).unwrap();
    let link = PathBuf::from(owner.temp_file().unwrap());
    fs::remove_file(&link).unwrap();
    symlink(doc.path(), &link).unwrap();
    let (mut current, mut base) = Document::open(&controller, &link).unwrap();
    for text in ["first", "雪\n"] {
        current = Document::save(
            &controller,
            current.path(),
            text.into(),
            Some((&current, &base)),
        )
        .unwrap();
        base = text.to_owned();
        assert!(link.is_symlink());
        assert_eq!(fs::read_to_string(&link).unwrap(), text);
        assert_eq!(
            fs::metadata(&link).unwrap().permissions().mode() & 0o777,
            0o751
        );
        assert_clean(&link);
    }
}

#[test]
fn given_controller_failure_after_writing_when_saving_then_discard_the_staging_file() {
    let (_owner, _, doc, saved) = given_document();
    let controller = prepare(
        r#"(def editor-write () ((path String) (text String)) (Result Unit)
        (begin (write-file path text) (err Unit "cancelled")))"#,
    )
    .unwrap();
    let result = Document::save(
        &controller,
        doc.path(),
        "partial".into(),
        Some((&doc, &saved)),
    );
    assert!(result.is_err());
    assert_eq!(fs::read_to_string(doc.path()).unwrap(), saved);
    assert_clean(doc.path());
}

#[test]
fn given_a_controller_that_skips_the_write_when_saving_then_never_publish_an_empty_file() {
    let (_owner, _, doc, saved) = given_document();
    let controller =
        prepare("(def editor-write () ((path String) (text String)) (Result Unit) (ok (unit)))")
            .unwrap();
    let result = Document::save(&controller, doc.path(), "text".into(), Some((&doc, &saved)));
    assert!(result.is_err());
    assert_eq!(fs::read_to_string(doc.path()).unwrap(), saved);
    assert_clean(doc.path());
}

#[test]
fn given_a_second_destination_when_the_controller_writes_there_then_deny_it() {
    let (mut owner, _, doc, saved) = given_document();
    let other = owner.temp_file().unwrap();
    fs::write(&other, "neighbor").unwrap();
    let controller = prepare(&format!(
        r#"(def editor-write () ((path String) (text String)) (Result Unit)
             (begin (write-file {other:?} text) (ok (unit))))"#
    ))
    .unwrap();
    let result = Document::save(&controller, doc.path(), "mine".into(), Some((&doc, &saved)));
    assert!(result.is_err());
    assert_eq!(fs::read_to_string(other).unwrap(), "neighbor");
    assert_eq!(fs::read_to_string(doc.path()).unwrap(), saved);
    assert_clean(doc.path());
}

#[test]
fn given_non_source_data_when_opening_then_refuse_to_display_a_lossy_copy() {
    let (_owner, controller, doc, _) = given_document();
    for bytes in [b"first\0second".as_slice(), &[0xff]] {
        fs::write(doc.path(), bytes).unwrap();
        assert!(Document::open(&controller, doc.path()).is_err());
        assert_eq!(fs::read(doc.path()).unwrap(), bytes);
    }
    assert!(Document::open(&controller, doc.path().parent().unwrap()).is_err());
}
