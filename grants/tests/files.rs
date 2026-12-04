#![cfg(any(
    target_os = "macos",
    all(
        target_os = "linux",
        any(target_arch = "x86", target_arch = "x86_64", target_arch = "aarch64")
    )
))]
use risp_grants::FileGrants;
use std::fs;
use std::io::ErrorKind;
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Tree(PathBuf);

impl Tree {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().canonicalize().unwrap();
        let path = root.join(format!(
            "risp-grant-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn name(&self, path: &str) -> String {
        self.0.join(path).to_str().unwrap().to_owned()
    }
}
impl Drop for Tree {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn read_write_grants_are_exact_and_keep_independent_rights() {
    let tree = Tree::new();
    let input = tree.name("input");
    let output = tree.name("output");
    let sibling = tree.name("sibling");
    fs::write(&input, "a,b").unwrap();
    fs::write(&sibling, "private").unwrap();
    let mut host = FileGrants::new(
        std::slice::from_ref(&input),
        std::slice::from_ref(&output),
        false,
    )
    .unwrap();
    assert!(!std::path::Path::new(&output).exists());
    assert_eq!(host.read_file(&input).unwrap(), "a,b");
    assert_eq!(
        host.read_file(&output).unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(
        host.write_file(&sibling, "no").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(
        host.write_file(&input, "no").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(
        host.eprint("no").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(fs::read_to_string(&sibling).unwrap(), "private");
    host.write_file(&output, "first").unwrap();
    host.write_file(&output, "é").unwrap();
    assert_eq!(fs::read_to_string(output).unwrap(), "é");
}

#[test]
fn grants_pin_parents_and_reads_and_do_not_follow_a_replaced_final_symlink() {
    let tree = Tree::new();
    let dir = tree.name("dir");
    fs::create_dir(&dir).unwrap();
    let input = tree.name("dir/in");
    let output = tree.name("dir/out");
    let secret = tree.name("secret");
    fs::write(&input, "granted input").unwrap();
    fs::write(&secret, "private").unwrap();
    let mut host = FileGrants::new(
        std::slice::from_ref(&input),
        std::slice::from_ref(&output),
        false,
    )
    .unwrap();
    fs::rename(&dir, tree.name("original")).unwrap();
    fs::create_dir(&dir).unwrap();
    symlink(&secret, &input).unwrap();
    symlink(&secret, &output).unwrap();
    assert_eq!(host.read_file(&input).unwrap(), "granted input");
    host.write_file(&output, "written under the pinned parent")
        .unwrap();
    let actual = tree.name("original/out");
    assert_eq!(
        fs::read_to_string(&actual).unwrap(),
        "written under the pinned parent"
    );
    fs::remove_file(&actual).unwrap();
    symlink(&secret, actual).unwrap();
    assert_eq!(
        host.write_file(&output, "no").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(fs::read_to_string(&secret).unwrap(), "private");
    assert!(FileGrants::new(&[input], &[output], false).is_err());
}

#[test]
fn symlink_parents_and_parent_traversal_fail_at_grant_creation() {
    let tree = Tree::new();
    let real = tree.name("real");
    fs::create_dir(&real).unwrap();
    symlink(&real, tree.name("link")).unwrap();
    assert!(FileGrants::new(&[], &[tree.name("link/out")], false).is_err());
    assert!(FileGrants::new(&[], &[tree.name("real/../out")], false).is_err());
    assert!(!std::path::Path::new(&tree.name("real/out")).exists());
}

#[test]
fn atomic_writes_preserve_hard_links_and_update_the_same_read_grant() {
    let tree = Tree::new();
    let output = tree.name("out");
    let sibling = tree.name("sibling");
    fs::write(&output, "original").unwrap();
    fs::hard_link(&output, &sibling).unwrap();
    let both = std::slice::from_ref(&output);
    let mut host = FileGrants::new(both, both, false).unwrap();
    assert_eq!(host.read_file(&output).unwrap(), "original");
    host.write_file(&output, "new").unwrap();
    assert_eq!(host.read_file(&output).unwrap(), "new");
    assert_eq!(fs::read_to_string(&sibling).unwrap(), "original");
    fs::remove_file(&output).unwrap();
    symlink(&sibling, &output).unwrap();
    assert_eq!(host.read_file(&output).unwrap(), "new");
}

#[test]
fn one_write_attempt_is_consumed_by_an_os_error_before_publication() {
    let tree = Tree::new();
    let parent = tree.name("parent");
    fs::create_dir(&parent).unwrap();
    let output = tree.name("parent/output");
    let mut host =
        FileGrants::with_once(&[], &[], &[output.clone(), output.clone()], false).unwrap();
    fs::remove_dir(parent).unwrap();
    assert_eq!(
        host.write_file(&output, "first").unwrap_err().kind(),
        ErrorKind::NotFound
    );
    assert_eq!(
        host.write_file(&output, "retry").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
}

#[test]
fn one_shot_grants_allow_repeated_reads_and_conflicting_grants_fail_before_opening() {
    let tree = Tree::new();
    let output = tree.name("out");
    let names = std::slice::from_ref(&output);
    let mut host = FileGrants::with_once(names, &[], names, false).unwrap();
    host.write_file(&output, "approved").unwrap();
    assert_eq!(host.read_file(&output).unwrap(), "approved");
    assert_eq!(host.read_file(&output).unwrap(), "approved");
    assert_eq!(
        host.write_file(&output, "again").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    let err = FileGrants::with_once(&[tree.name("missing")], names, names, false)
        .err()
        .expect("conflicting write grants");
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
}
