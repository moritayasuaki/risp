use risp_kernel::{HostIo, ProcessHost};
use std::{fs, io, path::PathBuf};

struct Tree(PathBuf);
impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn glob_matches_relative_unicode_paths_and_validates_before_traversal() {
    let path = std::env::temp_dir().join(format!("risp-glob-{}", std::process::id()));
    fs::create_dir(&path).unwrap();
    let dir = Tree(path);
    let base = dir.0.join("base");
    fs::create_dir_all(base.join("sub/deep")).unwrap();
    for name in ["sub/.hidden", "sub/[x]", "sub/]", "sub/🌲", "sub/deep/a"] {
        fs::write(base.join(name), b"").unwrap();
    }
    let mut host = ProcessHost::default();
    let root = base.to_str().unwrap();
    assert_eq!(host.glob(root, "**/sub/**/[a-z]").unwrap(), ["sub/deep/a"]);
    assert_eq!(host.glob(root, "sub/[[]x]").unwrap(), ["sub/[x]"]);
    assert_eq!(host.glob(root, "sub/[]]").unwrap(), ["sub/]"]);
    assert_eq!(host.glob(root, "sub/?").unwrap(), ["sub/]", "sub/🌲"]);
    assert_eq!(host.glob(root, "sub/.*").unwrap(), ["sub/.hidden"]);
    assert!(host.glob(root, "sub/[.]hidden").unwrap().is_empty());
    for bad in [
        "", ".", "./.", "a/", "/x", "a//b", "../*", "a/..", "[x", "[]", "[z-a]", "a\0b",
    ] {
        let missing = dir.0.join("absent");
        let err = host.glob(missing.to_str().unwrap(), bad).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput, "{bad:?}");
    }
    assert!(host
        .glob(dir.0.join("absent").to_str().unwrap(), "*")
        .is_err());

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        fs::create_dir(dir.0.join("outside")).unwrap();
        fs::write(dir.0.join("outside/foreign"), b"outside").unwrap();
        symlink(dir.0.join("outside"), base.join("link")).unwrap();
        symlink(&base, base.join("sub/cycle")).unwrap();
        let hits = host.glob(root, "**").unwrap();
        assert!(hits.iter().any(|s| s == "link"));
        assert!(hits.iter().any(|s| s == "sub/cycle"));
        assert!(!hits
            .iter()
            .any(|s| s.starts_with("link/") || s.starts_with("sub/cycle/")));
    }
}
