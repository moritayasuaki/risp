use super::*;

#[test]
fn tagged_blobs_accept_whitespace_between_bytes_only() {
    assert_eq!(
        decode_blob(" \t00\nAf\x0bFf\r\x0C").unwrap(),
        [0, 0xaf, 0xff]
    );
    assert!(decode_blob(" ").unwrap().is_empty());
    for s in ["a b", "a\tb", "abc", "0g", "00éF", "ab\u{00a0}02"] {
        assert!(decode_blob(s).is_err(), "{s:?}");
    }
    assert_eq!(
        execute(
            ":memory:",
            "query",
            "SELECT ? AS empty, ? AS text",
            r#"[{"$blob":""},""]"#
        )
        .unwrap(),
        r#"{"columns":["empty","text"],"rows":[[{"$blob":""},""]]}"#
    );
}

#[test]
fn real_json_preserves_real_storage_class_and_python_decimal_spelling() {
    let values =
        "[1.0,1e-5,1e-4,1e15,1e16,1e100,5e-324,1000000000000000.25,-1000000000000000.25,-0.0]";
    let reply = execute(
        ":memory:",
        "query",
        "SELECT ? AS a, ? AS b, ? AS c, ? AS d, ? AS e, ? AS f, ? AS g, ? AS h, ? AS i, ? AS j",
        values,
    )
    .unwrap();
    assert_eq!(
        reply,
        r#"{"columns":["a","b","c","d","e","f","g","h","i","j"],"rows":[[1.0,1e-05,0.0001,1000000000000000.0,1e+16,1e+100,5e-324,1000000000000000.2,-1000000000000000.2,-0.0]]}"#
    );
    assert!(execute(":memory:", "query", "SELECT 1e999", "[]").is_err());
    assert_eq!(
        execute(":memory:", "execute", " -- intentionally empty", "[]").unwrap(),
        r#"{"changes":0,"lastrowid":null}"#
    );
}

fn prepare_test(db: &Db, sql: &CStr) -> Statement {
    let mut stmt = ptr::null_mut();
    let rc = unsafe { sqlite3_prepare_v2(db.0, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()) };
    let stmt = Statement(stmt);
    db.check(rc).unwrap();
    assert!(!stmt.0.is_null());
    stmt
}

#[test]
fn reprepare_updates_columns_and_rows_even_when_the_query_returns_no_rows() {
    let path = std::env::temp_dir().join(format!("risp-schema-{}.sqlite", std::process::id()));
    // create_new makes a leftover or concurrent test preserve the existing file.
    std::fs::File::create_new(&path).unwrap();
    let filename = CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
    {
        let reader = Db::open(&filename).unwrap();
        let writer = Db::open(&filename).unwrap();
        writer
            .exec(c"CREATE TABLE t (id INTEGER); INSERT INTO t VALUES (1)")
            .unwrap();
        let stmt = prepare_test(&reader, c"SELECT * FROM t");
        assert_eq!(unsafe { sqlite3_column_count(stmt.0) }, 1);
        writer
            .exec(c"ALTER TABLE t ADD COLUMN body TEXT DEFAULT 'new'")
            .unwrap();
        assert_eq!(
            collect_result(&reader, &stmt, true).unwrap().encode(),
            r#"{"columns":["id","body"],"rows":[[1,"new"]]}"#
        );
        let empty = prepare_test(&reader, c"SELECT * FROM t WHERE 0");
        writer.exec(c"ALTER TABLE t ADD COLUMN x REAL").unwrap();
        assert_eq!(
            collect_result(&reader, &empty, true).unwrap().encode(),
            r#"{"columns":["id","body","x"],"rows":[]}"#
        );
    }
    std::fs::remove_file(path).unwrap();
}

#[test]
fn failed_text_conversion_propagates_sqlite_nomem() {
    // The SQLite allocator is process-global. Exercise it in this test's
    // own subprocess so unrelated SQLite connections are unaffected.
    const CHILD: &str = "RISP_SQLITE_TEST_LIMIT_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "sqlite::tests::failed_text_conversion_propagates_sqlite_nomem",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            child.status.success(),
            "{}",
            String::from_utf8_lossy(&child.stdout)
        );
        return;
    }
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::OnceLock;
    type Malloc = unsafe extern "C" fn(c_int) -> Handle;
    type Realloc = unsafe extern "C" fn(Handle, c_int) -> Handle;
    // sqlite3_mem_methods from sqlite3.h. Copy the native allocator, replacing
    // only its allocation calls while the result requests the UTF-8 conversion.
    #[repr(C)]
    struct Methods {
        malloc: Malloc,
        free: unsafe extern "C" fn(Handle),
        realloc: Realloc,
        size: unsafe extern "C" fn(Handle) -> c_int,
        roundup: unsafe extern "C" fn(c_int) -> c_int,
        init: Option<unsafe extern "C" fn(Handle) -> c_int>,
        shutdown: Option<unsafe extern "C" fn(Handle)>,
        data: Handle,
    }
    static ORIGINAL: OnceLock<(Malloc, Realloc)> = OnceLock::new();
    static FAIL: AtomicBool = AtomicBool::new(false);
    unsafe extern "C" fn malloc(n: c_int) -> Handle {
        if FAIL.load(Ordering::Relaxed) && n > 64 * 1024 {
            return ptr::null_mut();
        }
        unsafe { ORIGINAL.get().unwrap().0(n) }
    }
    unsafe extern "C" fn realloc(p: Handle, n: c_int) -> Handle {
        if FAIL.load(Ordering::Relaxed) && n > 64 * 1024 {
            return ptr::null_mut();
        }
        unsafe { ORIGINAL.get().unwrap().1(p, n) }
    }
    extern "C" {
        fn sqlite3_config(option: c_int, ...) -> c_int;
        fn sqlite3_column_text16(stmt: Handle, i: c_int) -> *const c_void;
    }
    let mut methods = std::mem::MaybeUninit::<Methods>::uninit();
    assert_eq!(unsafe { sqlite3_config(5, methods.as_mut_ptr()) }, 0); // SQLITE_CONFIG_GETMALLOC
    let mut methods = unsafe { methods.assume_init() };
    ORIGINAL.set((methods.malloc, methods.realloc)).unwrap();
    methods.malloc = malloc;
    methods.realloc = realloc;
    assert_eq!(
        unsafe { sqlite3_config(4, &mut methods as *mut Methods) },
        0
    ); // SQLITE_CONFIG_MALLOC

    let db = Db::open(c":memory:").unwrap();
    db.exec(c"PRAGMA encoding='UTF-16'; CREATE TABLE t(s TEXT); INSERT INTO t VALUES (printf('%.*c', 262144, 'x'))").unwrap();
    let stmt = prepare_test(&db, c"SELECT s FROM t");
    assert!(step(&db, &stmt).unwrap());
    assert!(!unsafe { sqlite3_column_text16(stmt.0, 0) }.is_null());
    FAIL.store(true, Ordering::Relaxed);
    let result = column(&db, &stmt, 0);
    FAIL.store(false, Ordering::Relaxed);
    assert!(matches!(result, Err(ref e) if e == "SQLite column allocation failed"));
}
