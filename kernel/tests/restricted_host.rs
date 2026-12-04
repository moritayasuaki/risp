use risp_kernel::{prepare, HostIo, RestrictedHost, Value};
use std::io::ErrorKind;

#[test]
fn trying_to_write_through_a_captured_path_records_the_primitive_location() {
    let src = r#"
      (def writer () ((path String)) (Fn (String) Bool)
        (lambda ((text String)) Bool
          (begin (let result (try-write-file path text)) (field result 0))))
      (def main () () Bool (invoke (writer "outside") "data"))
    "#;
    let program = prepare(src).unwrap();
    let mut host = RestrictedHost::new(&[], &[], false).unwrap();
    let value = program
        .invoke_with_host("main", &[], vec![], None, &mut host)
        .unwrap();
    assert_eq!(value, Value::Bool(false));
    assert_eq!(
        host.take_denial(),
        Some((
            src.find("(try-write-file").unwrap(),
            "permission denied: write-file \"outside\"".to_string()
        ))
    );
}

#[test]
fn service_and_binary_operations_cannot_use_ambient_fallbacks() {
    let mut host = RestrictedHost::new(&[], &[], true).unwrap();
    host.set_request_site(123);
    assert_eq!(
        host.http_transport(&[]).unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(
        host.sqlite_transport(&[], "").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(
        host.write_stderr_bytes(b"x").unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(
        host.open_read(".").err().unwrap().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(
        host.take_denial(),
        Some((123, "permission denied: http-transport".to_owned()))
    );
    assert_eq!(host.take_denial(), None);
}
