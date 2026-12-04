//! Host for first-order programs compiled with rispc --restricted.
use super::{fail, raw_arguments, tagged, Checked};
use risp_grants::{denied, Denied, FileGrants, Invocation};
use std::cell::{Cell, RefCell};
use std::io;

#[derive(Clone, Copy)]
struct Site {
    file_hex: &'static str,
    offset: usize,
    line: usize,
    column: usize,
}

struct Host {
    grants: FileGrants,
    stderr: bool,
    json: bool,
    first_denial: Option<(Site, String)>,
}

thread_local! {
    static HOST: RefCell<Option<Host>> = const { RefCell::new(None) };
    static SITE: Cell<Option<Site>> = const { Cell::new(None) };
}

pub fn arguments() -> Vec<String> {
    let call = Invocation::parse(raw_arguments()).unwrap_or_else(|e| fail(e));
    let grants = FileGrants::with_once(&call.reads, &call.writes, &call.write_once, call.stderr)
        .unwrap_or_else(|e| fail(e));
    HOST.with(|host| {
        host.replace(Some(Host {
            grants,
            stderr: call.stderr,
            json: call.json,
            first_denial: None,
        }))
    });
    call.args
}

// A nested operation temporarily installs its own source location, then
// restores the caller's before its host request runs.
pub fn with_site<T>(
    file_hex: &'static str,
    offset: usize,
    line: usize,
    column: usize,
    f: impl FnOnce() -> T,
) -> T {
    let old = SITE.with(|site| {
        site.replace(Some(Site {
            file_hex,
            offset,
            line,
            column,
        }))
    });
    let value = f();
    SITE.with(|site| site.set(old));
    value
}

fn request<T>(action: impl FnOnce(&mut FileGrants) -> io::Result<T>) -> io::Result<T> {
    HOST.with_borrow_mut(|slot| {
        let host = slot
            .as_mut()
            .expect("restricted entry initializes the host");
        let result = action(&mut host.grants);
        if let Err(e) = &result {
            if host.first_denial.is_none() && e.get_ref().is_some_and(|err| err.is::<Denied>()) {
                host.first_denial = SITE.with(Cell::get).map(|site| (site, e.to_string()));
            }
        }
        result
    })
}

pub(super) fn report_denial() {
    HOST.with_borrow_mut(|slot| {
        let host = slot
            .as_mut()
            .expect("restricted entry initializes the host");
        if let Some((site, reason)) = host.first_denial.take() {
            let bytes = super::binary::unhex(site.file_hex).expect("compiler-encoded filename");
            let file = String::from_utf8(bytes).expect("UTF-8 source filename");
            super::diagnostic_wire::denial(
                site.offset,
                Some((&file, site.line, site.column)),
                &reason,
                host.json,
            );
        }
    });
}

fn required<T>(result: io::Result<T>) -> T {
    result.unwrap_or_else(|e| {
        report_denial();
        if e.get_ref().is_some_and(|err| err.is::<Denied>()) {
            std::process::exit(1);
        }
        fail(e)
    })
}

pub(super) fn guest_error(message: String) -> ! {
    report_denial();
    if HOST.with_borrow(|s| s.as_ref().is_some_and(|h| h.stderr)) {
        fail(message);
    }
    fail("script returned an error")
}

pub fn read_file(path: String) -> String {
    required(request(|h| h.read_file(&path)))
}
pub fn write_file(path: String, text: String) {
    required(request(|h| h.write_file(&path, &text)))
}
pub fn try_read_file(path: String) -> Checked<String> {
    tagged(request(|h| h.read_file(&path)))
}
pub fn try_write_file(path: String, text: String) -> Checked<()> {
    tagged(request(|h| h.write_file(&path, &text)))
}
pub fn eprint(text: String) {
    required(request(|h| h.eprint(&text)))
}
pub fn print(_: String) {
    required(request(|_| Err(denied("print"))))
}
pub fn read_line() -> String {
    required(request(|_| Err(denied("read-line"))))
}
pub fn next_line() -> (bool, String) {
    required(request(|_| Err(denied("next-line"))))
}
