//! All C strings from the toolkit are copied immediately on the main thread.
use std::ffi::{c_char, c_int, CStr, CString};

unsafe extern "C" {
    fn ed_init(keywords: *const c_char, types: *const c_char);
    fn ed_finish();
    fn ed_poll() -> c_int;
    fn ed_ask_save() -> c_int;
    fn ed_get_source() -> *const c_char;
    fn ed_get_input() -> *const c_char;
    fn ed_choose_file(save: c_int, suggested: *const c_char) -> *const c_char;
    fn ed_set_source(text: *const c_char);
    fn ed_set_input(text: *const c_char);
    fn ed_clear_output();
    fn ed_append_output(text: *const c_char);
    fn ed_set_title(text: *const c_char);
    fn ed_set_status(text: *const c_char);
    fn ed_set_controls(running: c_int, input_open: c_int);
    fn ed_focus_input();
    fn ed_error(text: *const c_char);
}

fn copied(ptr: *const c_char) -> Option<String> {
    if ptr.is_null() {
        None
    } else {
        Some(
            unsafe { CStr::from_ptr(ptr) }
                .to_string_lossy()
                .into_owned(),
        )
    }
}
fn label(f: unsafe extern "C" fn(*const c_char), text: &str) {
    // Diagnostics and program output can contain arbitrary bytes, including NUL.
    let text = CString::new(text.replace('\0', "␀")).unwrap();
    unsafe {
        f(text.as_ptr());
    }
}

pub(super) struct Widgets;
impl Widgets {
    pub fn open(keywords: String, types: String) -> Result<Self, std::ffi::NulError> {
        let keywords = CString::new(keywords)?;
        let types = CString::new(types)?;
        unsafe { ed_init(keywords.as_ptr(), types.as_ptr()) };
        Ok(Self)
    }
    pub fn poll(&self) -> Option<&'static str> {
        match unsafe { ed_poll() } {
            1 => Some("new"),
            2 => Some("open"),
            3 => Some("save"),
            4 => Some("save-as"),
            5 => Some("run"),
            6 => Some("stop"),
            7 => Some("send"),
            8 => Some("eof"),
            9 => Some("close"),
            10 => Some("changed"),
            _ => None,
        }
    }
    pub fn ask_save(&self) -> i32 {
        unsafe { ed_ask_save() }
    }
    pub fn source(&self) -> String {
        copied(unsafe { ed_get_source() }).unwrap()
    }
    pub fn input(&self) -> String {
        copied(unsafe { ed_get_input() }).unwrap()
    }
    pub fn choose(&self, save: bool, suggested: &str) -> Option<String> {
        let path = CString::new(suggested).ok()?;
        copied(unsafe { ed_choose_file(save.into(), path.as_ptr()) })
    }
    pub fn set_source(&self, s: &str) {
        label(ed_set_source, s);
    }
    pub fn set_input(&self, s: &str) {
        label(ed_set_input, s);
    }
    pub fn clear_output(&self) {
        unsafe { ed_clear_output() };
    }
    pub fn append(&self, s: &str) {
        label(ed_append_output, s);
    }
    pub fn title(&self, s: &str) {
        label(ed_set_title, s);
    }
    pub fn status(&self, s: &str) {
        label(ed_set_status, s);
    }
    pub fn error(&self, s: &str) {
        label(ed_error, s);
    }
    pub fn focus(&self) {
        unsafe { ed_focus_input() };
    }
    pub fn controls(&self, running: bool, input_open: bool) {
        unsafe { ed_set_controls(running.into(), input_open.into()) };
    }
}
impl Drop for Widgets {
    fn drop(&mut self) {
        unsafe { ed_finish() };
    }
}
