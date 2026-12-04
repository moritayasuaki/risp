//! Synchronous HTTP(S) via libcurl's stable easy ABI. The option types below match curl/curl.h.
use crate::formats;
use std::collections::BTreeMap;
use std::ffi::{c_char, c_int, c_long, c_void, CStr, CString};
use std::ptr;
use std::sync::OnceLock;

type Handle = *mut c_void;
#[link(name = "curl")]
extern "C" {
    fn curl_global_init(flags: c_long) -> c_int;
    fn curl_easy_init() -> Handle;
    fn curl_easy_cleanup(h: Handle);
    fn curl_easy_setopt(h: Handle, opt: c_int, ...) -> c_int;
    fn curl_easy_perform(h: Handle) -> c_int;
    fn curl_easy_getinfo(h: Handle, key: c_int, ...) -> c_int;
    fn curl_easy_strerror(code: c_int) -> *const c_char;
    fn curl_slist_append(list: Handle, text: *const c_char) -> Handle;
    fn curl_slist_free_all(list: Handle);
}

const URL: c_int = 10002;
const CUSTOMREQUEST: c_int = 10036;
const HTTPHEADER: c_int = 10023;
const POSTFIELDS: c_int = 10015;
const POSTFIELDSIZE: c_int = 60;
const WRITEDATA: c_int = 10001;
const WRITEFUNCTION: c_int = 20011;
const HEADERDATA: c_int = 10029;
const HEADERFUNCTION: c_int = 20079;
const TIMEOUT: c_int = 13;
const CONNECTTIMEOUT: c_int = 78;
const NOSIGNAL: c_int = 99;
const NOBODY: c_int = 44;
const PROTOCOLS: c_int = 181;
const RESPONSE_CODE: c_int = 0x200002;

struct Easy(Handle);
impl Drop for Easy {
    fn drop(&mut self) {
        unsafe { curl_easy_cleanup(self.0) }
    }
}
struct HeaderList(Handle);
impl Drop for HeaderList {
    fn drop(&mut self) {
        unsafe { curl_slist_free_all(self.0) }
    }
}
fn checked(code: c_int) -> Result<(), String> {
    if code == 0 {
        Ok(())
    } else {
        Err(unsafe { CStr::from_ptr(curl_easy_strerror(code)) }
            .to_string_lossy()
            .into_owned())
    }
}

struct Buffer {
    data: Vec<u8>,
    limit: usize,
    exceeded: bool,
}
// libcurl calls this synchronously during perform, with a valid buffer for size * count
// bytes and the unique Buffer supplied to its matching DATA option.
unsafe extern "C" fn collect(src: *mut c_char, size: usize, count: usize, dest: Handle) -> usize {
    let Some(n) = size.checked_mul(count) else {
        return 0;
    };
    if n == 0 {
        return 0;
    }
    let out = unsafe { &mut *dest.cast::<Buffer>() };
    if n > out.limit.saturating_sub(out.data.len()) || out.data.try_reserve(n).is_err() {
        out.exceeded = true;
        return 0;
    }
    out.data
        .extend_from_slice(unsafe { std::slice::from_raw_parts(src.cast::<u8>(), n) });
    n
}

pub struct Response {
    pub status: u16,
    pub headers: BTreeMap<String, Vec<String>>,
    pub body: Vec<u8>,
}

/// Make exactly one HTTP(S) request. TLS verification and system proxy settings use libcurl defaults.
pub fn fetch(
    method: &str,
    url: &str,
    headers: &[String],
    body: &[u8],
    limit: usize,
) -> Result<Response, String> {
    let token = |s: &str| {
        !s.is_empty()
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
    };
    if !token(method) {
        return Err("invalid HTTP method".into());
    }
    let (scheme, address) = url.split_once("://").ok_or("expected an http(s) URL")?;
    if !(scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https"))
        || address.is_empty()
        || url.chars().any(|c| c.is_control() || c == ' ')
    {
        return Err("expected an http(s) URL".into());
    }
    if method == "HEAD" && !body.is_empty() {
        return Err("HEAD request cannot have a body".into());
    }
    for field in headers {
        let name = field
            .split_once(':')
            .map(|(name, _)| name)
            .or_else(|| field.strip_suffix(';'));
        if !name.is_some_and(token) || field.bytes().any(|b| (b < 32 && b != b'\t') || b == 127) {
            return Err("invalid HTTP header name or value".into());
        }
    }
    static GLOBAL: OnceLock<c_int> = OnceLock::new();
    checked(*GLOBAL.get_or_init(|| unsafe { curl_global_init(3) }))?;
    let url = CString::new(url).map_err(|_| "NUL in URL")?;
    let method_c = CString::new(method).map_err(|_| "NUL in method")?;
    let size = c_long::try_from(body.len()).map_err(|_| "request too large")?;
    let mut list = HeaderList(ptr::null_mut());
    for header in headers {
        let field = CString::new(header.as_bytes()).map_err(|_| "NUL in header")?;
        let next = unsafe { curl_slist_append(list.0, field.as_ptr()) };
        if next.is_null() {
            return Err("allocating HTTP headers failed".into());
        }
        list.0 = next;
    }
    let mut bytes = Buffer {
        data: Vec::new(),
        limit,
        exceeded: false,
    };
    let mut head = Buffer {
        data: Vec::new(),
        limit: 4 * 1024 * 1024,
        exceeded: false,
    };
    let easy = Easy(unsafe { curl_easy_init() });
    if easy.0.is_null() {
        return Err("allocating HTTP client failed".into());
    }
    let h = easy.0;
    let mut status: c_long = 0;
    // Every string, input slice, list and callback target outlives this non-shared handle.
    unsafe {
        checked(curl_easy_setopt(h, URL, url.as_ptr()))?;
        checked(curl_easy_setopt(h, PROTOCOLS, 3 as c_long))?; // HTTP | HTTPS
        checked(curl_easy_setopt(h, CONNECTTIMEOUT, 10 as c_long))?;
        checked(curl_easy_setopt(h, TIMEOUT, 30 as c_long))?;
        checked(curl_easy_setopt(h, NOSIGNAL, 1 as c_long))?;
        if method == "HEAD" {
            checked(curl_easy_setopt(h, NOBODY, 1 as c_long))?;
        }
        if !body.is_empty() {
            checked(curl_easy_setopt(h, POSTFIELDSIZE, size))?;
            checked(curl_easy_setopt(h, POSTFIELDS, body.as_ptr()))?;
        }
        checked(curl_easy_setopt(h, CUSTOMREQUEST, method_c.as_ptr()))?;
        checked(curl_easy_setopt(h, HTTPHEADER, list.0))?;
        checked(curl_easy_setopt(
            h,
            WRITEFUNCTION,
            collect as unsafe extern "C" fn(_, _, _, _) -> _,
        ))?;
        checked(curl_easy_setopt(
            h,
            HEADERFUNCTION,
            collect as unsafe extern "C" fn(_, _, _, _) -> _,
        ))?;
        checked(curl_easy_setopt(
            h,
            WRITEDATA,
            (&mut bytes as *mut Buffer).cast::<c_void>(),
        ))?;
        checked(curl_easy_setopt(
            h,
            HEADERDATA,
            (&mut head as *mut Buffer).cast::<c_void>(),
        ))?;
        let result = curl_easy_perform(h);
        if bytes.exceeded || head.exceeded {
            return Err("HTTP response exceeds size limit".into());
        }
        checked(result)?;
        checked(curl_easy_getinfo(
            h,
            RESPONSE_CODE,
            &mut status as *mut c_long,
        ))?;
    }
    drop(easy);
    let mut fields: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut in_headers = false;
    // CONNECT and informational responses can precede the final header block.
    for line in std::str::from_utf8(&head.data)
        .map_err(|_| "invalid UTF-8 in HTTP headers")?
        .lines()
    {
        if line.starts_with("HTTP/") {
            fields.clear();
            in_headers = true;
        } else if line.is_empty() {
            in_headers = false;
        } else if in_headers {
            if let Some((k, v)) = line.split_once(':') {
                fields
                    .entry(k.to_ascii_lowercase())
                    .or_default()
                    .push(v.trim_matches([' ', '\t']).to_owned());
            }
        }
    }
    Ok(Response {
        status: u16::try_from(status).map_err(|_| "invalid HTTP status")?,
        headers: fields,
        body: bytes.data,
    })
}

pub fn reply(
    method: &str,
    url: &str,
    headers: &[String],
    body: &str,
) -> Result<(String, String), String> {
    let response = fetch(method, url, headers, body.as_bytes(), usize::MAX)?;
    let fields = response
        .headers
        .into_iter()
        .map(|(key, values)| {
            (
                key,
                formats::json_array(values.into_iter().map(formats::json_string).collect()),
            )
        })
        .collect();
    Ok((
        String::from_utf8(response.body).map_err(|_| "invalid UTF-8 in response body")?,
        format!(
            "{} {}\n{}",
            response.status,
            method,
            formats::json_object(fields).encode()
        ),
    ))
}
