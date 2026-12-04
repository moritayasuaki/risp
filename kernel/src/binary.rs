//! Packed byte buffers shared with standalone generated code.
pub type Checked<T> = (bool, (T, String));

fn checked<T: Default>(r: Result<T, String>) -> Checked<T> {
    match r {
        Ok(x) => (true, (x, String::new())),
        Err(e) => (false, (T::default(), e)),
    }
}

pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8] = b"0123456789abcdef";
    let mut text = String::with_capacity(bytes.len().saturating_mul(2));
    for b in bytes {
        text.push(DIGITS[(b >> 4) as usize] as char);
        text.push(DIGITS[(b & 15) as usize] as char);
    }
    text
}
pub fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("hex input needs pairs of digits".into());
    }
    fn digit(c: u8) -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err("invalid hexadecimal digit".into()),
        }
    }
    s.as_bytes()
        .chunks_exact(2)
        .map(|p| Ok(digit(p[0])? * 16 + digit(p[1])?))
        .collect()
}
pub fn bytes_from_hex(s: String) -> Checked<Vec<u8>> {
    checked(unhex(&s))
}
pub fn bytes_to_hex(v: Vec<u8>) -> String {
    hex(&v)
}
pub fn bytes_from_utf8(s: String) -> Vec<u8> {
    s.into_bytes()
}
pub fn bytes_to_utf8(v: Vec<u8>) -> Checked<String> {
    checked(String::from_utf8(v).map_err(|e| e.utf8_error().to_string()))
}
pub fn bytes_from_list(xs: Vec<u32>) -> Checked<Vec<u8>> {
    checked(
        xs.into_iter()
            .map(|n| u8::try_from(n).map_err(|_| format!("byte outside 0..255: {n}")))
            .collect(),
    )
}
pub fn bytes_to_list(v: Vec<u8>) -> Vec<u32> {
    v.into_iter().map(u32::from).collect()
}
pub fn bytes_concat(mut a: Vec<u8>, b: Vec<u8>) -> Vec<u8> {
    a.extend(b);
    a
}
pub fn bytes_len(b: impl AsRef<[u8]>) -> i64 {
    b.as_ref().len() as i64
}
pub fn bytes_at(b: impl AsRef<[u8]>, index: i64) -> Checked<u32> {
    checked(
        usize::try_from(index)
            .ok()
            .and_then(|i| b.as_ref().get(i))
            .copied()
            .map(u32::from)
            .ok_or_else(|| "byte index outside buffer".into()),
    )
}
pub fn bytes_slice(b: impl AsRef<[u8]>, start: i64, end: i64) -> Checked<Vec<u8>> {
    let range = usize::try_from(start).ok().zip(usize::try_from(end).ok());
    checked(
        range
            .and_then(|(a, z)| b.as_ref().get(a..z))
            .map(<[_]>::to_vec)
            .ok_or_else(|| "invalid byte slice bounds".into()),
    )
}
