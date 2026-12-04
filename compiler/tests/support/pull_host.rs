use std::{
    cell::Cell,
    io::{self, BufRead, Read},
    rc::Rc,
};

/// Every chunk after the first is unlocked by a completed callback.
/// Prefetching all records, or parsing the tail after early stop, fails the test.
struct Gated {
    chunks: std::collections::VecDeque<&'static [u8]>,
    delivered: usize,
    callbacks: Rc<Cell<usize>>,
    closes: Rc<Cell<usize>>,
}

impl Read for Gated {
    fn read(&mut self, dest: &mut [u8]) -> io::Result<usize> {
        assert!(
            self.chunks.is_empty() || self.delivered <= self.callbacks.get(),
            "polled before callback returned"
        );
        let Some(chunk) = self.chunks.pop_front() else {
            return Ok(0);
        };
        dest[..chunk.len()].copy_from_slice(chunk);
        self.delivered += 1;
        Ok(chunk.len())
    }
}
impl Drop for Gated {
    fn drop(&mut self) {
        self.closes.set(self.closes.get() + 1);
    }
}

#[derive(Default)]
struct PullHost {
    writes: Vec<(String, String)>,
    callbacks: Rc<Cell<usize>>,
    closes: Rc<Cell<usize>>,
}
impl HostIo for PullHost {
    fn open_read(&mut self, p: &str) -> io::Result<Box<dyn BufRead>> {
        let chunks: Vec<&'static [u8]> = match p {
            "array" => vec![
                br#"[ {"k":[2,",]",{"s":"a\"b"}]} ,"#,
                " \"雪\" ]".as_bytes(),
            ],
            "lines" => vec![b"\n1\r\n", b" {\"x\":true}"],
            "csv" => vec![b"\"a,b\",\"c\"\"d\ne\"\r", b"\n\n", b"end,"],
            "bad-csv" => vec![b"ok\n", b"a\"b\n"],
            "bad-lines" => vec![b"42\n", b"[1,}\n"],
            "bad-utf8" => vec![b"42\n", b"\"\xff\"\n"],
            "empty-array" => vec![b" [ ] "],
            "trailing-comma" => vec![b"[1,", b"]"],
            "unclosed" => vec![b"[1,", b"[]"],
            "malformed" => vec![b"[1,", b" {broken}]"],
            "suffix" => vec![b"[1]", b"trailing"],
            "missing" => return Err(io::Error::other("missing")),
            _ => unreachable!(),
        };
        Ok(Box::new(io::BufReader::new(Gated {
            chunks: chunks.into(),
            delivered: 0,
            callbacks: self.callbacks.clone(),
            closes: self.closes.clone(),
        })))
    }
    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        self.callbacks.set(self.callbacks.get() + 1);
        self.writes.push((path.into(), text.into()));
        if path == "fail" {
            Err(io::Error::other("write failed"))
        } else {
            Ok(())
        }
    }
    fn print(&mut self, _: &str) -> io::Result<()> {
        unreachable!()
    }
    fn eprint(&mut self, _: &str) -> io::Result<()> {
        unreachable!()
    }
    fn read_file(&mut self, _: &str) -> io::Result<String> {
        panic!("used whole-file reader")
    }
    fn read_line(&mut self) -> io::Result<String> {
        unreachable!()
    }
    fn signal_pending(&mut self) -> io::Result<bool> {
        unreachable!()
    }
}
