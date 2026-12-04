use std::io;

/// Options supplied by the caller of a restricted program. Everything after
/// the delimiter is passed literally to the guest, including grant-like flags.
#[derive(Debug, Default)]
pub struct Invocation {
    pub reads: Vec<String>,
    pub writes: Vec<String>,
    pub write_once: Vec<String>,
    pub stderr: bool,
    pub json: bool,
    pub args: Vec<String>,
}

impl Invocation {
    pub fn parse(arguments: impl IntoIterator<Item = String>) -> io::Result<Self> {
        let invalid =
            |message: &str| io::Error::new(io::ErrorKind::InvalidInput, message.to_owned());
        let mut options = Self::default();
        let mut words = arguments.into_iter();
        while let Some(word) = words.next() {
            match word.as_str() {
                "--" => {
                    super::rights(&options.reads, &options.writes, &options.write_once)?;
                    options.args.extend(words);
                    return Ok(options);
                }
                "--stderr" => options.stderr = true,
                "--json" => options.json = true,
                "--read" | "--write" | "--write-once" => {
                    let path = words
                        .next()
                        .filter(|p| !p.is_empty() && p != "--")
                        .ok_or_else(|| invalid(&format!("expected a file path after {word}")))?;
                    match word.as_str() {
                        "--read" => options.reads.push(path),
                        "--write" => options.writes.push(path),
                        _ => options.write_once.push(path),
                    }
                }
                _ => return Err(invalid(
                    "expected --read FILE, --write FILE, --write-once FILE, --stderr, --json or --",
                )),
            }
        }
        Err(invalid(
            "restricted programs require -- before script arguments",
        ))
    }
}
