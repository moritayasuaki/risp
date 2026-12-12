//! OS facilities outside the Risp host vocabulary. Test expectations live in Risp.
#[path = "../../../interpreter/src/packages/sha256.rs"]
mod sha256;
use std::{
    env, fs,
    io::{self, BufRead, BufReader, Read, Write},
    net::{TcpListener, TcpStream},
    os::unix::fs::{symlink, MetadataExt, PermissionsExt},
    path::Path,
    process::{self, Command, Stdio},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

fn snapshot(root: &Path) {
    let meta = fs::symlink_metadata(root).unwrap();
    println!(
        "{root:?} {} {} {} {}",
        meta.mode(),
        meta.len(),
        meta.mtime(),
        meta.mtime_nsec()
    );
    if meta.is_file() {
        println!("{}", sha256::digest(&fs::read(root).unwrap()));
    } else if meta.is_symlink() {
        println!("{:?}", fs::read_link(root).unwrap());
    } else if meta.is_dir() {
        let mut paths: Vec<_> = fs::read_dir(root)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        paths.sort();
        for path in paths {
            snapshot(&path);
        }
    }
}

fn temp_probe(args: &[String]) {
    let mut child = Command::new(&args[0])
        .args(&args[1..])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let line = BufReader::new(child.stdout.take().unwrap())
        .lines()
        .next()
        .unwrap()
        .unwrap();
    let path = Path::new(&line);
    let parent = path.parent().unwrap();
    println!(
        "{} {} {}",
        path.is_file(),
        fs::metadata(path).unwrap().mode() & 0o077,
        fs::metadata(parent).unwrap().mode() & 0o077
    );
    child.stdin.take().unwrap().write_all(b"done\n").unwrap();
    println!("{} {}", child.wait().unwrap().success(), parent.exists());
}

fn serve(mut stream: TcpStream, dir: &Path) -> io::Result<()> {
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    let mut input = BufReader::new((&stream).take(64 * 1024));
    let mut first = String::new();
    input.read_line(&mut first)?;
    let mut words = first.split_whitespace();
    let (method, path) = (words.next().unwrap_or(""), words.next().unwrap_or(""));
    let mut size = 0;
    let mut record = format!("{method} {path}\n");
    loop {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 || line.trim().is_empty() {
            break;
        }
        if let Some((key, value)) = line.trim().split_once(':') {
            let key = key.to_ascii_lowercase();
            if key == "content-length" {
                size = value
                    .trim()
                    .parse::<usize>()
                    .ok()
                    .filter(|n| *n <= 64 * 1024)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid size"))?;
            }
            record += &format!("{key}: {}\n", value.trim());
        }
    }
    let mut payload = vec![0; size];
    input.read_exact(&mut payload)?;
    fs::write(
        dir.join("observed"),
        [record.as_bytes(), b"\n", &payload].concat(),
    )?;
    let status = if path == "/missing" {
        "404 Not Found"
    } else {
        "200 OK"
    };
    let body = match path {
        "/index.risp" | "/greetings-1.10.0.rpk" | "/greetings-1.2.0.rpk" => {
            fs::read(dir.join("relocated/registry").join(&path[1..]))?
        }
        _ if payload.is_empty() => "sample🌍".as_bytes().to_vec(),
        _ => payload,
    };
    write!(
        stream,
        "HTTP/1.0 {status}\r\nContent-Length: {}\r\nX-Test: one\r\nX-Test: two\r\n\r\n",
        body.len()
    )?;
    if method != "HEAD" {
        stream.write_all(&body)?;
    }
    Ok(())
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let a = &args[1];
    match args[0].as_str() {
        "sha" => println!("{}", sha256::digest(&fs::read(a).unwrap())),
        "mode" => println!("{:o}", fs::metadata(a).unwrap().mode() & 0o777),
        "snapshot" => snapshot(Path::new(a)),
        "symlink" => symlink(a, &args[2]).unwrap(),
        "link" => fs::hard_link(a, &args[2]).unwrap(),
        "file" => {
            let data: Vec<u8> = (0..=255).cycle().take(a.parse().unwrap()).collect();
            fs::write(&args[2], data).unwrap();
            fs::set_permissions(&args[2], fs::Permissions::from_mode(0o750)).unwrap();
        }
        "mtime" => fs::File::open(a)
            .unwrap()
            .set_modified(UNIX_EPOCH + Duration::from_secs(args[2].parse().unwrap()))
            .unwrap(),
        "temp" => temp_probe(&args[1..]),
        "elapsed" => {
            let start = Instant::now();
            let out = Command::new(a).args(&args[2..]).output().unwrap();
            println!("{}", start.elapsed().as_millis());
            io::stdout().write_all(&out.stdout).unwrap();
            io::stderr().write_all(&out.stderr).unwrap();
            process::exit(out.status.code().unwrap());
        }
        "child" if a == "process" => {
            println!("{}", env::var("RISP_CHILD_VALUE").unwrap());
            eprint!("{}", "x".repeat(200000));
            process::exit(7);
        }
        "child" => {
            let _descendant = Command::new(env::current_exe().unwrap())
                .args(["wait", "release"])
                .spawn()
                .unwrap();
            if a == "timeout" {
                fs::write("direct-pid", process::id().to_string()).unwrap();
                thread::sleep(Duration::from_secs(30));
            }
        }
        "wait" => {
            for _ in 0..500 {
                if Path::new(a).exists() {
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
            fs::write("released", "").unwrap();
        }
        "timestamp" => println!(
            "{}",
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ),
        "serve" => {
            let server = TcpListener::bind("127.0.0.1:0").unwrap();
            let url = format!("http://{}", server.local_addr().unwrap());
            let dir = a.clone();
            thread::spawn(move || {
                for stream in server.incoming() {
                    serve(stream.unwrap(), Path::new(&dir)).unwrap();
                }
            });
            let status = Command::new(&args[2])
                .args(&args[3..])
                .env("RISP_TEST_SERVER", url)
                .env("NO_PROXY", "127.0.0.1")
                .env("no_proxy", "127.0.0.1")
                .status()
                .unwrap();
            process::exit(status.code().unwrap_or(1));
        }
        _ => panic!("unknown OS probe"),
    }
}
