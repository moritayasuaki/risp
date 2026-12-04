use super::{session::Session, widgets::Widgets};
use risp_interpreter::{HostIo, ProcessHost, Ready, Value};
use std::{
    env, fs, io,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SOURCE: &str = include_str!("../../editor/editor.risp");

fn string(value: Value) -> Result<String> {
    match value {
        Value::String(s) => Ok(s),
        _ => Err("expected String from editor controller".into()),
    }
}
fn path_str(path: &Path) -> Result<&str> {
    path.to_str()
        .ok_or_else(|| "editor paths must be UTF-8".into())
}
fn io_call(
    controller: &Ready,
    name: &str,
    args: Vec<Value>,
    host: &mut ProcessHost,
) -> Result<Value> {
    match controller.invoke_with_host(name, &[], args, None, host)? {
        Value::Success(v) => Ok(*v),
        Value::Failure(e) => Err(e.into()),
        _ => Err("expected a Result from editor I/O".into()),
    }
}
fn write_source(controller: &Ready, path: &Path, source: String) -> Result<()> {
    io_call(
        controller,
        "editor-write",
        vec![Value::String(path_str(path)?.into()), Value::String(source)],
        &mut ProcessHost::default(),
    )?;
    Ok(())
}

// Write on the destination volume so a failed or interrupted save cannot
// truncate the user's original. Preserve executable scripts and symlink targets.
fn save_source(controller: &Ready, path: &Path, source: String) -> Result<()> {
    use std::hash::{BuildHasher, RandomState};
    let target = match path.canonicalize() {
        Ok(p) => p,
        Err(e) if e.kind() == io::ErrorKind::NotFound && !path.is_symlink() => path.to_owned(),
        Err(e) => return Err(e.into()),
    };
    let parent = target.parent().ok_or("missing document directory")?;
    let mut options = fs::OpenOptions::new();
    options.create_new(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let names = RandomState::new();
    let scratch = (0..128)
        .find_map(|i| {
            let p = parent.join(format!(".risp-save-{:016x}", names.hash_one(i)));
            match options.open(&p) {
                Ok(_) => Some(Ok(p)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => None,
                Err(e) => Some(Err(e)),
            }
        })
        .ok_or("could not stage save in document directory")??;
    let result = (|| -> Result<()> {
        write_source(controller, &scratch, source)?;
        if let Ok(info) = fs::metadata(&target) {
            fs::set_permissions(&scratch, info.permissions())?;
        }
        fs::rename(&scratch, &target)?;
        Ok(())
    })();
    if result.is_err() {
        let _ = fs::remove_file(&scratch);
    }
    result
}

struct Editor {
    controller: Ready,
    view: Widgets,
    executable: PathBuf,
    document: Option<PathBuf>,
    saved: String,
    session: Option<Session>,
    closed: bool,
}

impl Editor {
    fn dispatch(&mut self, action: &str) -> Result<()> {
        let dirty = self.view.source() != self.saved;
        let requests = self.controller.invoke(
            "editor-action",
            &[],
            vec![
                Value::String(action.into()),
                Value::Bool(dirty),
                Value::Bool(self.session.is_some()),
                Value::Bool(self.session.as_ref().is_some_and(Session::accepting)),
            ],
        )?;
        let Value::List(requests) = requests else {
            return Err("expected editor command list".into());
        };
        // A file picked before the unsaved-changes prompt belongs to this
        // transition. A canceled prompt must never retain it for a later event.
        let mut selected = None;
        for request in requests {
            match string(request)?.as_str() {
                "choose-open" => {
                    selected = self.view.choose(false, "").map(PathBuf::from);
                    if selected.is_none() {
                        break;
                    }
                }
                "confirm-save" => match self.view.ask_save() {
                    1 => {}
                    2 if self.save(false)? => {}
                    _ => break,
                },
                "load-document" => self.load(selected.take().ok_or("no document selected")?)?,
                "new-document" => {
                    self.document = None;
                    self.saved.clear();
                    self.view.set_source("");
                }
                "save-document" => {
                    if !self.save(false)? {
                        break;
                    }
                }
                "save-document-as" => {
                    if !self.save(true)? {
                        break;
                    }
                }
                "start-session" => {
                    self.start()?;
                    self.dispatch("started")?;
                }
                "stop-session" => {
                    self.session.take();
                }
                "close-input" => {
                    if let Some(s) = &mut self.session {
                        s.eof();
                    }
                }
                "send-input" => {
                    let text = self.view.input();
                    let line = self.controller.invoke(
                        "editor-send",
                        &[],
                        vec![Value::String(text.clone())],
                    )?;
                    self.session
                        .as_ref()
                        .ok_or("session ended")?
                        .send(string(line)?)?;
                    self.view.append(&format!("› {text}\n"));
                    self.view.set_input("");
                }
                "clear-interactions" => {
                    self.view.clear_output();
                    self.view.set_input("");
                }
                "refresh-title" => {
                    let name = self
                        .document
                        .as_deref()
                        .and_then(Path::file_name)
                        .and_then(|n| n.to_str())
                        .unwrap_or("Untitled.risp");
                    let title = self.controller.invoke(
                        "editor-title",
                        &[],
                        vec![
                            Value::String(name.into()),
                            Value::Bool(self.view.source() != self.saved),
                        ],
                    )?;
                    self.view.title(&string(title)?);
                }
                "focus-input" => {
                    self.controls();
                    self.view.focus();
                }
                "status-ready" => self.view.status("Ready to run"),
                "status-running" => self.view.status("Running"),
                "status-stopped" => self.view.status("Stopped"),
                "status-ended" => self.view.status("Session ended"),
                "status-input-closed" => self.view.status("Input closed"),
                "status-failed" => self.view.status("Session failed"),
                "close-window" => self.closed = true,
                other => return Err(format!("unknown editor request: {other}").into()),
            }
        }
        self.controls();
        Ok(())
    }
    fn controls(&self) {
        self.view.controls(
            self.session.is_some(),
            self.session.as_ref().is_some_and(Session::accepting),
        );
    }
    fn load(&mut self, path: PathBuf) -> Result<()> {
        let path = path.canonicalize()?;
        let data = io_call(
            &self.controller,
            "editor-read",
            vec![Value::String(path_str(&path)?.into())],
            &mut ProcessHost::default(),
        )?;
        let text = string(data)?;
        if text.contains('\0') {
            return Err("the document contains a NUL byte; open a UTF-8 Risp source file".into());
        }
        self.saved = text;
        self.document = Some(path);
        self.view.set_source(&self.saved);
        self.dispatch("opened")
    }
    fn save(&mut self, save_as: bool) -> Result<bool> {
        let path = match (&self.document, save_as) {
            (Some(path), false) => path.clone(),
            _ => {
                let suggestion = self
                    .document
                    .as_deref()
                    .and_then(Path::to_str)
                    .unwrap_or("untitled.risp");
                let Some(selected) = self.view.choose(true, suggestion) else {
                    return Ok(false);
                };
                env::current_dir()?.join(selected)
            }
        };
        let text = self.view.source();
        save_source(&self.controller, &path, text.clone())?;
        self.saved = text;
        self.document = Some(path);
        self.dispatch("saved")?;
        Ok(true)
    }
    fn start(&mut self) -> Result<()> {
        let document = match &self.document {
            Some(p) => p.canonicalize().unwrap_or_else(|_| p.clone()),
            None => env::current_dir()?.join("untitled.risp"),
        };
        let mut host = ProcessHost::default();
        let snapshot = host.temp_file()?;
        write_source(&self.controller, Path::new(&snapshot), self.view.source())?;
        self.session = Some(Session::start(
            &self.executable,
            &document,
            &snapshot,
            host,
        )?);
        Ok(())
    }
    fn poll_session(&mut self) -> Result<()> {
        if let Some(s) = &mut self.session {
            if let Some(status) = s.poll(|text| self.view.append(&text))? {
                self.session.take();
                if !status.success() {
                    self.view.append(&format!("\n{status}\n"));
                }
                self.dispatch(if status.success() { "exited" } else { "failed" })?;
            }
        }
        Ok(())
    }
}

pub(super) fn run(file: Option<&str>) -> Result<()> {
    let controller = risp_interpreter::prepare(SOURCE)?;
    let starter = string(controller.invoke("editor-startup", &[], vec![])?)?;
    let keywords = string(controller.invoke("editor-keywords", &[], vec![])?)?;
    let types = string(controller.invoke("editor-types", &[], vec![])?)?;
    let mut editor = Editor {
        controller,
        view: Widgets::open(keywords, types)?,
        executable: env::current_exe()?,
        document: None,
        saved: starter,
        session: None,
        closed: false,
    };
    editor.view.set_source(&editor.saved);
    editor.dispatch("opened")?;
    if let Some(file) = file {
        if let Err(e) = editor.load(env::current_dir()?.join(file)) {
            editor.view.error(&e.to_string());
        }
    }
    while !editor.closed {
        if let Some(action) = editor.view.poll() {
            if let Err(e) = editor.dispatch(action) {
                editor.view.error(&e.to_string());
                editor.controls();
            }
        }
        editor.poll_session()?;
    }
    Ok(())
}
