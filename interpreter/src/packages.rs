//! Project-local package snapshots. Manifests record authoring locations;
//! artifacts carry portable module names and source text, including transitive dependencies.
use risp_kernel::{read, string_literal as quote, Node, Tree};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Component, Path, PathBuf};

mod registry;
mod sha256;

const MANIFEST: &str = "risp.pkg";
const LOCK: &str = "risp.lock";
const NEXT_LOCK: &str = ".risp-pkg-next-lock";
const USAGE: &str = "risp pkg init NAME [VERSION]\nrisp pkg add NAME[@VERSION]|DIRECTORY|ARCHIVE [--registry LOCATION]\nrisp pkg search [TEXT] [--registry LOCATION]\nrisp pkg publish [DESCRIPTION] --registry DIRECTORY\nrisp pkg sync | list\nrisp pkg pack [OUTPUT.rpk]";
type Result<T> = std::result::Result<T, String>;
type Requirements = BTreeMap<String, String>;
type Packages = BTreeMap<String, Package>;

#[derive(Clone, PartialEq, Eq)]
struct Package {
    name: String,
    version: String,
    requires: Requirements,
    files: BTreeMap<String, String>,
}

#[derive(Clone, PartialEq, Eq)]
struct Manifest {
    name: String,
    version: String,
    // name -> (exact version, location relative to this manifest or absolute)
    deps: BTreeMap<String, (String, String)>,
}

fn read_text(path: &Path) -> Result<String> {
    fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn form(t: &Tree) -> Result<(&str, &[Tree])> {
    t.form().map_err(|e| e.to_string())
}

fn string(t: &Tree) -> Result<&str> {
    match &t.node {
        Node::String(s) => Ok(s),
        _ => Err(format!("expected a string at byte {}", t.start)),
    }
}

fn package_name(s: &str) -> Result<&str> {
    if s.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    {
        Ok(s)
    } else {
        Err(format!(
            "invalid package name {s:?}, expected lowercase letters, digits or hyphens"
        ))
    }
}

fn version(s: &str) -> Result<&str> {
    let numeric = |p: &str| {
        !p.is_empty() && (p == "0" || !p.starts_with('0')) && p.bytes().all(|b| b.is_ascii_digit())
    };
    if s.split('.').count() == 3 && s.split('.').all(numeric) {
        Ok(s)
    } else {
        Err(format!(
            "invalid exact version {s:?}, expected MAJOR.MINOR.PATCH"
        ))
    }
}

fn identity(n: &Tree, v: &Tree) -> Result<(String, String)> {
    Ok((
        package_name(string(n)?)?.into(),
        version(string(v)?)?.into(),
    ))
}

impl Manifest {
    fn parse(text: &str) -> Result<Self> {
        let ts = read(text).map_err(|e| e.to_string())?;
        let (head, rest) = ts.split_first().ok_or("missing package manifest")?;
        let ("package", [name, ver]) = form(head)? else {
            return Err("expected (package \"name\" \"version\")".into());
        };
        let (name, version) = identity(name, ver)?;
        let mut deps = BTreeMap::new();
        for t in rest {
            let ("dependency", [n, v, path]) = form(t)? else {
                return Err("expected (dependency \"name\" \"version\" \"path\")".into());
            };
            let (n, v) = identity(n, v)?;
            let path = string(path)?;
            if path.is_empty() || path.contains('\0') {
                return Err("invalid dependency location".into());
            }
            if deps.insert(n.clone(), (v, path.into())).is_some() {
                return Err(format!("duplicate dependency {n}"));
            }
        }
        Ok(Self {
            name,
            version,
            deps,
        })
    }
    fn render(&self) -> String {
        let mut out = format!("(package {} {})\n", quote(&self.name), quote(&self.version));
        for (n, (v, path)) in &self.deps {
            out.push_str(&format!(
                "(dependency {} {} {})\n",
                quote(n),
                quote(v),
                quote(path)
            ));
        }
        out
    }
    fn requires(&self) -> Requirements {
        self.deps
            .iter()
            .map(|(n, (v, _))| (n.clone(), v.clone()))
            .collect()
    }
    fn fingerprint(&self) -> String {
        sha256::digest(self.render().as_bytes())
    }
}

fn file_name(path: &str) -> Result<&str> {
    if path.ends_with(".risp")
        && !path.contains(['\\', '\0', ':'])
        && path.split('/').all(|s| !matches!(s, "" | "." | ".."))
    {
        Ok(path)
    } else {
        Err(format!("invalid package module path {path:?}"))
    }
}

fn render_bundle(kind: &str, manifest: &Manifest, packages: &Packages) -> String {
    fn requirements(items: &Requirements) -> String {
        let mut s = String::from("(requires");
        for (n, v) in items {
            s.push_str(&format!(" ({} {})", quote(n), quote(v)));
        }
        s.push(')');
        s
    }
    let metadata = format!(
        "{} {} {}",
        quote(&manifest.name),
        quote(&manifest.version),
        requirements(&manifest.requires())
    );
    let mut out = if kind == "risp-lock" {
        format!("({kind} 2 {metadata} {})\n", quote(&manifest.fingerprint()))
    } else {
        format!("({kind} 1 {metadata})\n")
    };
    for p in packages.values() {
        out.push_str(&format!(
            "(library {} {} {}\n",
            quote(&p.name),
            quote(&p.version),
            requirements(&p.requires)
        ));
        for (path, text) in &p.files {
            out.push_str(&format!("  (module {} {})\n", quote(path), quote(text)));
        }
        out.push_str(")\n");
    }
    out
}

fn read_requirements(t: &Tree) -> Result<Requirements> {
    let ("requires", items) = form(t)? else {
        return Err("expected requires list".into());
    };
    let mut deps = BTreeMap::new();
    for item in items {
        let [n, v] = item.list().map_err(|e| e.to_string())? else {
            return Err("invalid requirement".into());
        };
        let (n, v) = identity(n, v)?;
        if deps.insert(n.clone(), v).is_some() {
            return Err(format!("duplicate requirement {n}"));
        }
    }
    Ok(deps)
}

struct Bundle {
    root: String,
    version: String,
    deps: Requirements,
    packages: Packages,
    manifest_hash: Option<String>,
}

// Follow metadata independently of the machine that produced an archive. An
// explicit traversal stack also accepts long dependency chains on the CLI.
fn reachable(root: &str, deps: &Requirements, packages: &Packages) -> Result<BTreeSet<String>> {
    enum Step<'a> {
        Visit(&'a String, &'a String),
        Leave(&'a str),
    }
    let mut active = BTreeSet::from([root]);
    let mut seen = BTreeSet::new();
    let mut work: Vec<_> = deps.iter().map(|(n, v)| Step::Visit(n, v)).collect();
    while let Some(step) = work.pop() {
        let (name, ver) = match step {
            Step::Visit(n, v) => (n, v),
            Step::Leave(n) => {
                active.remove(n);
                continue;
            }
        };
        if active.contains(name.as_str()) {
            return Err(format!("package dependency cycle through {name}"));
        }
        let package = packages
            .get(name)
            .ok_or_else(|| format!("missing dependency {name} {ver}"))?;
        if package.version != *ver {
            return Err(format!(
                "conflicting versions for {name}: {ver} and {}",
                package.version
            ));
        }
        if seen.insert(name.clone()) {
            active.insert(name);
            work.push(Step::Leave(name));
            work.extend(package.requires.iter().map(|(n, v)| Step::Visit(n, v)));
        }
    }
    Ok(seen)
}

impl Bundle {
    fn parse(text: &str, kind: &str) -> Result<Self> {
        let ts = read(text).map_err(|e| e.to_string())?;
        let (header, entries) = ts.split_first().ok_or("empty package artifact")?;
        let (tag, fields) = form(header)?;
        if tag != kind {
            return Err(format!("expected {kind} header"));
        }
        let (n, v, requires, manifest_hash) = match fields {
            [fmt, n, v, requires] if fmt.atom().ok() == Some("1") => (n, v, requires, None),
            [fmt, n, v, requires, hash] if kind == "risp-lock" && fmt.atom().ok() == Some("2") => {
                (n, v, requires, Some(string(hash)?.to_owned()))
            }
            _ if kind == "risp-lock" => return Err("expected risp-lock format 1 or 2".into()),
            _ => return Err(format!("expected {kind} format 1")),
        };
        let (root, version) = identity(n, v)?;
        let deps = read_requirements(requires)?;
        let mut packages = Packages::new();
        for entry in entries {
            let ("library", [n, v, req, modules @ ..]) = form(entry)? else {
                return Err("malformed library".into());
            };
            let (name, version) = identity(n, v)?;
            let requires = read_requirements(req)?;
            let mut files = BTreeMap::new();
            for module in modules {
                let ("module", [path, source]) = form(module)? else {
                    return Err("malformed module".into());
                };
                let path = file_name(string(path)?)?;
                if files.insert(path.into(), string(source)?.into()).is_some() {
                    return Err(format!("duplicate module {path}"));
                }
            }
            if !files.contains_key("lib.risp") {
                return Err(format!("{name} is missing lib.risp"));
            }
            if packages
                .insert(
                    name.clone(),
                    Package {
                        name: name.clone(),
                        version,
                        requires,
                        files,
                    },
                )
                .is_some()
            {
                return Err(format!("duplicate library {name}"));
            }
        }
        let mut count = reachable(&root, &deps, &packages)?.len();
        if kind == "risp-archive" {
            let entry = packages.get(&root).ok_or("missing archive root library")?;
            if entry.version != version || entry.requires != deps {
                return Err("archive root disagrees with its metadata".into());
            }
            count += 1;
        }
        if count != packages.len() {
            return Err("artifact contains unreachable packages".into());
        }
        Ok(Self {
            root,
            version,
            deps,
            packages,
            manifest_hash,
        })
    }
}

fn manifest(dir: &Path) -> Result<Manifest> {
    let path = dir.join(MANIFEST);
    Manifest::parse(&read_text(&path)?).map_err(|e| format!("{}: {e}", path.display()))
}

pub(crate) fn project(start: &Path) -> Result<PathBuf> {
    for dir in start.ancestors() {
        if dir.join(MANIFEST).is_file() {
            return Ok(dir.to_owned());
        }
    }
    Err("no risp.pkg found in this directory or its parents".into())
}

fn collect_files(root: &Path) -> Result<BTreeMap<String, String>> {
    let src = root.join("src");
    if fs::symlink_metadata(&src)
        .map_err(|e| format!("{}: {e}", src.display()))?
        .file_type()
        .is_symlink()
    {
        return Err(format!(
            "package source directory must not be a symlink: {}",
            src.display()
        ));
    }
    let mut result = BTreeMap::new();
    let mut dirs = vec![src.clone()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let entry = entry.map_err(|e| e.to_string())?;
            let path = entry.path();
            let ty = entry.file_type().map_err(|e| e.to_string())?;
            if ty.is_symlink() {
                return Err(format!("symlink in package sources: {}", path.display()));
            }
            if ty.is_dir() {
                dirs.push(path);
                continue;
            }
            if ty.is_file() && path.extension().is_some_and(|s| s == "risp") {
                let rel = path
                    .strip_prefix(&src)
                    .unwrap()
                    .iter()
                    .map(|c| c.to_str().ok_or("module name must be UTF-8"))
                    .collect::<std::result::Result<Vec<_>, _>>()?
                    .join("/");
                file_name(&rel)?;
                result.insert(rel, read_text(&path)?);
            }
        }
    }
    if !result.contains_key("lib.risp") {
        return Err(format!("{} needs src/lib.risp", root.display()));
    }
    Ok(result)
}

fn merge(packages: &mut Packages, p: Package) -> Result<()> {
    if let Some(existing) = packages.get(&p.name) {
        if existing != &p {
            return Err(format!(
                "conflicting versions or contents for package {} ({} and {})",
                p.name, existing.version, p.version
            ));
        }
    } else {
        packages.insert(p.name.clone(), p);
    }
    Ok(())
}

fn sync(root: &Path, m: &Manifest) -> Result<Packages> {
    let mut packages = Packages::new();
    let mut visited = BTreeMap::new();
    let mut work = Vec::new();
    fn enqueue(
        m: &Manifest,
        base: &Path,
        work: &mut Vec<(String, String, String, PathBuf, String)>,
    ) {
        work.extend(m.deps.iter().map(|(name, (version, source))| {
            (
                m.name.clone(),
                name.clone(),
                version.clone(),
                base.to_owned(),
                source.clone(),
            )
        }));
    }
    enqueue(m, root, &mut work);
    while let Some((owner, name, version, base, source)) = work.pop() {
        if registry::is_pin(&source) {
            for dep in registry::restore(&base, &source, &name, &version)?
                .packages
                .into_values()
            {
                merge(&mut packages, dep)?;
            }
            continue;
        }
        let location = base.join(source);
        let path =
            fs::canonicalize(&location).map_err(|e| format!("{}: {e}", location.display()))?;
        if path == root {
            return Err(format!("package dependency cycle through {}", m.name));
        }
        let id = match visited.entry(path.clone()) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => {
                let id = if path.is_dir() {
                    let dep = manifest(&path)?;
                    enqueue(&dep, &path, &mut work);
                    merge(
                        &mut packages,
                        Package {
                            name: dep.name.clone(),
                            version: dep.version.clone(),
                            requires: dep.requires(),
                            files: collect_files(&path)?,
                        },
                    )?;
                    (dep.name, dep.version)
                } else if path.is_file() {
                    let bundle = Bundle::parse(&read_text(&path)?, "risp-archive")
                        .map_err(|e| format!("{}: {e}", path.display()))?;
                    for p in bundle.packages.into_values() {
                        merge(&mut packages, p)?;
                    }
                    (bundle.root, bundle.version)
                } else {
                    return Err(format!("{} is not a package source", path.display()));
                };
                e.insert(id)
            }
        };
        if id.0 != name || id.1 != version {
            return Err(format!(
                "{owner} requires {name} {version}, found {} {}",
                id.0, id.1
            ));
        }
    }
    reachable(&m.name, &m.requires(), &packages)?;
    Ok(packages)
}

fn read_lock(path: &Path, m: &Manifest) -> Result<Bundle> {
    let text = read_text(path).map_err(|e| format!("{e}; run risp pkg sync"))?;
    let bundle =
        Bundle::parse(&text, "risp-lock").map_err(|e| format!("{}: {e}", path.display()))?;
    if bundle.root != m.name
        || bundle.version != m.version
        || bundle.deps != m.requires()
        || bundle
            .manifest_hash
            .as_ref()
            .is_some_and(|hash| hash != &m.fingerprint())
    {
        return Err("manifest and lock disagree; run risp pkg sync".into());
    }
    Ok(bundle)
}

fn active_lock(root: &Path, m: &Manifest) -> Result<(Bundle, bool)> {
    let main = read_lock(&root.join(LOCK), m);
    if main.as_ref().is_ok_and(|b| b.manifest_hash.is_some()) {
        return main.map(|b| (b, false));
    }
    // A legacy lock knows only dependency names and versions. A staged lock
    // bound to this exact manifest wins even when those old fields still match.
    match (main, read_lock(&root.join(NEXT_LOCK), m)) {
        (Ok(old), Ok(staged)) if staged.manifest_hash.is_none() => Ok((old, false)),
        (_, Ok(staged)) => Ok((staged, true)),
        (Ok(old), Err(_)) => Ok((old, false)),
        // The writer may have promoted the staged lock after we opened the
        // old main lock and before we tried to open the staged one.
        (Err(error), Err(_)) => read_lock(&root.join(LOCK), m)
            .map(|b| (b, false))
            .map_err(|_| error),
    }
}

fn locked(root: &Path, m: &Manifest) -> Result<Bundle> {
    active_lock(root, m).map(|(bundle, _)| bundle)
}

fn snapshot(root: &Path) -> Result<Bundle> {
    let mut current = manifest(root)?;
    loop {
        match locked(root, &current) {
            Ok(snapshot) => return Ok(snapshot),
            Err(error) => {
                // Readers don't hold the writer lock. If the writer published
                // a newer manifest during this read, try that complete pair.
                let latest = manifest(root)?;
                if latest == current {
                    return Err(error);
                }
                current = latest;
            }
        }
    }
}

// Stage a complete snapshot before publishing its manifest. Readers can use the
// staged snapshot if the process stops between the two renames.
fn commit_add(root: &Path, m: &Manifest, all: &Packages) -> Result<()> {
    let next = root.join(NEXT_LOCK);
    atomic_write(&next, render_bundle("risp-lock", m, all).as_bytes())?;
    if let Err(error) = atomic_write(&root.join(MANIFEST), m.render().as_bytes()) {
        let _ = fs::remove_file(next);
        return Err(error);
    }
    fs::rename(&next, root.join(LOCK))
        .map_err(|e| format!("could not promote {}: {e}", next.display()))
}

/// The lock is loaded once per linked entry, including all transitive imports.
#[derive(Default)]
pub(crate) struct Resolver {
    bundle: Option<Bundle>,
}

pub(crate) fn split_import(import: &str) -> Result<(String, String)> {
    let (name, module) = import.split_once('/').unwrap_or((import, "lib.risp"));
    Ok((package_name(name)?.into(), file_name(module)?.into()))
}

pub(crate) fn relative_module(base: &str, path: &str) -> Result<String> {
    let mut parts: Vec<_> = base.split('/').collect();
    parts.pop();
    for p in path.split('/') {
        match p {
            "" => return Err("package import has an empty path component".into()),
            "." => {}
            ".." => {
                parts.pop().ok_or("import escapes package sources")?;
            }
            _ => parts.push(p),
        }
    }
    Ok(file_name(&parts.join("/"))?.into())
}

impl Resolver {
    pub(crate) fn require(&mut self, base: &Path, owner: Option<&str>, name: &str) -> Result<()> {
        if self.bundle.is_none() {
            let root = project(&fs::canonicalize(base).map_err(|e| e.to_string())?)?;
            self.bundle = Some(snapshot(&root)?);
        }
        let b = self.bundle.as_ref().unwrap();
        let req = if let Some(owner) = owner {
            &b.packages
                .get(owner)
                .ok_or("unknown package owner")?
                .requires
        } else {
            &b.deps
        };
        if !req.contains_key(name) {
            return Err(format!("undeclared package {name}"));
        }
        Ok(())
    }
    pub(crate) fn has_module(&self, name: &str, path: &str) -> bool {
        self.bundle
            .as_ref()
            .and_then(|b| b.packages.get(name))
            .is_some_and(|p| p.files.contains_key(path))
    }
    pub(crate) fn source(&self, name: &str, path: &str) -> Result<String> {
        self.bundle
            .as_ref()
            .and_then(|b| b.packages.get(name))
            .and_then(|p| p.files.get(path))
            .cloned()
            .ok_or_else(|| format!("missing package module pkg/{name}/{path}"))
    }
}

struct Exclusive(PathBuf);
impl Drop for Exclusive {
    fn drop(&mut self) {
        let _ = fs::remove_dir(&self.0);
    }
}

fn atomic_write(path: &Path, bytes: &[u8]) -> Result<()> {
    let parent = path.parent().ok_or("output needs a parent directory")?;
    for i in 0.. {
        let tmp = parent.join(format!(".risp-write-{}-{i}", std::process::id()));
        let mut file = match fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&tmp)
        {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            v => v.map_err(|e| e.to_string())?,
        };
        let result = file.write_all(bytes).and_then(|_| file.sync_all());
        drop(file);
        let result = result.and_then(|_| fs::rename(&tmp, path));
        if let Err(e) = result {
            let _ = fs::remove_file(tmp);
            return Err(format!("{}: {e}", path.display()));
        }
        return Ok(());
    }
    unreachable!()
}

fn relative_to(base: &Path, target: &Path) -> PathBuf {
    let a: Vec<Component> = base.components().collect();
    let b: Vec<Component> = target.components().collect();
    let n = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    if n == 0 {
        return target.into();
    }
    let mut result = PathBuf::new();
    for _ in &a[n..] {
        result.push("..");
    }
    for c in &b[n..] {
        result.push(c.as_os_str());
    }
    result
}

pub fn command(raw: &[String]) -> Result<String> {
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let Some(cmd) = raw.first().map(String::as_str) else {
        return Err(USAGE.into());
    };
    if cmd == "--help" {
        return Ok(USAGE.into());
    }
    let mut args = Vec::new();
    let mut reg = None;
    let mut it = raw[1..].iter().map(String::as_str);
    while let Some(arg) = it.next() {
        if arg == "--registry" {
            if reg.is_some() || !matches!(cmd, "search" | "add" | "publish") {
                return Err(USAGE.into());
            }
            reg = Some(it.next().ok_or(USAGE)?);
        } else {
            args.push(arg);
        }
    }
    if cmd == "search" {
        if args.len() > 1 {
            return Err(USAGE.into());
        }
        return registry::search(
            &registry::location(reg, &cwd)?,
            args.first().copied().unwrap_or(""),
        );
    }
    let root = if cmd == "init" {
        cwd.clone()
    } else {
        project(&cwd)?
    };
    if cmd == "list" && args.is_empty() {
        let b = snapshot(&root)?;
        return Ok(b
            .packages
            .values()
            .map(|p| {
                format!(
                    "{} {}{}",
                    p.name,
                    p.version,
                    if b.deps.contains_key(&p.name) {
                        ""
                    } else {
                        " (transitive)"
                    }
                )
            })
            .collect::<Vec<_>>()
            .join("\n"));
    }
    let guard = root.join(".risp-pkg-writing");
    fs::create_dir(&guard)
        .map_err(|e| format!("could not start package update ({}): {e}", guard.display()))?;
    let _guard = Exclusive(guard);
    match (cmd, args.as_slice()) {
        ("init", [name] | [name, _]) => {
            let m = Manifest {
                name: package_name(name)?.into(),
                version: version(args.get(1).copied().unwrap_or("0.1.0"))?.into(),
                deps: BTreeMap::new(),
            };
            if root.join(MANIFEST).exists() || root.join(LOCK).exists() {
                return Err("package already initialized".into());
            }
            let src = root.join("src");
            if fs::symlink_metadata(&src).is_ok_and(|info| info.is_symlink()) {
                return Err(format!(
                    "package source directory must not be a symlink: {}",
                    src.display()
                ));
            }
            fs::create_dir_all(&src).map_err(|e| e.to_string())?;
            let entry = src.join("lib.risp");
            match fs::symlink_metadata(&entry) {
                Ok(info) if !info.is_file() => {
                    return Err(format!("{} must be a regular file", entry.display()))
                }
                Ok(_) => {}
                Err(e) if e.kind() == io::ErrorKind::NotFound => {
                    fs::OpenOptions::new()
                        .create_new(true)
                        .write(true)
                        .open(&entry)
                        .map_err(|e| e.to_string())?;
                }
                Err(e) => return Err(e.to_string()),
            }
            atomic_write(&root.join(MANIFEST), m.render().as_bytes())?;
            atomic_write(
                &root.join(LOCK),
                render_bundle("risp-lock", &m, &Packages::new()).as_bytes(),
            )?;
            Ok(format!("Initialized {} {}", m.name, m.version))
        }
        ("add", [location]) => {
            let mut m = manifest(&root)?;
            let (name, version, path, fetched) = if reg.is_some()
                || (!cwd.join(location).exists()
                    && package_name(location.split('@').next().unwrap_or("")).is_ok())
            {
                let (pin, b) = registry::select(&root, &registry::location(reg, &cwd)?, location)?;
                (b.root, b.version, pin, Some(b.packages))
            } else {
                let path =
                    fs::canonicalize(cwd.join(location)).map_err(|e| format!("{location}: {e}"))?;
                let (name, version) = if path.is_dir() {
                    let dep = manifest(&path)?;
                    (dep.name, dep.version)
                } else {
                    let dep = Bundle::parse(&read_text(&path)?, "risp-archive")?;
                    (dep.root, dep.version)
                };
                let relative = relative_to(&root, &path);
                let source = relative
                    .to_str()
                    .ok_or("dependency path must be UTF-8")?
                    .to_owned();
                (name, version, source, None)
            };
            if name == m.name {
                return Err(format!("package dependency cycle through {name}"));
            }
            // An unrelated install keeps existing pins even after their original
            // directories or archives have disappeared.
            let (installed, staged) = active_lock(&root, &m)?;
            if staged {
                fs::rename(root.join(NEXT_LOCK), root.join(LOCK)).map_err(|e| e.to_string())?;
            }
            let mut all = installed.packages;
            let mut retained = m.requires();
            retained.remove(&name);
            let keep = reachable(&m.name, &retained, &all)?;
            all.retain(|n, _| keep.contains(n));
            let added = Manifest {
                name: m.name.clone(),
                version: m.version.clone(),
                deps: BTreeMap::from([(name.clone(), (version.clone(), path))]),
            };
            let packages = match fetched {
                Some(pkgs) => pkgs,
                None => sync(&root, &added)?,
            };
            for package in packages.into_values() {
                merge(&mut all, package)?;
            }
            m.deps.extend(added.deps);
            commit_add(&root, &m, &all)?;
            Ok(format!("Added {name} {version}"))
        }
        ("sync", []) => {
            let m = manifest(&root)?;
            let all = sync(&root, &m)?;
            atomic_write(
                &root.join(LOCK),
                render_bundle("risp-lock", &m, &all).as_bytes(),
            )?;
            let _ = fs::remove_file(root.join(NEXT_LOCK));
            Ok(format!("Locked {} packages", all.len()))
        }
        ("pack" | "publish", [] | [_]) => {
            let m = manifest(&root)?;
            let mut all = locked(&root, &m)?.packages;
            merge(
                &mut all,
                Package {
                    name: m.name.clone(),
                    version: m.version.clone(),
                    requires: m.requires(),
                    files: collect_files(&root)?,
                },
            )?;
            let archive = render_bundle("risp-archive", &m, &all);
            if cmd == "publish" {
                let base = registry::location(reg, &cwd)?;
                return registry::publish(
                    &base,
                    &m.name,
                    &m.version,
                    args.first().copied().unwrap_or(""),
                    &archive,
                );
            }
            let target = cwd.join(
                args.first()
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| format!("{}-{}.rpk", m.name, m.version)),
            );
            if target.extension().is_none_or(|s| s != "rpk") {
                return Err("package archive output must end in .rpk".into());
            }
            atomic_write(&target, archive.as_bytes())?;
            Ok(format!("Packed {}", target.display()))
        }
        _ => Err(USAGE.into()),
    }
}
