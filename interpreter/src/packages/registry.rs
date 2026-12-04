//! A registry is a static index plus one immutable archive per release.
use super::*;
use std::cmp::Ordering;
use std::io::Read;
const INDEX: &str = "index.risp";
const BUNDLED: &str = "builtin";
const PREFIX: &str = "risp-registry:";
const LIMIT: usize = 32 * 1024 * 1024;
type Index = BTreeMap<(String, String), (String, String)>; // (name,version) -> (digest,description)

fn remote(base: &str) -> bool {
    base.starts_with("https://") || base.starts_with("http://")
}
pub(super) fn location(value: Option<&str>, cwd: &Path) -> Result<String> {
    let env = std::env::var("RISP_REGISTRY").ok();
    let s = value.or(env.as_deref()).unwrap_or(BUNDLED);
    if s.is_empty() {
        return Err("empty registry location".into());
    }
    if remote(s) || s == BUNDLED {
        return Ok(s.trim_end_matches('/').into());
    }
    if s.contains("://") {
        return Err("expected HTTP(S) registry or a directory".into());
    }
    let base = cwd.join(s);
    Ok(base.to_str().ok_or("registry path must be UTF-8")?.into())
}
fn content(base: &str, file: &str) -> Result<String> {
    let data = if base == BUNDLED {
        return match file {
            INDEX => Ok(include_str!("../../../registry/index.risp").into()),
            "retry-1.0.0.rpk" => Ok(include_str!("../../../registry/retry-1.0.0.rpk").into()),
            "text-lines-1.0.0.rpk" => {
                Ok(include_str!("../../../registry/text-lines-1.0.0.rpk").into())
            }
            _ => Err(format!("missing bundled release {file}")),
        };
    } else if remote(base) {
        let url = format!("{base}/{file}");
        let r = risp_services::fetch("GET", &url, &[], &[], LIMIT)?;
        if r.status != 200 {
            return Err(format!("registry returned HTTP {} for {url}", r.status));
        }
        r.body
    } else {
        let path = Path::new(base).join(file);
        let f = fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut bytes = Vec::new();
        f.take((LIMIT + 1) as u64)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        if bytes.len() > LIMIT {
            return Err("registry file exceeds 32 MiB".into());
        }
        bytes
    };
    String::from_utf8(data).map_err(|_| format!("registry file {file} must be UTF-8"))
}
fn valid_digest(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
fn index(base: &str) -> Result<Index> {
    let src = content(base, INDEX)?;
    let trees = read(&src).map_err(|e| e.to_string())?;
    let (head, items) = trees.split_first().ok_or("missing registry index")?;
    if !matches!(form(head)?,("risp-index",[v]) if v.atom().ok()==Some("1")) {
        return Err("invalid registry index version".into());
    }
    let mut out = Index::new();
    for t in items {
        let ("release", [n, v, h, summary]) = form(t)? else {
            return Err("invalid registry release entry".into());
        };
        let key = identity(n, v)?;
        let hash = string(h)?;
        if !valid_digest(hash) {
            return Err("invalid archive SHA-256 in registry".into());
        }
        if out
            .insert(key, (hash.into(), string(summary)?.into()))
            .is_some()
        {
            return Err("duplicate registry release".into());
        }
    }
    Ok(out)
}
fn versions(a: &str, b: &str) -> Ordering {
    a.split('.')
        .zip(b.split('.'))
        .map(|(x, y)| x.len().cmp(&y.len()).then_with(|| x.cmp(y)))
        .find(|ord| ord.is_ne())
        .unwrap_or(Ordering::Equal)
}
pub(super) fn search(base: &str, query: &str) -> Result<String> {
    let q = query.to_lowercase();
    let mut entries: Vec<_> = index(base)?.into_iter().collect();
    entries.sort_by(|((a, v), _), ((b, w), _)| a.cmp(b).then_with(|| versions(w, v)));
    Ok(entries
        .into_iter()
        .filter(|((n, _), (_, s))| n.contains(&q) || s.to_lowercase().contains(&q))
        .map(|((n, v), (_, s))| format!("{n} {v}\t{s}"))
        .collect::<Vec<_>>()
        .join("\n"))
}
pub(super) fn is_pin(s: &str) -> bool {
    s.starts_with(PREFIX)
}
pub(super) fn restore(owner_dir: &Path, pin: &str, n: &str, v: &str) -> Result<Bundle> {
    let (hash, base) = pin
        .strip_prefix(PREFIX)
        .and_then(|p| p.split_once(':'))
        .ok_or("invalid registry dependency")?;
    if !valid_digest(hash) {
        return Err("invalid pinned archive digest".into());
    }
    let resolved = location(Some(base), owner_dir)?;
    let text = content(&resolved, &format!("{n}-{v}.rpk"))?;
    if sha256::digest(text.as_bytes()) != hash {
        return Err(format!("SHA-256 mismatch for {n} {v}"));
    }
    let b = Bundle::parse(&text, "risp-archive")?;
    if b.root != n || b.version != v {
        return Err(format!("archive identity differs from {n} {v}"));
    }
    Ok(b)
}
pub(super) fn select(owner_dir: &Path, base: &str, spec: &str) -> Result<(String, Bundle)> {
    let (name, version_arg) = spec
        .split_once('@')
        .map_or((spec, None), |(n, v)| (n, Some(v)));
    package_name(name)?;
    if let Some(v) = version_arg {
        version(v)?;
    }
    let ((_, v), (hash, _)) = index(base)?
        .into_iter()
        .filter(|((n, v), _)| n == name && version_arg.is_none_or(|w| w == v))
        .max_by(|((_, a), _), ((_, b), _)| versions(a, b))
        .ok_or_else(|| format!("no such registry release: {spec}"))?;
    let stored = if remote(base) || base == BUNDLED {
        base.to_owned()
    } else {
        let full = fs::canonicalize(base).map_err(|e| format!("{base}: {e}"))?;
        let rel = relative_to(owner_dir, &full);
        // Prefix local authoring locations to disambiguate directories named "builtin".
        if rel.is_absolute() {
            rel.to_str()
                .ok_or("registry path must be UTF-8")?
                .to_owned()
        } else {
            format!("./{}", rel.to_str().ok_or("registry path must be UTF-8")?)
        }
    };
    let pin = format!("{PREFIX}{hash}:{stored}");
    let bundle = restore(owner_dir, &pin, name, &v)?;
    Ok((pin, bundle))
}
pub(super) fn publish(
    base: &str,
    name: &str,
    version: &str,
    description: &str,
    archive: &str,
) -> Result<String> {
    if remote(base) || base == BUNDLED {
        return Err("publish requires a writable registry directory".into());
    }
    let dir = Path::new(base);
    fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let guard = dir.join(".risp-registry-writing");
    fs::create_dir(&guard).map_err(|e| format!("could not start registry update: {e}"))?;
    let _guard = Exclusive(guard);
    let mut entries = if dir.join(INDEX).exists() {
        index(base)?
    } else {
        Index::new()
    };
    if archive.len() > LIMIT {
        return Err("registry archive exceeds 32 MiB".into());
    }
    let hash = sha256::digest(archive.as_bytes());
    let key = (name.into(), version.into());
    if let Some((existing, _)) = entries.get(&key) {
        if *existing != hash {
            return Err(format!(
                "release {name} {version} already exists with different contents"
            ));
        }
    }
    let target = dir.join(format!("{name}-{version}.rpk"));
    entries.insert(key, (hash.clone(), description.into()));
    let mut output = String::from("(risp-index 1)\n");
    for ((n, v), (h, s)) in entries {
        output.push_str(&format!(
            "(release {} {} {} {})\n",
            quote(&n),
            quote(&v),
            quote(&h),
            quote(&s)
        ));
    }
    if output.len() > LIMIT {
        return Err("registry index exceeds 32 MiB".into());
    }
    // A crash can leave a published archive visible before its index entry. Preserve
    // those bytes on retry, including when another producer chose the same version.
    match fs::symlink_metadata(&target) {
        Ok(info) if info.is_file() && info.len() <= LIMIT as u64 => {
            if sha256::digest(&fs::read(&target).map_err(|e| e.to_string())?) != hash {
                return Err(format!(
                    "release {name} {version} already exists with different contents"
                ));
            }
        }
        Ok(_) => return Err(format!("invalid release archive {}", target.display())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => atomic_write(&target, archive.as_bytes())?,
        Err(e) => return Err(e.to_string()),
    }
    atomic_write(&dir.join(INDEX), output.as_bytes())?;
    Ok(format!("Published {name} {version}"))
}
