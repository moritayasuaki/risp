//! In-process adapter for the ordinary Risp CMTT library. The kernel
//! checks written templates before specialization and the actual linked
//! definitions afterwards. Neither call re-enters module preparation.
use crate::{Error, Kind, Origin, Result, Value};
use risp_kernel::formats::{
    json_array, json_as_array, json_as_number, json_as_object, json_as_string, json_number,
    json_string, Json,
};
use risp_kernel::{read, Node, RestrictedHost, Tree};
use std::collections::BTreeMap;
use std::sync::OnceLock;

const BUILD_BUDGET: u32 = 1_000_000;
type Fields = BTreeMap<String, Json>;
type Range = (usize, usize);

fn invalid() -> Error {
    Error::new(Kind::HostError, 0, "invalid embedded CMTT response")
}

fn project<T>((ok, value): (bool, T)) -> Result<T> {
    ok.then_some(value).ok_or_else(invalid)
}

fn take(fields: &mut Fields, key: &str) -> Result<Json> {
    fields.remove(key).ok_or_else(invalid)
}

fn string(fields: &mut Fields, key: &str) -> Result<String> {
    project(json_as_string(take(fields, key)?))
}

fn offset(value: Json) -> Result<usize> {
    project(json_as_number(value))?
        .parse()
        .map_err(|_| invalid())
}

fn names(fields: &mut Fields) -> Result<Vec<String>> {
    project(json_as_array(take(fields, "public")?))?
        .into_iter()
        .map(|value| project(json_as_string(value)))
        .collect()
}

fn response(value: Json) -> Result<Fields> {
    let mut data = project(json_as_object(value))?;
    if data.contains_key("class") {
        let kind = match string(&mut data, "class")?.as_str() {
            "ReadError" => Kind::ReadError,
            "FrontError" => Kind::FrontError,
            "StaticError" => Kind::StaticError,
            "Limit" => Kind::Limit,
            "HostError" => Kind::HostError,
            _ => return Err(invalid()),
        };
        let at = offset(take(&mut data, "offset")?)?;
        return Err(Error::new(kind, at, string(&mut data, "message")?));
    }
    Ok(data)
}

fn invoke(entry: &str, args: Vec<Value>) -> Result<Fields> {
    static LIBRARY: OnceLock<Result<risp_kernel::Ready>> = OnceLock::new();
    let program = LIBRARY
        .get_or_init(|| {
            let program = risp_kernel::prepare(&crate::modules::embedded_cmtt()?)?;
            for name in ["cmtt-plan", "cmtt-build"] {
                if program.effect_scheme(name) != Some(&crate::EffectScheme::default()) {
                    return Err(Error::new(Kind::HostError, 0, "expected pure CMTT entry"));
                }
            }
            Ok(program)
        })
        .as_ref()
        .map_err(Clone::clone)?;
    let mut host = RestrictedHost::new(&[], &[], false)
        .map_err(|e| Error::new(Kind::HostError, 0, e.to_string()))?;
    let result = program.invoke_with_host(entry, &[], args, None, &mut host)?;
    if host.take_denial().is_some() {
        return Err(invalid());
    }
    match result {
        Value::Json(value) => response(value),
        _ => Err(invalid()),
    }
}

// Each projected site is [start, end, children]. Synthetic nodes inherit
// their parent's location. Do this *before* checking so kernel errors and
// the executable graph point into the user's original UTF-8 buffer.
fn site(value: Json, fallback: Range) -> Result<(Range, Vec<Json>)> {
    if value == Json::default() {
        return Ok((fallback, vec![]));
    }
    let [lo, hi, children]: [Json; 3] = project(json_as_array(value))?
        .try_into()
        .map_err(|_| invalid())?;
    let range = if lo == Json::default() && hi == Json::default() {
        fallback
    } else {
        (offset(lo)?, offset(hi)?)
    };
    Ok((range, project(json_as_array(children))?))
}

fn locate(t: &mut Tree, value: Json, fallback: Range) -> Result<()> {
    let (range, children) = site(value, fallback)?;
    (t.start, t.end) = range;
    if let Node::List(xs) = &mut t.node {
        let mut spans = children.into_iter();
        for x in xs {
            locate(x, spans.next().unwrap_or_default(), range)?;
        }
    }
    Ok(())
}

// Keep the reader's exact spellings (including escapes) and byte offsets.
// An LF block contributes reserved names only. Its original trees stay
// with the interpreter for replay against the checked public interface.
fn tokens(t: &Tree, input: &str) -> Json {
    match &t.node {
        Node::List(xs) => json_array(xs.iter().map(|x| tokens(x, input)).collect()),
        _ => json_string(input[t.start..t.end].to_owned()),
    }
}

fn locations(t: &Tree) -> Json {
    let index = |n: usize| {
        let (_, (number, _)) = json_number(n.to_string());
        number
    };
    let children = t.list().unwrap_or_default().iter().map(locations).collect();
    json_array(vec![index(t.start), index(t.end), json_array(children)])
}

fn request(input: &str, envelope: &Tree, reserved: Json) -> Result<Fields> {
    invoke(
        "cmtt-plan",
        vec![
            Value::Json(tokens(envelope, input)),
            Value::Json(locations(envelope)),
            Value::Json(reserved),
        ],
    )
}

// Metadata compares written code, even for ill-typed programs. No template
// checks, generator evaluation or proof replay are requested here.
pub(crate) fn written(input: &str, envelope: &Tree, blocks: &[Tree]) -> Result<String> {
    let reserved = json_array(blocks.iter().map(|b| tokens(b, input)).collect());
    string(&mut request(input, envelope, reserved)?, "metadata")
}

pub(crate) struct Plan {
    continuation: Json,
    pub templates: Vec<Tree>,
    pub public: Vec<String>,
    metadata: String,
    pending: Json,
}

impl Plan {
    // The front end must resolve every written ordinary reference before
    // reporting a pending generator type error, including in linked files.
    pub fn check_pending(&self) -> Result<()> {
        if self.pending != Json::default() {
            response(self.pending.clone())?;
            return Err(invalid());
        }
        Ok(())
    }
}

pub(crate) fn plan_linked(input: &str, envelope: &Tree, names: &[String]) -> Result<Plan> {
    let reserved = json_array(names.iter().cloned().map(json_string).collect());
    plan(input, envelope, reserved)
}

fn plan(input: &str, envelope: &Tree, reserved: Json) -> Result<Plan> {
    let mut data = request(input, envelope, reserved)?;
    let mut templates = read(&string(&mut data, "templates")?)?;
    let (range, sites) = site(take(&mut data, "sites")?, (0, input.len()))?;
    if sites.len() != templates.len() {
        return Err(invalid());
    }
    for (t, pos) in templates.iter_mut().zip(sites) {
        locate(t, pos, range)?;
    }
    Ok(Plan {
        pending: take(&mut data, "pending")?,
        continuation: take(&mut data, "plan")?,
        templates,
        public: names(&mut data)?,
        metadata: string(&mut data, "metadata")?,
    })
}

fn checked(input: &str, envelope: &Tree, blocks: &[Tree]) -> Result<Plan> {
    let reserved = json_array(blocks.iter().map(|b| tokens(b, input)).collect());
    let plan = plan(input, envelope, reserved)?;
    risp_kernel::prepare_trees(&plan.templates)?;
    plan.check_pending()?;
    Ok(plan)
}

pub(crate) fn analyze(input: &str, envelope: &Tree, blocks: &[Tree]) -> Result<Vec<String>> {
    Ok(checked(input, envelope, blocks)?.public)
}

fn bounds(data: &mut Fields, input: &str) -> Result<Range> {
    let lo = offset(take(data, "start")?)?;
    let hi = offset(take(data, "end")?)?;
    input.get(lo..hi).ok_or_else(invalid)?;
    Ok((lo, hi))
}

fn origin(item: Json, input: &str) -> Result<Origin> {
    let mut data = project(json_as_object(item))?;
    let name = string(&mut data, "name")?;
    let kind = match string(&mut data, "kind")?.as_str() {
        "base" => "base",
        "template" => "template",
        "lift" => "lift",
        "export" => "export",
        _ => return Err(invalid()),
    };
    let (start, end) = bounds(&mut data, input)?;
    let mut calls = Vec::new();
    for edge in project(json_as_array(take(&mut data, "calls")?))? {
        let mut call = project(json_as_object(edge))?;
        let (lo, hi) = bounds(&mut call, input)?;
        calls.push((string(&mut call, "target")?, lo, hi));
    }
    Ok(Origin {
        name,
        kind,
        start,
        end,
        calls,
    })
}

// Specialization replaces each ordinary template's placeholder calls with
// real calls of the same shape. Repeated allocations share the written
// template's locations. Lifts and synthetic wrappers use their origin.
fn align(t: &mut Tree, written: Option<&Tree>, fallback: Range) {
    let range = written.map_or(fallback, |w| (w.start, w.end));
    (t.start, t.end) = range;
    if let Node::List(xs) = &mut t.node {
        let children = written.and_then(|w| w.list().ok()).unwrap_or_default();
        for (i, x) in xs.iter_mut().enumerate() {
            align(x, children.get(i), range);
        }
    }
}

pub(crate) struct Image {
    pub residual: Vec<Tree>,
    pub public: Vec<String>,
    pub origins: Vec<Origin>,
    pub report: String,
    pub metadata: String,
}

pub(crate) fn prepare(input: &str, envelope: &Tree, blocks: &[Tree]) -> Result<Image> {
    build(input, &checked(input, envelope, blocks)?)
}

pub(crate) fn build(input: &str, plan: &Plan) -> Result<Image> {
    let mut data = invoke(
        "cmtt-build",
        vec![
            Value::Json(plan.continuation.clone()),
            Value::U32(BUILD_BUDGET),
        ],
    )?;
    let mut residual = read(&string(&mut data, "text")?)?;
    let records = project(json_as_array(take(&mut data, "origins")?))?;
    let public = names(&mut data)?;
    if public != plan.public || records.len() != residual.len() {
        return Err(invalid());
    }
    let sites: BTreeMap<_, _> = plan
        .templates
        .iter()
        .map(|t| ((t.start, t.end), t))
        .collect();
    let mut origins = Vec::with_capacity(records.len());
    for (tree, record) in residual.iter_mut().zip(records) {
        let info = origin(record, input)?;
        let (_, parts) = tree.form()?;
        if parts.first().ok_or_else(invalid)?.atom()? != info.name {
            return Err(invalid());
        }
        let range = (info.start, info.end);
        align(tree, sites.get(&range).copied(), range);
        origins.push(info);
    }
    Ok(Image {
        residual,
        public,
        origins,
        report: string(&mut data, "report")?,
        metadata: plan.metadata.clone(),
    })
}

#[cfg(test)]
mod inspection {
    use crate::{Kind, Result};

    fn trace(source: &str) -> Result<String> {
        Ok(crate::prepare(source)?.stage_report().unwrap().to_owned())
    }

    #[test]
    fn a_single_stage_shows_the_same_hygienic_slots_as_the_residual_program() {
        let source = include_str!("../../examples/generated-inc.risp");
        let report = trace(source).unwrap();
        let ready = crate::prepare(source).unwrap();
        let slot = |kind| {
            &ready
                .origins()
                .iter()
                .find(|o| o.kind == kind)
                .unwrap()
                .name
        };
        assert!(report.starts_with("Stage 1\n"), "{report}");
        assert!(report.contains(&format!("inc → {}", slot("template"))));
        assert!(report.contains("(code () U32 1)"));
        let body = format!("(add x ({}))", slot("lift"));
        assert!(report.contains(&body) && ready.residual().contains(&body));
        assert!(!report.contains("(splice") && !report.contains("theorem"));
    }

    #[test]
    fn every_stage_includes_active_exports_and_only_reachable_packages() {
        let source = "(staged 2 (base)
            (emit next () U32 (code () (Code () U32)
                (glet unused (Code () U32) (lift U32 9876)
                    (code () U32 (splice () U32 (lift U32 (add 2 3)))))))
            (emit zero () U32 (code () (Code () U32) (lift U32 0))))";
        let report = trace(source).unwrap();
        let (first, last) = report.split_once("Stage 2\n").unwrap();
        for step in [first, last] {
            assert!(step.contains("next →") && step.contains("zero →"), "{step}");
        }
        assert!(first.contains("(splice () U32 (lift U32 (add 2 3)))"));
        assert!(last.contains("(code () U32 5)") && last.contains("(code () U32 0)"));
        assert!(!last.contains("9876") && !last.contains("splice"));
    }

    #[test]
    fn an_invalid_generator_fails_before_showing_any_packages() {
        let bad = "(staged 1 (base) (emit f () U32 (lift U32 #f)))";
        assert_eq!(trace(bad).unwrap_err().kind, Kind::StaticError);
    }

    #[test]
    fn an_oversized_trace_ends_with_a_notice_at_a_package_boundary() {
        let literal = "雪".repeat(90_000);
        let source =
            format!(r#"(staged 1 (base) (emit text () String (code () String "{literal}")))"#);
        let report = trace(&source).unwrap();
        assert!(report.len() < 256 * 1024);
        assert!(report.contains("trace truncated") && !report.contains("雪"));
    }
}
