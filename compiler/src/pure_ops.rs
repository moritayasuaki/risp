//! Render pure operations with left-to-right evaluation and eager defaults.
pub(super) fn emit(op: &str, args: &[String], borrowed: bool) -> Option<String> {
    if borrowed && matches!(op, "bytes-len" | "bytes-at" | "bytes-slice") {
        return Some(format!(
            "binary::{}({})",
            op.replace('-', "_"),
            args.join(", ")
        ));
    }
    let body = match op {
        "http-status" => "a0.0",
        "http-headers" if borrowed => "a0.1.0.clone()",
        "http-body" if borrowed => "a0.1.1.clone()",
        "http-headers" => "a0.1.0",
        "http-body" => "a0.1.1",
        "string-equal" => "a0 == a1",
        "string-contains" => "a0.contains(a1.as_str())",
        "string-concat" => "a0 + a1.as_str()",
        "string-trim" => "a0.trim().to_owned()",
        "string-tail" => "a0.chars().skip(1).collect::<String>()",
        "string-split" => "a0.split(a1.as_str()).map(str::to_owned).collect::<Vec<_>>()",
        "string-join" => "a0.join(a1.as_str())",
        "parse-u32" => "match a0.parse::<u32>() { Ok(n) => (true, n), Err(_) => (false, 0u32) }",
        "format-u32" => "a0.to_string()",
        "path-join" => "std::path::Path::new(&a0).join(a1).to_string_lossy().into_owned()",
        "path-name" => {
            "std::path::Path::new(&a0).file_name().and_then(|n| n.to_str()).unwrap_or(\"\").to_owned()"
        }
        "path-parent" => {
            "std::path::Path::new(&a0).parent().and_then(|n| n.to_str()).unwrap_or(\"\").to_owned()"
        }
        "list-len" | "map-len" => "a0.len() as u32",
        "map-has" => "a0.contains_key(&a1)",
        "map-keys" if borrowed => "a0.keys().cloned().collect::<Vec<_>>()",
        "map-get-or" if borrowed => "a0.get(&a1).cloned().unwrap_or(a2)",
        "list-get-or" if borrowed => "a0.get(a1 as usize).cloned().unwrap_or(a2)",
        "map-keys" => "a0.into_keys().collect::<Vec<_>>()",
        "list-push" => "{ let mut xs = a0; xs.push(a1); xs }",
        "map-put" => "{ let mut xs = a0; xs.insert(a1, a2); xs }",
        "list-get-or" => {
            "{ let mut xs = a0; if (a1 as usize) < xs.len() { xs.swap_remove(a1 as usize) } else { a2 } }"
        }
        "map-get-or" => "{ let mut xs = a0; xs.remove(&a1).unwrap_or(a2) }",
        _ => return None,
    };
    let mut text = String::from("{ ");
    for (i, arg) in args.iter().enumerate() {
        use std::fmt::Write;
        write!(text, "let a{i} = {arg}; ").unwrap();
    }
    Some(format!("{text}{body} }}"))
}
