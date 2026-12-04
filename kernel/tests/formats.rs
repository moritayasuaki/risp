use risp_kernel::formats::*;

#[test]
fn json_preserves_exact_numbers_unicode_and_missing_fields() {
    let obj = parse(r#"{"n":-1.234567890123456789e+999,"x":true,"x":null,"s":"\uD83C\uDF0D\n\""}"#)
        .unwrap();
    assert_eq!(json_get(obj.clone(), "x".into()), (true, json_null()));
    assert_eq!(json_get(obj.clone(), "absent".into()), (false, json_null()));
    assert_eq!(
        json_as_string(json_get(obj.clone(), "s".into()).1),
        (true, "🌍\n\"".into())
    );
    assert_eq!(
        json_as_number(json_get(obj.clone(), "n".into()).1),
        (true, "-1.234567890123456789e+999".into())
    );
    assert_eq!(parse(&obj.encode()).unwrap(), obj);
    assert_eq!(parse("[]").unwrap().encode(), "[]");
}

#[test]
fn json_rejects_malformed_values_with_diagnostics() {
    for input in [
        "",
        "00",
        "+1",
        "0.",
        "1e",
        "[1,]",
        "{\"a\":1,}",
        "true null",
        "\"\n\"",
        r#""\uD800""#,
        r#""\uDC00""#,
        r#""\z""#,
        r#""\uD800\u1234""#,
    ] {
        let (ok, (v, reason)) = json_parse(input.into());
        assert!(
            !ok && v == json_null() && reason.starts_with("JSON at byte"),
            "{input}"
        );
    }
    for input in ["-", "01", "nan", " 2", "2."] {
        assert!(!json_number(input.into()).0, "{input}");
    }
    assert!(parse(&format!("{}0{}", "[".repeat(129), "]".repeat(129))).is_err());
}

#[test]
fn csv_preserves_empty_rows_quotes_unicode_and_embedded_line_endings() {
    let rows: Vec<Vec<String>> = vec![
        vec![],
        vec!["".into()],
        vec!["".into(), "".into()],
        vec!["a,b".into(), "\"שלום\"".into(), "a\r\nb".into(), "".into()],
    ];
    let encoded = csv_stringify(rows.clone());
    assert!(encoded.starts_with("\r\n\"\"\r\n,\r\n"));
    assert_eq!(csv_parse(encoded), (true, (rows, String::new())));
    assert!(csv_parse(String::new()).1 .0.is_empty());
    assert_eq!(
        csv_parse("x,\ny,z".into()).1 .0,
        vec![vec!["x", ""], vec!["y", "z"]]
    );
    for input in ["bare\"quote", "\"unterminated", "\"done\"x"] {
        let (ok, (rows, reason)) = csv_parse(input.into());
        assert!(
            !ok && rows.is_empty() && reason.starts_with("CSV at byte"),
            "{input}"
        );
    }
}
