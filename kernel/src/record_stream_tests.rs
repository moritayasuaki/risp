use super::{formats, record_stream::Records};
use std::io::{BufReader, Cursor};

fn records(text: &str, capacity: usize) -> Records {
    Records::new(Box::new(BufReader::with_capacity(
        capacity,
        Cursor::new(text.as_bytes().to_vec()),
    )))
}

fn check_array(text: &str) {
    for capacity in [1, 2, 11] {
        let mut input = records(text, capacity);
        let streamed: Result<Vec<_>, _> =
            std::iter::from_fn(|| input.array().transpose()).collect();
        assert_eq!(
            streamed.ok().map(formats::json_array),
            formats::parse(text).ok(),
            "capacity {capacity}, input {text}"
        );
    }
}

#[test]
fn array_grammar_agrees_across_chunk_boundaries() {
    for text in [
        "[]",
        " \t[ ]\r\n",
        "[1, 2 ,3  ]  ",
        "[0.01E+999999, -0, null, true]",
        r#"["a\"b","\\\",{"雪":[",]",{"k":0}]}]"#,
        "[,]",
        "[  , ]",
        "[1,]",
        "[1,   ]",
        "[1,,2]",
        "[1 2]",
        "[1 2,3]",
        "[[{}]",
        "[{]",
        "[[}",
        "[2]tail",
        "[1, false",
        "[{\n\"a\":[ 1 ,2 ] }]",
        "[ 01 ]",
    ] {
        check_array(text);
    }
    for depth in [127, 128, 129, 130] {
        for center in ["", "0"] {
            check_array(&format!(
                "{}{center}{}",
                "[".repeat(depth),
                "]".repeat(depth)
            ));
        }
    }
}

#[test]
fn csv_grammar_agrees_across_chunk_boundaries() {
    for text in [
        "",
        "\r",
        "\r\n\r\n",
        ",",
        "x,",
        "\"a\r\nb\",\"\",\r\n",
        "雪,🙂\n",
        " x,\"a\"\"b\"",
        "\"x\"y",
        "a\"b",
        "\"unterminated",
    ] {
        for capacity in [1, 2, 11] {
            let mut input = records(text, capacity);
            let streamed: Result<Vec<_>, _> =
                std::iter::from_fn(|| input.csv().transpose()).collect();
            let (ok, (expected, _)) = formats::csv_parse(text.into());
            assert_eq!(
                streamed.ok(),
                ok.then_some(expected),
                "capacity {capacity}, input {text}"
            );
        }
    }
}
