use risp_kernel::{numbers::*, prepare, Kind};

#[test]
fn strict_dates_and_extreme_offsets() {
    for bad in [
        "0000-01-01",
        "2023-02-29",
        "1900-02-29",
        "2100-02-29",
        "2000-00-01",
        "2000-01-00",
        "2000-04-31",
        "2000-13-01",
        "2024-2-09",
        "2000-01-01T00:00:00Z",
        "２０２４-01-01",
    ] {
        assert_eq!(Date::parse(bad), None, "{bad}");
    }
    let first = Date::parse("0001-01-01").unwrap();
    let last = Date::parse("9999-12-31").unwrap();
    assert_eq!(first, Date::default());
    assert_eq!(date_days_between(first, last), 3652058);
    assert_eq!(date_add_days(last, -3652058), (true, first));
    assert_eq!(date_add_days(first, 3652058), (true, last));
    for (d, n) in [(last, 1), (first, -1), (last, i64::MAX), (first, i64::MIN)] {
        assert_eq!(date_add_days(d, n), (false, first));
    }
}

#[test]
fn every_day_of_a_gregorian_cycle_round_trips() {
    let mut d = Date::parse("1800-01-01").unwrap();
    let start = d;
    for n in 0..146097 {
        assert_eq!(date_days_between(start, d), n);
        assert_eq!(date_weekday(d), (n + 2) % 7 + 1);
        assert_eq!(Date::parse(&date_format(d)), Some(d));
        let (ok, next) = date_add_days(d, 1);
        assert!(ok && next > d);
        d = next;
    }
    assert_eq!(date_format(d), "2200-01-01");
}

#[test]
fn checked_arithmetic_and_float_edges() {
    for (a, b) in [(0, 0), (i64::MAX, 0), (i64::MIN, -1)] {
        assert_eq!(i64_div(a, b), (false, 0));
        assert_eq!(i64_rem(a, b), (false, 0));
    }
    assert_eq!(i64_checked_add(i64::MAX, 1), (false, 0));
    assert_eq!(i64_checked_sub(i64::MIN, 1), (false, 0));
    assert_eq!(i64_checked_mul(i64::MIN, -1), (false, 0));
    assert_eq!(i64_checked_add(i64::MIN, i64::MAX), (true, -1));
    assert_eq!(i64_neg(i64::MIN), i64::MIN);
    assert_eq!(f64_to_i64(2f64.powi(63)), (false, 0));
    assert_eq!(f64_to_i64(-2f64.powi(63)), (true, i64::MIN));
    assert_eq!(f64_to_i64(f64::NAN), (false, 0));
    assert_eq!(f64_to_i64(f64::INFINITY), (false, 0));
    assert_eq!(i64_to_u32(-1), (false, 0));
    assert_eq!(i64_to_u32(u32_to_i64(u32::MAX)), (true, u32::MAX));
    assert!(!f64_equal(f64::NAN, f64::NAN));
    assert_eq!(Float::new(f64::NAN), Float::new(-f64::NAN));
    assert_ne!(Float::new(0.0), Float::new(-0.0));
}

#[test]
fn scalar_literals_reject_wrong_ranges_and_datum_quotes() {
    for bad in [
        "4294967296",
        "+9223372036854775808",
        "-9223372036854775809",
        "1.2e999",
        "3.0i64",
    ] {
        assert_eq!(
            prepare(&format!("(def f () () I64 {bad})"))
                .unwrap_err()
                .kind,
            Kind::ReadError
        );
    }
    for lit in ["-2", "+2", "2i64", "2.3", "0f64"] {
        assert!(prepare(&format!("(def f () () Datum (quote {lit}))")).is_err());
    }
}
