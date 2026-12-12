//! Native boundary cases for the guards rendered from EditorBudget.lean.
//! Run on every build host without installing a sandbox in the test harness.
use risp_interpreter::repl::limits::*;

#[test]
fn given_a_reservation_then_charge_growth_before_publishing_it() {
    assert_eq!(MEMORY, 256 * 1024 * 1024);
    for live in [0, 1, MEMORY - 1, MEMORY, MEMORY + 1, usize::MAX] {
        for growth in [0, 1, MEMORY - 1, MEMORY, MEMORY + 1, usize::MAX] {
            assert_eq!(
                admits(live, growth),
                live.checked_add(growth).is_some_and(|sum| sum <= MEMORY),
                "live {live} growth {growth}"
            );
        }
    }
}

#[test]
fn given_missing_or_excessive_readings_then_stop_the_worker() {
    let limit = 5_000_000_000;
    let max = MEMORY as u64;
    assert_eq!(sample_status(0, 0), 125);
    assert_eq!(sample_status(max, limit - 1), 0);
    assert_eq!(sample_status(max, limit), 124);
    assert_eq!(sample_status(1, u64::MAX), 124);
    assert_eq!(sample_status(max + 1, 0), 123);
    assert_eq!(sample_status(u64::MAX, u64::MAX), 123);
}

#[test]
fn given_an_inherited_limit_then_never_raise_it() {
    for ceiling in [0, CPU_SECONDS, LINUX_HARD_SECONDS, MEMORY as u64] {
        for prior in [0, 1, 4, 5, 6, u64::MAX] {
            assert_eq!(cap(prior, ceiling), prior.min(ceiling));
        }
    }
}
