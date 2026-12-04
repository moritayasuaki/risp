#!/usr/bin/env python3
"""Exercise canonical replay bounds through prepare() on complete Risp/LF source."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def load_checker():
    path = Path(__file__).resolve().with_name("risp-lf-check.py")
    spec = spec_from_file_location("risp_block_trial", path)
    checker = module_from_spec(spec)
    spec.loader.exec_module(checker)
    return checker


def program(body, input_word, expected, bound):
    return f"""
(def test-block () ((x U32)) U32 {body})
(lf (theorem checked-result
      (Returns (core test-block) {input_word} {expected})
      (by-run test-block {input_word} {bound})))
"""


def bounds_check(checker, label, body, input_word, expected, minimum):
    for bound in (minimum - 1, minimum, minimum + 1):
        try:
            ready = checker.prepare(program(body, input_word, expected, bound))
        except checker.StaticError as err:
            if bound != minimum - 1 or "bound was exhausted" not in str(err):
                raise AssertionError((label, bound, str(err))) from err
        else:
            if bound < minimum:
                raise AssertionError(f"{label}: accepted insufficient fuel {bound}")
            if ready.theorems != ["checked-result"] or ready.replays != {("test-block", input_word, bound): expected}:
                raise AssertionError(f"{label}: incorrect theorem or replay {ready.replays}")
    wrong = (expected + 1) % 2**32
    try:
        checker.prepare(program(body, input_word, wrong, minimum))
    except checker.StaticError as err:
        if "bound was exhausted" in str(err) or "expected Returns" not in str(err):
            raise AssertionError(f"{label}: wrong rejection for false claim: {err}") from err
    else:
        raise AssertionError(f"{label}: accepted false return {wrong}")


def main():
    checker = load_checker()
    cases = []
    for width in (1, 2, 128):
        drops = " ".join("(drop 0)" for _ in range(width))
        cases.append((f"flat-drop-{width}", f"(begin {drops} x)", 7, 7, 4))
        # Every sibling must update the same owner even though the maximum
        # sibling height is independent of width. Start at the word boundary.
        writes = " ".join("(assign-root a (add a 1))" for _ in range(width))
        body = f"(begin (let-mut a U32 x) {writes} a)"
        cases.append((f"flat-update-{width}", body, 4294967295, width - 1, 5))

    cases.extend([
        ("empty-block", "(begin x)", 7, 7, 3),
        ("nested-block", "(begin (drop 0) (begin (drop 0) x))", 7, 7, 5),
        ("mutate-then-shadow", """(begin
          (let-mut a U32 x)
          (drop (begin (assign-root a (add a 1))
                       (let-mut a U32 99)
                       (assign-root a 3)
                       a))
          a)""", 7, 8, 7),
    ])
    for case in cases:
        bounds_check(checker, *case)
    print(f"{len(cases)} full LF source cases passed at k-1, k, and k+1, with false conclusions rejected at k.")
    print("Flat drops cost 4 at widths 1, 2 and 128. Nested drops cost 5. "
          "Effectful siblings, wraparound and shadowed writes agree with the claims.")


if __name__ == "__main__":
    main()
