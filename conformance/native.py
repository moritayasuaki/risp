"""Compare §19 calls on prepared modules through the command line and standalone binaries."""
import argparse
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RIS = ROOT / "target/debug/risp"
CHECKER = ROOT / ".lake/build/bin/CompilerCheck"


def execute(args, **kw):
    reply = subprocess.run(args, text=True, capture_output=True, timeout=60, **kw)
    if reply.returncode:
        raise RuntimeError(f"{args} failed\n{reply.stderr}")
    return reply.stdout


def cases():
    text = (ROOT / "spec/risp-kernel-spec.md").read_text()
    for tag, label, result, src in re.findall(
            r"^```lisp\n;; (staged-accept|accept)\s+([\w-]+)\s+result (.*?)\n(.*?)^```$",
            text, flags=re.MULTILINE | re.DOTALL):
        if result == "(quote (splice () Bool missing))":
            result = "(datum (cons (sym splice) (cons nil (cons (sym Bool) (cons (sym missing) nil)))))"
        elif result in ("#t", "#f"):
            result = f"(boolean {result})"
        elif result.isdecimal():
            result = f"(word {result})"
        else:
            raise ValueError(f"unexpected result in {label} ({tag})")
        yield label, src, ["run"], result
    yield "lf-inc", (ROOT / "lf/return-proof.risp").read_text(), ["inc", "(word 41)"], "(word 42)"
    lib = (ROOT / "stdlib/core.risp").read_text()
    yield "host-symbol", lib, ["singleton-symbol", "(symbol outside-program)"], "(datum (cons (sym outside-program) nil))"
    yield "improper-spine", lib, ["spine", "(datum (cons (num 9) (sym tail)))"], "(word 1)"
    yield "instantiation", "(def dup ((T Copy)) ((x T)) (Pair T T) (pair x x))", [
        "dup", "--type", "U32", "(word 4294967295)"], "(pair (word 4294967295) (word 4294967295))"


SCALAR_CALLS = {
    "host-wrap": (["score", "(word 4294967295)", "(word 1)", "(symbol high)"], "(word 0)"),
    "host-bonus": (["score", "(word 0)", "(word 17)", "(symbol high)"], "(word 17)"),
    "host-other": (["score", "(word 9)", "(word 3)", "(symbol outside)"], "(word 0)"),
    "host-mutable": (["enabled", "(boolean #f)"], "(boolean #f)"),
    "host-unit": (["ack", "unit"], "unit"),
    "host-empty": (["empty"], "(word 7)"),
}


CONSTRUCTOR_CALLS = {
    "owned-packet": (["packet", "(symbol external)", "(word 4294967295)", "(boolean #t)"],
                     "(datum (cons (sym external) (cons (num 0) (cons (bool #t) (cons (sym tail) (cons (num 7) nil))))))"),
    "owned-plain": (["packet", "(symbol fresh)", "(word 9)", "(boolean #f)"],
                    "(datum (cons (sym fresh) (cons (num 9) (cons (bool #f) (cons (sym tail) (cons (num 7) nil))))))"),
    "owned-empty": (["empty-tree"], "(datum nil)"),
}


RECURSIVE_CALLS = {
    "mutual-zero": (["select-step", "(word 0)"], "(word 1)"),
    "mutual-nonzero": (["select-step", "(word 4)"], "(word 0)"),
    "nested-dispatch": (["nested", "(word 3)"], "(word 3)"),
}


def compiler_examples():
    scalars = (ROOT / "compiler/examples/scalars.risp").read_text()
    for name, (args, expected) in SCALAR_CALLS.items():
        yield name, scalars, args, expected
    for name, value, expected in [("increment", "4294967295", "0"), ("generated-inc", "41", "42")]:
        source = (ROOT / "examples" / (name + ".risp")).read_text()
        yield name, source, ["inc", "(word " + value + ")"], "(word " + expected + ")"

    packet = (ROOT / "compiler/examples/construct.risp").read_text()
    for name, (args, expected) in CONSTRUCTOR_CALLS.items():
        yield name, packet, args, expected
    recursive = (ROOT / "compiler/examples/calls.risp").read_text()
    for name, (args, expected) in RECURSIVE_CALLS.items():
        yield name, recursive, args, expected
    library = (ROOT / "stdlib/core.risp").read_text()
    yield "library-tag", library, ["is-cons", "(datum (cons (num 2) (sym tail)))"], "(boolean #t)"


def reject(args, diagnostic):
    result = subprocess.run(args, text=True, capture_output=True, timeout=60)
    if result.returncode == 0 or diagnostic not in result.stderr:
        raise AssertionError((args, result.stdout, result.stderr))


def checked_images(tmp):
    source = ROOT / "compiler/examples/scalars.risp"
    rust = tmp / "scalar.rs"
    original = execute([RIS, "emit", source])
    rust.write_text(original)
    execute([CHECKER, "module", source, rust])
    for args in [["enabled", "(word 0)"], ["score", "(word 0)"], ["hidden"]]:
        reject([CHECKER, "predict", source, rust, *args], "InterfaceError")
    # Each altered module is still legal Rust. Check the helper as well as the body.
    for before, after in [("a.wrapping_add(b)", "a.wrapping_sub(b)"),
                          ("add32(x0, x1)", "add32(x1, x1)"),
                          ("is_zero(x0)", "is_zero(x1)")]:
        if original.count(before) != 1:
            raise AssertionError(f"expected exactly one {before!r}")
        rust.write_text(original.replace(before, after))
        reject([CHECKER, "module", source, rust], "differs from the verified translation")
    plain = ROOT / "examples/increment.risp"
    rust.write_text(execute([RIS, "emit", plain]))
    execute([CHECKER, "module", plain, rust])

    for path, mutations in [
        ("compiler/examples/construct.risp", [("Dat::Num(7u32)", "Dat::Num(8u32)")]),
        ("stdlib/core.risp", [("g1(&*x5)", "g1(&*x4)"),
                              ("make_cons(Dat::Sym(x0), Dat::Nil)", "make_cons(Dat::Nil, Dat::Sym(x0))")]),
    ]:
        source = ROOT / path
        original = execute([RIS, "emit", source])
        rust.write_text(original)
        execute([CHECKER, "module", source, rust])
        if path == "compiler/examples/construct.risp":
            reject([CHECKER, "predict", source, rust, "packet", "(word 7)", "(word 9)", "(boolean #f)"], "InterfaceError")
        for before, after in mutations:
            if original.count(before) != 1:
                raise AssertionError(f"expected exactly one {before!r}")
            rust.write_text(original.replace(before, after))
            reject([CHECKER, "module", source, rust], "differs from the verified translation")

    source = ROOT / "compiler/examples/calls.risp"
    original = execute([RIS, "emit", source])
    rust.write_text(original)
    recursive = [CHECKER, "calls", source, rust]
    reject([*recursive, "select-step", "--depth", "1", "(word 4)"], "Limit(target-depth)")
    reject([*recursive, "spin", "--depth", "100", "(word 4)"], "Limit(target-depth)")
    reject([RIS, "run", source, "spin", "--steps", "100", "(word 4)"], "Limit(runtime)")
    reject([*recursive, "select-step", "--depth", "32", "(boolean #t)"], "InterfaceError")
    before = "tmp2: fn(u32) -> u32 = g1"
    if original.count(before) != 1:
        raise AssertionError("could not locate conditional function pointer")
    rust.write_text(original.replace(before, "tmp2: fn(u32) -> u32 = g0"))
    reject([*recursive, "select-step", "--depth", "32", "(word 4)"], "differs from the verified translation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verified", action="store_true", help="check emitted code and native returns with Lean")
    verified = parser.parse_args().verified
    count = 0
    predictions = 0
    with tempfile.TemporaryDirectory(prefix="risp-calls-") as tmp:
        tmp = Path(tmp)
        if verified:
            checked_images(tmp)
        for name, source, args, expected in (*cases(), *compiler_examples()):
            file = tmp / f"{name}.risp"
            file.write_text(source)
            actual = execute([RIS, "run", file, *args]).strip()
            wrapper = tmp / "call.rs"
            wrapper.write_text(execute([RIS, "emit", file, *args]))
            binary = tmp / "call"
            execute([os.environ.get("RUSTC", "rustc"), "--edition=2024", "-Awarnings", wrapper, "-o", binary])
            raw = subprocess.check_output([binary], timeout=60)
            compiled = raw.decode("utf-8").strip()
            if verified:
                residual = tmp / "residual.risp"
                residual.write_text(execute([RIS, "residual", "--raw", file]))
                observed = tmp / "stdout"
                observed.write_bytes(raw)
                check = [CHECKER, "return", residual, observed, *args]
                execute(check)
                if name in SCALAR_CALLS or name in CONSTRUCTOR_CALLS or name in RECURSIVE_CALLS or name == "increment":
                    module = tmp / "image.rs"
                    module.write_text(execute([RIS, "emit", file]))
                    if name in RECURSIVE_CALLS:
                        assertion = [CHECKER, "calls", file, module, args[0], "--depth", "64", *args[1:]]
                    else:
                        assertion = [CHECKER, "predict", file, module, *args]
                    predicted = execute(assertion).encode("utf-8")
                    predictions += 1
                    if predicted != raw:
                        raise AssertionError((name, predicted, raw))
                if count == 0:
                    observed.write_bytes(raw.rstrip(b"\n"))
                    reject(check, "compiled output differs")
                    observed.write_bytes(b"(word 4294967294)\n")
                    reject(check, "compiled output differs")
                    reject([*check, "--steps", "0"], "Limit(runtime)")
            if (actual, compiled) != (expected, expected):
                raise AssertionError((name, args, expected, actual, compiled))
            count += 1
    if count < 18:
        raise AssertionError(f"missing native fixtures ({count})")
    if verified:
        print(f"Lean validated 5 translation units, {count} native return observations, {predictions} public-call predictions, and 18 negative controls.")
    print(f"{count} portable calls agree with both execution paths and the specified result.")


if __name__ == "__main__":
    main()
