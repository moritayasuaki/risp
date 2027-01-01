"""Elaborate generated structural typing certificates and reject wrong IR."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def blocks(name):
    return re.findall(r"```lisp\n(.*?)\n```", (ROOT / name).read_text(), re.S)


def main():
    subprocess.run(["lake", "build", "coreCheck", "CoreCalls"], cwd=ROOT, check=True)
    subprocess.run(["cargo", "build", "--offline", "-p", "risp-interpreter", "--bin", "risp"],
                   cwd=ROOT, check=True)
    programs = [x for x in blocks("spec/risp-kernel-spec.md") if x.startswith(";; accept")]
    ordinary = next(x for x in blocks("spec/risp-interpreter-spec.md") if x.startswith("(def is-cons "))
    programs.extend([ordinary, (ROOT/"ownership/last-use.risp").read_text(),
                     (ROOT/"fuel/extra.risp").read_text(), blocks("risp-replay-fuel.md")[0]])
    programs.extend(x for x in blocks("spec/risp-kernel-spec.md") if x.startswith("(staged") and "emit inc " in x)
    programs.append(next(x for x in blocks("spec/risp-interpreter-spec.md") if x.startswith("(staged 1")))
    certificates = []
    emitter = ROOT / "target/debug/risp"
    for source in programs:
        certificates.append(subprocess.check_output([emitter,"certificate","-"], input=source, text=True))
    with tempfile.TemporaryDirectory(prefix="risp-core-types-") as d:
        negative=[x for x in blocks("spec/risp-kernel-spec.md") if x.startswith(";; reject")]
        negative.extend([ordinary+"\n"+x for x in blocks("spec/risp-interpreter-spec.md") if x.startswith(("(def before ","(def bad-child "))])
        negative.append((ROOT/"ownership/write-before-read.risp").read_text())
        negatives=negative+["(def bad () () U32 unknown)","(def bad () () Unit (drop 0))",
                            "(def bad () () (Fn () U32) (lambda () U32 wrong))","(quote x!)","("]
        requested=programs+negatives
        lean_core=ROOT/".lake/build/bin/coreCheck"
        for original in requested:
            # Staging has an independent Lean check. Here the graph checker
            # receives exactly the ordinary residual before any backend lowering.
            source=original
            if original.startswith("(staged"):
                source=subprocess.check_output([emitter,"residual","--raw","-"],input=original,text=True)
            f=Path(d)/"input.risp"
            f.write_text(source)
            rust=subprocess.run([emitter,"check",f],capture_output=True,text=True)
            lean=subprocess.run([lean_core,f],capture_output=True,text=True)
            def observed(p):
                if p.returncode==0:
                    return p.stdout.strip()
                return re.split(r"[: ]",p.stderr.strip(),maxsplit=1)[0]
            if observed(rust)!=observed(lean):
                raise AssertionError((source,rust,lean))
        print(f"Independent Lean/Rust preparation agreed on {len(requested)} core or residual modules.")
        def verify(contents, wanted):
            f = Path(d)/"Checked.lean"
            f.write_text(contents)
            r = subprocess.run(["lake", "env", "lean", f], cwd=ROOT, capture_output=True, text=True)
            if (r.returncode == 0) != wanted:
                raise AssertionError(r.stdout + r.stderr)
            return r.stdout
        # One Lean process. Each independently prepared module has a fresh namespace.
        all_modules = "import CoreTyping\n" + "\n".join(
            s.removeprefix("import CoreTyping\n").replace("Risp.Certificate",f"Risp.Fixture{i}")
            for i,s in enumerate(certificates))
        out = verify(all_modules, True)
        assert out.count("depends on axioms") == len(certificates) and "sorryAx" not in out
        corruptions = [
            ('(.load 1)', '(.load 0)'),
            ('(.owner ⟨2, []⟩ true)', '(.owner ⟨2, []⟩ false)'),
            ('(.value .word) []', '(.value .bool) []'),
            ('(.setRoot 0)', '(.setRoot 2)'),
            ('(.reborrow ', '(.load '),
        ]
        for old,new in corruptions:
            text=next(s for s in certificates if old in s)
            verify(text.replace(old,new,1),False)
        # A same-typed binder collision previously survived structural checking.
        # Both definitions still type-check, so this rejection must come from identity freshness.
        simple = "(def test () ((arg U32)) U32 (begin (let hold U32 1) arg))"
        fresh = subprocess.check_output([emitter, "certificate", "-"], input=simple, text=True)
        assert fresh.count(".bind 1 false") == 1
        collision = fresh.partition("theorem typed")[0].replace(".bind 1 false", ".bind 0 false")
        verify(collision + """
example : image.defs.all (fun d => accepted image.program d.sig d.body) = true := by decide
example : image.valid = false := by decide
end Risp.Certificate
""", True)
    print(f"Lean checked {len(certificates)} actual Rust IR modules and rejected {len(corruptions)+1} corruptions.")


if __name__ == "__main__":
    main()
