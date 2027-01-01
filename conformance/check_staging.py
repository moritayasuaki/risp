"""Certify residual syntax, backward helper edges and public signatures against source origins in Lean."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import tempfile

from compare_rust import ROOT, cases
from staged_generator import Generator, module_observation


def forms(text):
    """Recover proper S-expressions independently; the Rust reader validated these bytes."""
    stack = [[]]
    for t in re.findall(r';[^\n]*|"(?:\\[\s\S]|[^"\\])*"|[()]|[^();"\s]+', text):
        if t.startswith(";"):
            continue
        if t == "(":
            stack.append([])
        elif t == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(t)
    if len(stack) != 1:
        raise ValueError("unbalanced tree")
    return stack.pop()


def tree(t):
    if isinstance(t, str):
        return "(.atom " + json.dumps(t) + ")"
    return "(Tree.ofList [" + ", ".join(tree(item) for item in t) + "])"


def signature(types, result):
    return f"⟨{tree(types)}, {tree(result)}⟩"


@dataclass
class Slot:
    types: list
    result: object
    actuals: list


@dataclass
class Lift:
    ty: str


def template(t):
    if isinstance(t, Slot):
        return f"(.slot {signature(t.types,t.result)} {template(t.actuals)})"
    if isinstance(t, Lift):
        return f"(.lifted {tree(t.ty)})"
    if isinstance(t, list) and t and t[0] == "splice":
        _, types, ret, _, *args = t
        return template(Slot(types, ret, args))
    if isinstance(t, list) and t and t[0] not in ("quote", "symbol"):
        pieces = [template(x) for x in t]
        return "(.cons " + " (.cons ".join(pieces) + " (.literal .nil)" + ")" * len(t)
    return "(.literal " + tree(t) + ")"


def call(runner, cmd, text, *flags):
    return subprocess.check_output([runner, cmd, *flags, "-"], input=text, text=True)


def checked(name, source, runner, corrupt=False):
    residual_text = call(runner, "residual", source, "--raw")
    if name in {"generated-inc", "generated-inc.risp"} and source == (ROOT / "examples/generated-inc.risp").read_text():
        # The archived proof fixes two private names and one wrapper binder.
        # Apply that one fixed renaming to the reference, never the candidate.
        proved = (ROOT / "examples/generated-inc.residual.risp").read_text()
        expected = (proved.replace("__risp_stage_2", "__cm-package-0")
                    .replace("__risp_stage_3", "__cm-package-1").replace("arg0", "__cm-arg-0"))
        if residual_text != expected:
            raise ValueError("generated increment differs from the renamed reference")
    residual = forms(residual_text)
    origins = json.loads(call(runner, "origins", source))
    public = re.fullmatch(r"Ready \(([^()]*)\)\s*", call(runner, "check", source))[1].split()
    staged, = [form for form in forms(source) if form[0] != "lf"]
    _, _, (_, *base), *exports = staged
    prescribed = [b[1] for b in base if b[0] == "def"] + [e[1] for e in exports]
    if set(prescribed) != set(public) or len(prescribed) != len(public):
        raise ValueError(f"public names differ in {name}")
    if len(origins) != len(residual):
        raise ValueError("residual/origin length mismatch")
    defs, expects, public_sigs = [], [], {}
    for i, (decl, o) in enumerate(zip(residual, origins)):
        src, = forms(source[o["start"]:o["end"]])
        op, target, generics, params, result, body = decl
        arg_types = [p[-1] for p in params]
        sig = signature(arg_types, result)
        defs.append(f"⟨{json.dumps(target)}, {sig}, {tree(decl)}⟩")
        private = o["kind"] in ("lift","template")
        if private and re.search(rf"(?<![a-zA-Z0-9_-]){re.escape(target)}(?![a-zA-Z0-9_-])", source):
            raise ValueError("generated name collides with a source atom")
        if o["kind"] == "base":
            expected = base[i]
            if src != expected:
                raise ValueError("base origin differs from declaration")
            expected_name = expected[1]
            public_entry = expected[0] == "def"
            shape = f"(.literal {tree(expected)})"
        elif o["kind"] == "template":
            code, formal, ret, expr = src
            if code != "code":
                raise ValueError("template points outside a code literal")
            expected_name = o["name"]
            shape = template(["def",expected_name,[],formal,ret,expr])
            public_entry = False
        elif o["kind"] == "lift":
            op, ty, _ = src
            if op != "lift":
                raise ValueError("lift origin differs from source")
            expected_name = o["name"]
            shape = template(["def",expected_name,[],[],ty,Lift(ty)])
            public_entry = False
        elif o["kind"] == "export":
            emit, expected_name, ts, ret, _ = src
            if emit != "emit" or src not in exports:
                raise ValueError("wrapper origin differs from source")
            prefix = o["calls"][0]["target"].split("package-")[0]
            formals = [[f"{prefix}arg-{j}",ty] for j,ty in enumerate(ts)]
            shape = template(["def", expected_name, [], formals, ret, Slot(ts,ret,[n for n,_ in formals])])
            public_entry = True
        else:
            raise ValueError(f"unrecognized origin {o['kind']}")
        actual_name = json.dumps(expected_name)
        if public_entry:
            public_sigs[expected_name] = sig
        expects.append(f"⟨{actual_name}, {sig}, {shape}, {str(private).lower()}, {str(public_entry).lower()}⟩")
    pub = "[" + ", ".join(f"({json.dumps(n)}, {public_sigs[n]})" for n in public) + "]"
    def listcode(seq):
        return "[" + ",\n".join(seq) + "]"
    assert expects and defs
    out = f"def e : List Expected := {listcode(expects)}\ndef d : List Definition := {listcode(defs)}\ndef p : Context := {pub}\n"
    out += "example : Certified e d p := (check_iff ..).mp (by decide)\n"
    if corrupt:
        out += 'example : check e d (("bogus", ⟨.nil,.nil⟩)::p) = false := by decide\n'
        out += 'example : check e d.reverse p = false := by decide\n'
        out += 'example : check e (d.map fun x => {x with body := .atom "bad"}) p = false := by decide\n'
    actual_defs = {d[1]:d for d in residual}
    origin_defs = {o["name"]:o for o in origins}
    def site(o):
        decl, = forms(source[o["start"]:o["end"]])
        return decl
    gen = Generator(tree, signature)
    for i, (_,f,ts,ret,expression) in enumerate(exports):
        stages = int(staged[1])-1
        body=gen.expr(expression,stages,[])
        sig=signature(ts,ret)
        target = actual_defs[f][-1][0]
        observed = module_observation(actual_defs[target],origin_defs,actual_defs,site)
        out += f"def gen{i} : Expr {stages} [] [] (tower {stages} {sig}) := {body}\n"
        out += f"example : observe (generate gen{i}) = {tree(observed)} := by cbv\n"
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", default=str(ROOT / "target/debug/risp"))
    parser.add_argument("--file", type=Path, help="check one staged module and its public generators")
    args = parser.parse_args()
    blocks = [(n,s) for n,s,k in cases() if k=="accept" and "(staged " in s]
    blocks.append(("generated-inc", (ROOT / "examples/generated-inc.risp").read_text(encoding="ascii")))
    for depth in range(1,6):
        for count in (0,1,4,7):
            generator = (f"(fold-u32 {count} (prev (Code (U32) U32) (code ((x U32)) U32 x)) "
                         "(code ((x U32)) U32 (add 1 (splice (U32) U32 prev x))))")
            tower = "(Code (U32) U32)"
            for _ in range(depth-1):
                generator = f"(code () {tower} {generator})"
                tower = f"(Code () {tower})"
            blocks.append((f"depth-{depth}-fold-{count}",
                           f"(staged {depth} (base) (emit plus (U32) U32 {generator}))"))
    if args.file is not None:
        blocks = [(args.file.name, args.file.read_text(encoding="ascii"))]
    code = ["import Staging\nopen Risp.Staging Risp.Staging.Build\nset_option maxRecDepth 16384\nset_option maxHeartbeats 4000000"]
    for i,(name,src) in enumerate(blocks):
        code.append(f"namespace Case{i}\n"+checked(name,src,args.runner,corrupt=i==0)+f"end Case{i}")
    with tempfile.TemporaryDirectory(prefix="risp-stage-check-") as tmp:
        proof = Path(tmp)/"Check.lean"
        proof.write_text("\n\n".join(code))
        subprocess.run(["lake","env","lean",proof],cwd=ROOT,check=True)
    print(f"Lean certified {len(blocks)} Rust-generated residuals, matched all typed generator results, and rejected three damaged certificates.")


if __name__ == "__main__":
    main()
