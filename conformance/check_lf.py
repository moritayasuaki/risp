"""Check the same LF declarations in Rust and with Lean derivation certificates over their residuals."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_staging import ROOT, forms


def source(t):
    return t if isinstance(t,str) else "("+" ".join(source(x) for x in t)+")"


def app(fn, arg):
    return f"(.app {fn} {arg})"


class Elaborator:
    def __init__(self):
        indexed = ["Pi",["f","WordFn"],["Pi",["a","Word"],["Pi",["b","Word"],"type"]]]
        self.kinds = {"Word":"type", "WordFn":"type", "Returns":indexed, "WordAffine":indexed}
        self.kinds["FileWriter"] = "type"
        self.kinds["WritesText"] = ["Pi", ["f","FileWriter"], "type"]
        self.kinds["WriterFactory"] = "type"
        self.kinds["LogsThenWritesCaptured"] = ["Pi", ["f","WriterFactory"], "type"]
        self.rules = {}

    def expression(self,t,ctx,expected=None,expected_ctx=None):
        """Use a written Π or ascription to supply an explicit lambda domain in certificates."""
        if isinstance(t,str):
            if t.isdigit():
                return f"(.word {int(t)})"
            if t in ctx:
                return f"(.var {ctx.index(t)})"
            if t in self.rules:
                return f"(.rule {json.dumps(t)})"
            return f"(.earlier {json.dumps(t)})"
        op,*args=t
        if op=="core":
            return f"(.core {json.dumps(args[0])})"
        if op=="by-run":
            f,n,k=args
            return f"(.byRun {json.dumps(f)} {n} {k})"
        if op=="by-affine":
            return f"(.rule (Affine.key {json.dumps(args[0])}))"
        if op in ("file-writer", "by-write-file"):
            prefix = "#writer/" if op=="file-writer" else "#write-file/"
            return f"(.rule {json.dumps(prefix + args[0])})"
        if op in ("writer-factory", "by-writer-factory"):
            return f"(.rule {json.dumps('#' + op + '/' + args[0])})"
        if op=="the":
            ty,value=args
            body=self.expression(value,ctx,ty,ctx)
            return f"(.ascribe {self.typ(ty,ctx)} {body})"
        if op=="app":
            return app(*(self.expression(a,ctx) for a in args))
        if op=="lam":
            pi,(bound,dom),rest=expected
            if pi!="Pi":
                raise ValueError("lambda needs a Π domain")
            env=ctx if expected_ctx is None else expected_ctx
            value=self.expression(args[1],[args[0],*ctx],rest,[bound,*env])
            return f"(.lam {self.typ(dom,env)} {value})"
        raise ValueError(op)

    def typ(self,t,ctx):
        if isinstance(t,str):
            if t not in self.kinds:
                raise ValueError(f"unknown family {t}")
            return f"(.family {json.dumps(t)})"
        op,*args=t
        if op=="Pi":
            (n,dom),codom=args
            return f"(.pi {self.typ(dom,ctx)} {self.typ(codom,[n,*ctx])})"
        ty=self.typ(op,ctx)
        for a in args:
            ty=app(ty,self.expression(a,ctx))
        return ty

    def kind(self,t,ctx):
        if t == "type":
            return ".type"
        op,(name,domain),range_=t
        if op != "Pi":
            raise ValueError("invalid family kind")
        return f"(.pi {self.typ(domain,ctx)} {self.kind(range_,[name,*ctx])})"


def check_case(runner,text,expected,writer=False):
    program=forms(text)
    erased="\n".join(source(x) for x in program if x[0]!="lf")
    def call(cmd,s,*flags):
        return subprocess.run([runner,cmd,*flags,"-"],input=s,text=True,capture_output=True)
    verdict=call("check",text)
    actual=verdict.returncode==0
    if actual!=expected or (not expected and not verdict.stderr.startswith(("StaticError","FrontError"))):
        raise ValueError(f"Rust did not report the expected verdict: {verdict.stderr}")
    residual=call("residual",erased,"--raw")
    if residual.returncode:
        raise ValueError(residual.stderr)
    public_result=call("check",erased)
    if public_result.returncode:
        raise ValueError(public_result.stderr)
    if expected:
        with_proofs=call("residual",text,"--raw")
        if with_proofs.returncode or forms(with_proofs.stdout)!=forms(residual.stdout) or verdict.stdout!=public_result.stdout:
            raise ValueError("accepted proof declarations changed the residual or public map")
    public=public_result.stdout.strip().removeprefix("Ready (").removesuffix(")").split()
    code = [f"def visible : List String := [{', '.join(map(json.dumps,public))}]"]
    text_input = "(" + json.dumps(residual.stdout, ensure_ascii=False) + " : String).toUTF8"
    if writer:
        code.extend([
            "def prepared := Risp.IOFront.prepare " + text_input,
            '#eval show IO Unit from do\n  unless prepared.toOption.isSome do throw (IO.userError "invalid writer residual")',
            "def sig0 : Signature := ⟨builtinKind, fun key => prepared.toOption.bind " +
            "(fun m => Risp.WriteContract.ruleType m visible key <|> Risp.WriterFactoryContract.ruleType m visible key), " +
            "fun _ => false, fun _ _ _ => none⟩",
        ])
    else:
        code.extend([
            "def prepared := Risp.Core.Graph.prepare " + text_input,
            '#eval show IO Unit from do\n  unless prepared.toOption.isSome do throw (IO.userError "invalid core residual")',
            "def residual : Risp.Core.Module := (prepared.toOption.map (fun c => c.source.image)).getD ⟨[],[]⟩",
            "def sig0 : Signature := ⟨builtinKind, Affine.ruleType residual visible, " +
            "fun n => visible.contains n && Risp.Machine.Canonical.eligible residual n, " +
            "Risp.LF.FullCore.signatureReplay residual 100000⟩",
        ])
    elab=Elaborator()
    ds=[d for block in program if block[0]=="lf" for d in block[1:]]
    code.append("def ordered0 : OrderedSignature := ⟨sig0, []⟩")
    for i,(kind,n,ty,*value) in enumerate(ds):
        accepted=(expected or i!=len(ds)-1)
        name=json.dumps(n)
        if kind=="family":
            declaration=f".family {name} {elab.kind(ty,[])}"
            elab.kinds[n]=ty
        elif kind=="rule":
            declaration=f".rule {name} {elab.typ(ty,[])}"
            elab.rules[n]=ty
        elif kind=="theorem":
            proof=elab.expression(value[0],[],expected=ty)
            code.append(f"def proof{i} : ProofExpr := {proof}")
            declaration=f".theoremDef {name} {elab.typ(ty,[])} proof{i}"
        else:
            raise ValueError(f"unknown LF declaration {kind}")
        code.append(f"def decl{i} : Decl := {declaration}")
        result=f"acceptDecl 128 ordered{i} decl{i}"
        code.append(f"#eval show IO Unit from do\n  unless ({result}).isSome == {str(accepted).lower()} do\n    throw (IO.userError \"unexpected ordered LF verdict at {i}\")")
        if accepted:
            code.append(f"def ordered{i+1} : OrderedSignature := (({result}).map Subtype.val).getD ordered{i}")
    all_decls=", ".join(f"decl{i}" for i in range(len(ds)))
    code.append(f"#eval show IO Unit from do\n  unless (checkDecls 128 ordered0 [{all_decls}]).isSome == {str(expected).lower()} do\n    throw (IO.userError \"unexpected LF module verdict\")")
    return "\n".join(code)


def staged_contract(runner, name):
    """Use the selected interpreter for the contract and its staged constructors."""
    executable = shutil.which(runner)
    if executable is None:
        raise FileNotFoundError(runner)
    risp = str(Path(executable).resolve())
    return subprocess.check_output(
        [risp, f"lf/contracts/{name}.risp", "--emit"],
        text=True, cwd=ROOT, env={**os.environ, "RISP": risp},
    )


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runner",default=str(ROOT/"target/debug/risp"))
    args=p.parse_args()
    direct=(ROOT/"lf/return-proof.risp").read_text()
    lf="(lf"+direct.split("(lf",1)[1]
    staged="(staged 1 (base) (emit inc (U32) U32 (code ((x U32)) U32 (add x 1))))\n"+lf
    extra="""
(lf
  (family Mark (Pi (n Word) type))
  (rule intro (Pi (n Word) (Mark n)))
  (theorem introWord (Pi (n Word) (Mark n)) (lam x (app intro x)))
  (theorem at (Mark (app (the (Pi (j Word) Word) (lam j j)) 41)) (app introWord 41))
  (family Seen (Pi (proof (Returns (core inc) 41 42)) type))
  (rule use (Pi (pr (Returns (core inc) 41 42)) (Seen pr)))
  (theorem record (Seen inc-at-41) (app use inc-at-41)))
"""
    recursive="""
(def up () ((x U32)) U32
  (if (is-zero x) 0 (add 1 (up (add x 4294967295)))))
(lf (theorem at-three (Returns (core up) 3 3) (by-run up 3 128)))
"""
    tests=[
        ("word-affine", (ROOT/"lf/word-property.risp").read_text() +
         "\n" + staged_contract(args.runner, "word-contract"), True),
        ("wrong-coefficient", "(def twice () ((x U32)) U32 (add x x)) " +
         "(lf (theorem law (WordAffine (core twice) 1 0) (by-affine twice)))", False),
        ("affine-rule-forged", "(def idword () ((x U32)) U32 x) " +
         "(lf (rule fake (WordAffine (core idword) 0 7)))", False),
        ("shipped-generator", (ROOT / "examples/generated-inc.risp").read_text(encoding="ascii"), True),
        ("recursive",recursive,True),
        ("different-function","(def twin () ((x U32)) U32 (add x 1))\n"+
          direct.split("  (theorem specialize",1)[0].replace("(by-run inc","(by-run twin")+")",False),
        ("unknown-theorem",direct+"(lf (theorem early Word later))",False),
        ("rule-builtin",direct+"(lf (rule spoof (Returns (core inc) 0 7)))",False),
        ("duplicate",direct+"(lf (family Duplicate type) (family Duplicate type))",False),
        ("wrong-kind",direct+"(lf (family Test (Pi (x (Returns 1 2 3)) type)))",False),
        ("ordinary",direct+extra,True),("staged",staged+extra,True),
        ("wrong-word",direct.split("  (theorem specialize",1)[0].replace("41 42)","41 43)")+")",False),
        ("bound-zero",direct.split("  (theorem specialize",1)[0].replace("41 32)","41 0)")+")",False),
        ("wrong-index",staged.replace("app h 41","app h 40"),False),
        ("evidence-index",direct+extra.replace("(Seen inc-at-41) (app use inc-at-41)",
          "(Seen (by-run inc 41 64)) (app use inc-at-41)"),False),
    ]
    code=["import LFAffine\nimport LFWriteContract\nimport LFWriterFactory\nimport CoreEvidence\nopen Risp.LF\nset_option maxRecDepth 8192"]
    for i,(label,src,expected) in enumerate(tests):
        code.append(f"namespace Case{i}\n"+check_case(args.runner,src,expected)+f"\nend Case{i}")
    writer = (ROOT/"lf/write-text.risp").read_text()
    contract = staged_contract(args.runner, "write-text")
    writer_cases = [
        (writer + contract, True),
        (writer.replace("(write-file path text)", "(write-file text path)") + contract, False),
        (writer.replace("(write-file path text)", '(begin (eprint "log") (write-file path text))') + contract, False),
        (writer + "(lf (rule forge (WritesText (file-writer save))))", False),
    ]
    for i,(src,expected) in enumerate(writer_cases):
        code.append(f"namespace Writer{i}\n"+check_case(args.runner,src,expected,writer=True)+f"\nend Writer{i}")
    factory_module = (ROOT/"examples/factory-io.risp").read_text()
    law = staged_contract(args.runner, "writer-factory")
    factory = source(next(t for t in forms(factory_module) if t[:2] == ["def", "writer"]))
    different = factory.replace("writer", "another")
    renamed = factory.replace("path", "folder").replace("text", "payload")
    factory_cases = [
        (factory, law, True),
        (renamed.replace('"opening"', '"雪; (new file)"'), law, True),
        (factory.replace('(eprint "opening")', '(drop (eprint "opening"))'), law, True),
        (factory.replace('eprint', 'print'), law, False),
        (factory.replace('(eprint "opening")', ''), law, False),
        (factory.replace('(eprint "opening")', '(eprint "opening") (eprint "again")'), law, False),
        (factory.replace('write-file path text', 'write-file text path'), law, False),
        (factory.replace('write-file path text', 'write-file "path" text'), law, False),
        (factory.replace('write-file path text', 'write-file path "text"'), law, False),
        (factory.replace('((text String))', '((path String))').replace('write-file path text', 'write-file "fixed" path'), law, False),
        (factory.replace('(write-file path text)', '(begin (eprint "extra") (write-file path text))'), law, False),
        (factory.replace('(write-file path text)', '(if #f (write-file path text) (unit))'), law, False),
        (factory + different, law.replace('(by-writer-factory writer)', '(by-writer-factory another)'), False),
        (factory, '(lf (rule forge (LogsThenWritesCaptured (writer-factory writer))))', False),
    ]
    # The small standalone LF trial checks the factory itself. The complete
    # module also has general higher-order clients, checked by Rust and Lean.
    spec = importlib.util.spec_from_file_location("lf_reference", ROOT/"lf/risp-lf-check.py")
    trial = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(trial)
    for i, (definition, contract, expected) in enumerate(factory_cases):
        src = definition + "\n" + contract
        try:
            trial.prepare(src)
            trial_ok = True
        except trial.StaticError:
            trial_ok = False
        if trial_ok != expected:
            raise ValueError(f"unexpected LF trial verdict for factory case {i}")
        code.append(f"namespace Factory{i}\n"+check_case(args.runner,src,expected,writer=True)+f"\nend Factory{i}")
    code.append("namespace ShippedFactory\n"+check_case(args.runner,factory_module+"\n"+law,True,writer=True)+"\nend ShippedFactory")
    with tempfile.TemporaryDirectory(prefix="risp-lf-certificate-") as tmp:
        path=Path(tmp)/"Proofs.lean"
        path.write_text("\n\n".join(code))
        subprocess.run(["lake","env","lean",path],cwd=ROOT,check=True)
    count = len(tests) + len(writer_cases) + len(factory_cases) + 1
    print(f"Lean checked Rust's LF verdicts for {count} modules with replay, arithmetic, direct writes and captured writer factories.")


if __name__=="__main__":
    main()
