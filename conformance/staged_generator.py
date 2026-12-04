"""Elaborate generator syntax into the phase-indexed Lean model for differential checks."""
from dataclasses import dataclass

SCALARS = {"U32":"word", "Bool":"boolean", "Symbol":"symbol", "Unit":"unit"}


@dataclass
class Application:
    index: int
    types: list
    result: object
    args: list


def partition(raw, depth, producers):
    if not isinstance(raw, list) or not raw:
        return raw
    op, *fields = raw
    if op in ("quote","symbol"):
        return raw
    if op == "code" and len(fields)==3:
        return [op, fields[0], fields[1], partition(fields[2],depth+1,producers)]
    if op == "splice" and len(fields)>=3:
        types, result, producer, *args = fields
        if depth == 1:
            i = len(producers)
            producers.append((types,result,producer))
            return Application(i,types,result,[partition(a,depth,producers) for a in args])
        return [op,types,result,partition(producer,depth-1,producers),
                *(partition(a,depth,producers) for a in args)]
    if isinstance(raw, Application):
        return raw
    return [partition(x,depth,producers) for x in raw]


def index(i):
    return "(.there "*i + ".here" + ")"*i


def tuple_expr(items):
    if not items:
        return ".nil"
    return "(.cons " + " (.cons ".join(items) + " .nil" + ")"*len(items)


class Generator:
    def __init__(self, tree, signature):
        self.tree = tree
        self.signature = signature

    def ty(self,d,t):
        if isinstance(t,str):
            return f"(scalarTy {d} .{SCALARS[t]})"
        _, ps, ret = t
        if d==0:
            return f"(LastTy.finalCode {self.signature(ps,ret)})"
        return f"(HigherTy.code [{', '.join(self.ty(d-1,p) for p in ps)}] {self.ty(d-1,ret)})"

    def interface(self,d,params,ret):
        return f"(⟨[{', '.join(self.ty(d,p) for p in params)}], {self.ty(d,ret)}⟩ : Interface {d})"

    def opened(self,t):
        if isinstance(t,Application):
            return f"(.call {index(t.index)} {self.opened(t.args)})"
        if isinstance(t,list) and t and t[0] not in ("quote","symbol"):
            return "(.cons " + " (.cons ".join(self.opened(x) for x in t) + " (.literal .nil)" + ")"*len(t)
        return f"(.literal {self.tree(t)})"

    def expr(self,t,d,env):
        if isinstance(t,Application):
            args = tuple_expr([self.expr(a,d,env) for a in t.args])
            return f"(.slot {self.interface(d,t.types,t.result)} {index(t.index)} {args})"
        if isinstance(t,str):
            if t in ("#t","#f"):
                return f"(.scalar .boolean {str(t=='#t').lower()})"
            if t.isdigit():
                return f"(.scalar .word {int(t)})"
            return f"(.var {index(env.index(t))})"
        op,*args=t
        if op == "unit":
            return "(.scalar .unit ())"
        if op == "symbol":
            import json
            return f"(.scalar .symbol {json.dumps(args[0])})"
        if op in ("add","is-zero","symbol-equal","if"):
            constructor={"add":"add","is-zero":"isZero","symbol-equal":"equal","if":"ite"}[op]
            return f"(.{constructor} {' '.join(self.expr(x,d,env) for x in args)})"
        if op == "glet":
            name,ty,value,body=args
            return f"(.bind (d := {d}) (a := {self.ty(d,ty)}) {self.expr(value,d,env)} {self.expr(body,d,[name,*env])})"
        if op == "fold-u32":
            count,(name,ty,init),step=args
            return (f"(.fold (d := {d}) (a := {self.ty(d,ty)}) {self.expr(count,d,env)} "
                    f"{self.expr(init,d,env)} {self.expr(step,d,[name,*env])})")
        if op == "lift":
            ty,value=args
            return f"(.lift .{SCALARS[ty]} {self.expr(value,d,env)})"
        if op != "code":
            raise ValueError(f"unknown generator operator {op!r}")
        params,ret,body=args
        producers=[]
        body=partition(body,1,producers)
        prog=self.opened(body) if d==0 else self.expr(body,d-1,[p[-2] for p in params])
        ps=".nil"
        for ins,out,producer in reversed(producers):
            declaration="" if d==0 else self.interface(d-1,ins,out)+" "
            ps=f"(.cons {declaration}{self.expr(producer,d,env)} {ps})"
        inputs=[p[-1] for p in params]
        if d==0:
            return f"(.final (sig := {self.signature(inputs,ret)}) {ps} {prog})"
        return f"(.quote (d := {d-1}) (args := [{', '.join(self.ty(d-1,p) for p in inputs)}]) (r := {self.ty(d-1,ret)}) {ps} {prog})"


def module_observation(decl, origins, residuals, source_form):
    """Rename Rust slot calls by occurrence and follow their actual targets."""
    _,name,_,params,ret,actual=decl
    orig = origins[name]
    if orig["kind"]=="lift":
        return [[p[-1] for p in params],ret,actual,[]]
    if orig["kind"]!="template":
        raise ValueError("expected an allocated template or lift")
    _,_,_,written=source_form(orig)
    producers=[]
    slots=partition(written,1,producers)
    captured=[None]*len(producers)

    def walk(shape,body):
        if isinstance(shape, Application):
            callee,*args=body
            captured[shape.index]=module_observation(residuals[callee],origins,residuals,source_form)
            if len(args)!=len(shape.args):
                raise ValueError("slot arity differs")
            return ["h"*(shape.index+1),*(walk(s,r) for s,r in zip(shape.args,args))]
        if isinstance(shape,list):
            if len(shape)!=len(body):
                raise ValueError("template shape differs")
            return [walk(s,r) for s,r in zip(shape,body)]
        if shape!=body:
            raise ValueError("unsubstituted template syntax differs")
        return body

    body=walk(slots,actual)
    return [[p[-1] for p in params],ret,body,captured]
