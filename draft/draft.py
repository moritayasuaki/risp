#!/usr/bin/env python3
"""Inspect, edit, expand and prepare revisioned Risp Draft 0.9 trees."""
import argparse
import copy
from contextlib import contextmanager
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import subprocess
from loan_goals import check as check_loans
from expansion import Expansion
from proof_goals import Inspector as ProofInspector, lf
import uuid
from dataclasses import dataclass

SCHEMA = "risp-draft/1"
PROPOSAL = "risp-suggestion/1"
MAX = 2**53 - 1
SCALARS = {"Unit", "Bool", "U32", "Symbol"}
SCRIPT_SCALARS = {"I64", "F64", "Date"}
TYPES = SCALARS | SCRIPT_SCALARS | {"Datum", "String", "Bytes", "Json"}
SORT_KEYS = {"Bool", "U32", "I64", "F64", "String", "Symbol", "Date"}
LIST_HELPERS = {"list-map": 2, "list-filter": 2, "list-fold": 3, "list-sort": 1, "list-sort-by": 2}
RESERVED = set("""def view mut shared unique via Copy Pair Fn ref ref-mut project field if begin
let let-mut borrow assign-root replace-place write-ref touch drop share reborrow unit symbol
quote pair cons add is-zero symbol-equal bool->datum u32->datum symbol->datum lambda invoke
load fn-val inst match-datum match-ref nil bool num sym""".split()) | TYPES | {"list", "List", "Map", "Result", "match-result", "let-ok", "from-tagged", "from-checked", "result-ok", "result-err"} | LIST_HELPERS.keys()
STAGED = {"staged", "base", "emit", "Code", "code", "splice", "lift", "glet", "fold-u32"}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_-]*\Z")
SPECIAL = {"bool->datum", "u32->datum", "symbol->datum"}


class DraftError(ValueError):
    pass


class FrontError(DraftError):
    pass


class StaticError(DraftError):
    pass


class OutsideProfile(DraftError):
    pass


class StaleSuggestion(DraftError):
    pass


def need(ok, message, error=FrontError):
    if not ok:
        raise error(message)


def exact(obj, keys):
    need(isinstance(obj, dict) and set(obj) == set(keys), "unexpected record shape")


def natural(n):
    return type(n) is int and 0 <= n <= MAX


def identifier(s):
    return isinstance(s, str) and (IDENT.fullmatch(s) or s in SPECIAL)


def numeral(s):
    return (isinstance(s, str) and re.fullmatch(r"[0-9]+", s) is not None
            and len(s.lstrip("0")) <= 10 and int(s.lstrip("0") or "0") < 2**32)


def numeric_type(s):
    if not isinstance(s, str):
        return None
    integer = s.removesuffix("i64")
    if (integer != s or s.startswith(("+", "-"))) and re.fullmatch(r"[+-]?[0-9]+", integer):
        digits = integer.lstrip("+-").lstrip("0") or "0"
        if len(digits) <= 19 and int(digits) < 2**63 + int(integer.startswith("-")):
            return "I64"
        return None
    real = s.removesuffix("f64")
    if (real != s or any(c in real for c in ".eE")) and re.fullmatch(
            r"[+-]?(?:[0-9]+(?:[.][0-9]*)?|[.][0-9]+)(?:[eE][+-]?[0-9]+)?", real):
        if math.isfinite(float(real)):
            return "F64"
    return None


def atom(s):
    return identifier(s) or numeral(s) or numeric_type(s) or s in ("#t", "#f")


def keys_once(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate JSON field")
        result[key] = value
    return result


def parse_json(text):
    return json.loads(text, object_pairs_hook=keys_once)


def digest(doc):
    data = json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    return hashlib.sha256(data).hexdigest()


def location(path):
    return "/forms" + "".join("/" + str(i) for i in path)


def form(x, head, length=None):
    return (isinstance(x, list) and len(x) > 0 and x[0] == head
            and (length is None or len(x) == length))


def is_string(node):
    return isinstance(node, dict) and set(node) == {"string"}


def validate_tree(node, ids):
    if is_string(node):
        text = node["string"]
        need(isinstance(text, str) and all(not 0xd800 <= ord(c) <= 0xdfff for c in text),
             "expected a Unicode string")
    elif isinstance(node, dict):
        exact(node, ("id", "hole"))
        n = node["id"]
        need(natural(n) and n < MAX and n not in ids, "invalid or duplicate hole ID")
        need(node["hole"] in ("type", "expr"), "unknown hole sort")
        ids[n] = node["hole"]
    elif isinstance(node, list):
        for child in node:
            validate_tree(child, ids)
    else:
        need(isinstance(node, str) and atom(node), "invalid Risp atom")


def version(doc):
    exact(doc, ("schema", "document", "revision", "next_hole", "forms"))
    need(doc["schema"] == SCHEMA, "unsupported schema")
    uid = doc["document"]
    need(isinstance(uid, str) and str(uuid.UUID(uid)) == uid, "invalid document UUID")
    need(natural(doc["revision"]) and natural(doc["next_hole"]), "invalid counter")
    need(isinstance(doc["forms"], list), "forms must be a list")
    ids = {}
    validate_tree(doc["forms"], ids)
    need(all(n < doc["next_hole"] for n in ids), "next_hole is below an active ID")
    return ids


# Equality constraints for expression and type holes in this finite type grammar.
@dataclass(frozen=True)
class Meta:
    hole: int


@dataclass(frozen=True)
class Shape:
    head: str
    args: tuple


def shape(head,*args):
    return Shape(head,tuple(args))


STRING_LIST = shape("List", "String")
HOST_PRIMITIVES = {
    "print": ("String", "Unit"), "eprint": ("String", "Unit"), "read-line": ("String",),
    "read-file": ("String", "String"), "write-file": ("String", "String", "Unit"),
    "signal-pending": ("Bool",), "next-line": (shape("Pair", "Bool", "String"),),
    "list-dir": ("String", STRING_LIST), "env-get": ("String", shape("Pair", "Bool", "String")),
    "run-process": ("String", STRING_LIST, shape("Pair", "U32", shape("Pair", "String", "String"))),
    "http-transport": (STRING_LIST, shape("Pair", "U32", shape("Pair", "String", "String"))),
    "sqlite-transport": (STRING_LIST, shape("Pair", "U32", shape("Pair", "String", "String"))),
    "copy-file": ("String", "String", "Unit"), "rename-path": ("String", "String", "Unit"),
    "remove-file": ("String", "Unit"), "make-dir": ("String", "Unit"), "remove-dir": ("String", "Unit"),
    "glob": ("String", "String", STRING_LIST),
    "read-file-bytes": ("String", "Bytes"), "write-file-bytes": ("String", "Bytes", "Unit"),
    "read-stdin-bytes": ("U32", "Bytes"), "write-stdout-bytes": ("Bytes", "Unit"),
    "write-stderr-bytes": ("Bytes", "Unit"),
    "run-pipeline": (shape("List", STRING_LIST), "String", "String", shape("List", "U32")),
    "pipeline-bytes": (shape("List", STRING_LIST), "Bytes", shape("Pair", shape("List", "U32"), "Bytes")),
    "file-info": ("String", shape("Pair", "String", shape("Pair", "I64", "I64"))),
    "path-within": ("String", "String", "Bool"),
    "replace-copy": ("String", "String", "Unit"),
    "unix-time": ("I64",), "sleep-ms": ("U32", "Unit"),
    "append-file": ("String", "String", "Unit"), "temp-file": ("String",),
    "run-process-with": ("String", STRING_LIST, "String", shape("Map", "String"), "U32",
                         shape("Pair", "U32", shape("Pair", "String", "String"))),
}
HOST_PRIMITIVES.update({
    "try-" + name: (*sig[:-1], shape("Pair", "Bool", shape("Pair", sig[-1], "String")))
    for name, sig in HOST_PRIMITIVES.items()
})
RESERVED.update(HOST_PRIMITIVES)

def checked_type(ty):
    return shape("Pair", "Bool", ty)


SCALAR_PRIMITIVES = {
    "parse-i64": ("String", checked_type("I64")), "format-i64": ("I64", "String"),
    "parse-f64": ("String", checked_type("F64")), "format-f64": ("F64", "String"),
    "f64-is-finite": ("F64", "Bool"), "f64-is-nan": ("F64", "Bool"),
    "i64-to-f64": ("I64", "F64"), "f64-to-i64": ("F64", checked_type("I64")),
    "i64-to-u32": ("I64", checked_type("U32")), "u32-to-i64": ("U32", "I64"),
    "date-parse": ("String", checked_type("Date")), "date-format": ("Date", "String"),
    "date-add-days": ("Date", "I64", checked_type("Date")),
    "date-days-between": ("Date", "Date", "I64"), "f64-div": ("F64", "F64", "F64"),
}
for t in SCRIPT_SCALARS:
    for name in ("equal", "lt", "le", "gt", "ge"):
        SCALAR_PRIMITIVES[f"{t.lower()}-{name}"] = (t, t, "Bool")
for t in ("I64", "F64"):
    SCALAR_PRIMITIVES[f"{t.lower()}-neg"] = (t, t)
    for name in ("add", "sub", "mul"):
        SCALAR_PRIMITIVES[f"{t.lower()}-{name}"] = (t, t, t)
for name in ("div", "rem", "checked-add", "checked-sub", "checked-mul"):
    SCALAR_PRIMITIVES[f"i64-{name}"] = ("I64", "I64", checked_type("I64"))
for name in ("year", "month", "day", "weekday"):
    SCALAR_PRIMITIVES[f"date-{name}"] = ("Date", "I64")
def byte_outcome(t):
    return shape("Pair", "Bool", shape("Pair", t, "String"))

SCALAR_PRIMITIVES.update({
    "http-status": (shape("Pair", "U32", shape("Pair", "Json", "String")), "U32"),
    "http-headers": (shape("Pair", "U32", shape("Pair", "Json", "String")), "Json"),
    "http-body": (shape("Pair", "U32", shape("Pair", "Json", "String")), "String"),
    "bytes-from-hex": ("String", byte_outcome("Bytes")), "bytes-to-hex": ("Bytes", "String"),
    "bytes-from-utf8": ("String", "Bytes"), "bytes-to-utf8": ("Bytes", byte_outcome("String")),
    "bytes-from-list": (shape("List", "U32"), byte_outcome("Bytes")),
    "bytes-to-list": ("Bytes", shape("List", "U32")), "bytes-concat": ("Bytes", "Bytes", "Bytes"),
    "bytes-len": ("Bytes", "I64"), "bytes-at": ("Bytes", "I64", byte_outcome("U32")),
    "bytes-slice": ("Bytes", "I64", "I64", byte_outcome("Bytes")),
})
RESERVED.update(SCALAR_PRIMITIVES)


def pretty(ty):
    if isinstance(ty, Meta):
        return {"unknown_at_hole": ty.hole}
    if isinstance(ty, Shape):
        a=[pretty(t) for t in ty.args]
        return [ty.head,a[:-1],a[-1]] if ty.head in ("Code","Fn") else [ty.head,*a]
    return ty


def string_literal(text):
    escapes = {'"': r'\"', '\\': r'\\', '\n': r'\n', '\r': r'\r', '\t': r'\t'}
    def escaped(c):
        if c in escapes:
            return escapes[c]
        if ord(c) < 32 or 127 <= ord(c) <= 159:
            return '\\u{' + format(ord(c), 'x') + '}'
        return c
    return '"' + ''.join(escaped(c) for c in text) + '"'


def source(forms):
    offsets = {}
    chunks = []
    size = 0
    def emit(s):
        nonlocal size
        chunks.append(s)
        size+=len(s.encode("utf-8"))
    def write(x,p):
        start=size
        if is_string(x):
            emit(string_literal(x["string"]))
        elif isinstance(x,str):
            emit(x)
        else:
            need(isinstance(x,list),"source contains an open hole")
            emit("(")
            for i,n in enumerate(x):
                if i:
                    emit(" ")
                write(n,p+(i,))
            emit(")")
        offsets[start,size]=p
    for i,x in enumerate(forms):
        write(x,(i,))
        emit("\n")
    return "".join(chunks),offsets


def kernel(command, text):
    """Send the expanded buffer to the same CMTT frontend as file-based commands."""
    root = Path(__file__).resolve().parents[1]
    risp = os.environ.get("RISP") or "target/debug/risp"
    try:
        process = subprocess.run([risp, "interpreter/cli.risp", command, "-"],
                                 cwd=root, input=text, encoding="utf-8", capture_output=True)
    except OSError as error:
        raise DraftError(f"cannot start Risp at {risp}: {error}") from error
    if process.returncode:
        message=process.stderr.strip() or "kernel command failed"
        kind={"FrontError":FrontError,"StaticError":StaticError}.get(message.split()[0],DraftError)
        raise kind(message)
    return process.stdout.strip()


class Inspection:
    def __init__(self,doc,expansions=None,_known=None):
        self.ids=version(doc)
        self.doc=doc
        self.expansion=Expansion(doc["forms"],expansions)
        self.forms=self.expansion.forms
        self.solutions, self.next_meta = _known if _known is not None else ({}, -1)
        self.goals={}
        self.occurrences={}
        self.types_in_scope={}
        self.proof_types={}
        self.type_modes={}
        self.sort_keys=[]
        self.capture_types=[]
        self.used_bindings=None
        self.flow=[]
        self.guards={}
        self.loans={}
        self.flow_goals={}
        self.moved=set()
        self.references={}
        self.global_sites={}
        self.generic_sites={}
        self.ownership={}
        self.handles={}
        self.mutable=set()
        self.signatures={}
        self.views={}
        self.gs={}
        self.last=0
        items=[((i,),x) for i,x in enumerate(self.forms)]
        blocks=[(p,x) for p,x in items if form(x,"lf")]
        execs=[(p,x) for p,x in items if not form(x,"lf")]
        def contains_string(x):
            return is_string(x) or isinstance(x, list) and any(map(contains_string, x))
        need(not any(contains_string(x) for _, x in blocks), "unexpected string literal in LF")
        self.exports=[]
        self.contextual=any(form(x,"contextual") for _,x in execs)
        self.analyzed=False
        if self.contextual or any(form(x,"staged") for _,x in execs):
            # A closed contextual or linked buffer has no goals to infer.
            # Let the Risp analyzer resolve aliases, contexts and named splices.
            linked=any(form(x,"import") for _,x in execs)
            if not self.ids and (self.contextual or linked):
                kernel("analyze", source(self.forms)[0])
                self.analyzed=True
                return
            need(not linked,"imported signatures require a closed draft",OutsideProfile)
            need(len(execs)==1,"staged envelope mixed with other executable items")
            p,st=execs[0]
            if self.contextual:
                need(len(st)>=2 and form(st[1],"phases",2),
                     "open contextual drafts require an explicit phase count",OutsideProfile)
            need(len(st)>=4 and form(st[2],"base"),"invalid staged envelope")
            depth=st[1][1] if self.contextual else st[1]
            need(numeral(depth) and int(depth)>0,"invalid staged envelope")
            self.last=int(depth)
            need(self.last<=128,"Limit(build): phase nesting")
            execs=[(p+(2,i),d) for i,d in enumerate(st[2][1:],1)]
            self.exports=[(p+(i,),e) for i,e in enumerate(st[3:],3)]
        checked=[]
        for p,f in execs:
            need(form(f,"def",6) or form(f,"view",6),"invalid ordinary definition")
            n=f[1]
            self.global_name(n)
            self.global_sites[n]=p+(1,)
            self.gs={}
            if f[0]=="view":
                self.view(f,p)
                continue
            gs=self.generics(f[2])
            self.gs=gs
            self.generic_sites={g[0]:p+(2,i,0) for i,g in enumerate(f[2])}
            env,ps=self.params(f[3],p+(3,),self.last,(),True)
            k=self.ty(f[4],p+(4,),self.last,{},())
            self.signatures[n]=(gs,ps,k)
            checked.append((f,p,env,k,gs))
        self.gs={}
        for p,e in self.exports:
            need(form(e,"emit",5) and isinstance(e[2],list),"invalid export")
            self.global_name(e[1])
            self.global_sites[e[1]]=p+(1,)
            ps=[("own",self.ty(t,p+(2,i),self.last,{},())) for i,t in enumerate(e[2])]
            k=self.ty(e[3],p+(3,),self.last,{},())
            self.signatures[e[1]]=({},ps,k)
        for f,p,env,k,gs in checked:
            self.gs=gs
            self.generic_sites={g[0]:p+(2,i,0) for i,g in enumerate(f[2])}
            self.moved=set()
            self.equal(k,self.expr(f[5],p+(5,),self.last,{self.last:env},()))
            self.check_flow()
        self.gs={}
        for p,e in self.exports:
            _,params,k=self.signatures[e[1]]
            out=shape("Code",*(k for _,k in params),k)
            for _ in range(self.last-1):
                out=shape("Code",out)
            self.equal(out,self.expr(e[4],p+(4,),0,{0:{}},()))
            self.check_flow()
        try:
            ProofInspector(self,blocks)
        except lf.StaticError as error:
            raise StaticError(str(error)) from error
        except (lf.TrialError,KeyError,TypeError,IndexError) as error:
            raise FrontError(str(error)) from error
        need(set(self.goals)==set(self.ids),"hole in a position without a type or expression production")
        for key in self.sort_keys:
            key = self.resolved(key)
            need(isinstance(key, Meta) or key in SORT_KEYS, f"unsupported list sort key {pretty(key)}", StaticError)
        for captured in self.capture_types:
            need(self.ground(captured), "closures require ground capture types")
        for n,(q,scalar) in self.type_modes.items():
            k=self.resolved(Meta(n))
            if not isinstance(k,Meta):
                need((not scalar or k in SCALARS) and (q==self.last or k in SCALARS or isinstance(k,Shape) and k.head=="Code"),"type outside slot domain",StaticError)

        # Even a partially inferred List is affine. Carry its unresolved element
        # variables across the second pass, allocating fresh IDs below the first pass.
        if self.ids and _known is None:
            known={n:self.resolved(Meta(n)) for n in self.ids}
            known={n:t for n,t in known.items() if not isinstance(t,Meta)}
            if known:
                self.__init__(doc,expansions,(known,self.next_meta))

    def check_flow(self):
        def failure(at):
            raise StaticError(f"loan conflict at {location(at)}")
        check_loans(self.flow,self.loans,self.flow_goals,failure)
        self.flow=[]

    @contextmanager
    def function_body(self):
        # Constructing code or a lambda does not execute its body in this frame.
        outer_flow,outer_moved=self.flow,self.moved
        self.flow,self.moved=[],set()
        try:
            yield
            self.check_flow()
        finally:
            self.flow,self.moved=outer_flow,outer_moved

    def unknown(self):
        x=Meta(self.next_meta)
        self.next_meta-=1
        return x

    def resolved(self,t):
        if isinstance(t,Meta) and t.hole in self.solutions:
            return self.resolved(self.solutions[t.hole])
        if isinstance(t,Shape):
            return Shape(t.head,tuple(self.resolved(x) for x in t.args))
        return t

    def equal(self,a,b):
        a,b=self.resolved(a),self.resolved(b)
        if a==b:
            return
        if isinstance(a,Meta) or isinstance(b,Meta):
            v,t=(a,b) if isinstance(a,Meta) else (b,a)
            def contains(t):
                return t==v or isinstance(t,Shape) and any(contains(x) for x in t.args)
            need(not contains(t),"cyclic type constraint",StaticError)
            self.solutions[v.hole]=t
        elif isinstance(a,Shape) and isinstance(b,Shape) and a.head==b.head and len(a.args)==len(b.args):
            for x,y in zip(a.args,b.args):
                self.equal(x,y)
        else:
            raise StaticError(f"type mismatch: {pretty(a)} and {pretty(b)}")

    def hole(self,x,sort,p,phase,scope,via):
        need(x["hole"]==sort,f"expected {sort} hole at {location(p)}")
        n=x["id"]
        self.goals[n]=(sort,self.expansion.origin[p],phase,dict(scope),via)
        self.types_in_scope[n]=dict(self.gs)
        self.occurrences.setdefault(n,[]).append((p,phase,dict(scope),via))
        self.flow.append(("hole",p,None))
        visible={site for _,site in scope.values()}
        self.ownership[p]=sorted(place for place in self.moved if place[0] in visible)
        return Meta(n)

    def binder(self,n):
        need(identifier(n) and n not in RESERVED and not (self.last and n in STAGED),"invalid or reserved binder")

    def global_name(self,n):
        self.binder(n)
        need(n not in self.views and n not in self.signatures,"duplicate global")

    def generics(self,gs):
        need(isinstance(gs,list),"expected type parameter list")
        bound={}
        for g in gs:
            need(isinstance(g,list) and (len(g)==1 or len(g)==2 and g[1]=="Copy"),"malformed type parameter")
            self.binder(g[0])
            need(g[0] not in bound,"duplicate type parameter")
            bound[g[0]]=len(g)==2
        return bound

    def ty(self,x,p,phase,scope,via,scalar=False):
        need(not is_string(x), "expected type")
        if isinstance(x,dict):
            self.type_modes[x["id"]]=(phase,scalar)
            return self.hole(x,"type",p,phase,scope,via)
        if isinstance(x,str):
            allowed=SCALARS if scalar or phase<self.last else TYPES | self.gs.keys()
            need(x in allowed,f"invalid type {x} at phase {phase}")
            if x in self.gs:
                self.references[p]=self.generic_sites[x]
            return x
        need(not scalar,"lift expects a scalar type")
        if phase==self.last and (form(x,"List",2) or form(x,"Map",2) or form(x,"Result",2)):
            return shape(x[0],self.ty(x[1],p+(1,),phase,scope,via))
        if phase==self.last and form(x,"Pair",3):
            return shape("Pair",*(self.ty(x[i],p+(i,),phase,scope,via) for i in (1,2)))
        if ((phase==self.last and form(x,"Fn",3)) or (phase<self.last and form(x,"Code",3))) and isinstance(x[1],list):
            q=phase+int(x[0]=="Code")
            return shape(x[0],*(self.ty(k,p+(1,i),q,scope,via) for i,k in enumerate(x[1])),
                         self.ty(x[2],p+(2,),q,scope,via))
        raise FrontError(f"malformed type at {location(p)}")

    def params(self,params,p,phase,via,allow_shared=False):
        need(isinstance(params,list),"malformed parameter list")
        env={}
        ps=[]
        for i,pa in enumerate(params):
            need(isinstance(pa,list) and (len(pa)==2 or len(pa)==3 and phase==self.last and
                 (pa[0]=="mut" or pa[0]=="shared" and allow_shared)),"invalid parameter")
            mode=pa[0] if len(pa)==3 else "own"
            n=pa[-2]
            self.binder(n)
            need(n not in env,"duplicate parameter")
            path=p+(i,len(pa)-2)
            k=self.ty(pa[-1],p+(i,len(pa)-1),phase,{},via)
            if mode=="mut":
                self.mutable.add(path)
            env[n]=(shape("shared",k) if mode=="shared" else k,path)
            ps.append((mode,k))
        return env,ps

    def view(self,f,p):
        need(isinstance(f[2],list) and len(f[2])==1 and isinstance(f[3],list) and len(f[3])==1,"malformed view")
        self.binder(f[2][0])
        param=f[3][0]
        need(isinstance(param,list) and len(param)==2,"malformed view formal")
        self.binder(param[0])
        def ref(x,pp):
            need(isinstance(x,list) and len(x)==3 and x[0] in ("ref","ref-mut") and x[1]==f[2][0],"invalid view reference")
            self.references[pp+(1,)]=p+(2,0)
            return x[0],self.ty(x[2],pp+(2,),self.last,{},())
        mode,inp=ref(param[1],p+(3,0,1))
        out,ret=ref(f[4],p+(4,))
        need(out==mode,"view changes mode")
        self.views[f[1]]=("shared" if mode=="ref" else "unique",inp,ret)
        env={param[0]:(inp,p+(3,0,0))}
        b=f[5];q=p+(5,)
        while form(b,"let",5) or form(b,"let-mut",5):
            n=b[1]
            self.binder(n)
            k=self.ty(b[2],q+(2,),self.last,{},())
            def constant(x,pp):
                if is_string(x):
                    return "String"
                if isinstance(x,dict):
                    return self.hole(x,"expr",pp,self.last,{},(("view-constant",pp),))
                if form(x,"pair",3):
                    return shape("Pair",constant(x[1],pp+(1,)),constant(x[2],pp+(2,)))
                need(numeral(x) or numeric_type(x) or x in ("#f","#t") or form(x,"unit",1) or form(x,"symbol",2) or form(x,"quote",2),"expected constant expression")
                return self.expr(x,pp,self.last,{self.last:{}},())
            self.equal(k,constant(b[3],q+(3,)))
            env[n]=(k,q+(1,));q=q+(4,);b=b[4]
        need(form(b,"project") and len(b)>=2 and isinstance(b[1],str) and b[1] in env,"invalid view projection")
        k,at=env[b[1]]
        self.references[q+(1,)]=at
        need(at==p+(3,0,0),"view returns local address",StaticError)
        for i in b[2:]:
            k=self.field(k,i)
        self.equal(k,ret)

    def field(self,k,i):
        need(i in ("0","1"),"invalid field index")
        l,r=self.unknown(),self.unknown()
        self.equal(k,shape("Pair",l,r))
        return self.resolved((l,r)[int(i)])

    def place(self,q,env):
        if isinstance(q,str):
            need(q in env,f"unknown owner {q!r}")
            k,p=env[q]
            need(not isinstance(k,Shape) or k.head not in ("shared","unique"),"handle used as owner")
            if self.used_bindings is not None:
                self.used_bindings.add(p)
            return k,(p,())
        need(form(q,"field",3),"malformed place")
        k,(p,fs)=self.place(q[1],env)
        return self.field(k,q[2]),(p,fs+(q[2],))

    def handle(self,r,env):
        need(isinstance(r,str) and r in env,"unresolved reference")
        k,p=env[r]
        need(isinstance(k,Shape) and k.head in ("shared","unique"),"expected reference binding")
        return k,p

    def copyable(self,k):
        k=self.resolved(k)
        if isinstance(k,Meta):
            return None
        if isinstance(k,Shape):
            if k.head in ("List", "Map", "Result"):
                return False
            if k.head=="Pair":
                xs=[self.copyable(i) for i in k.args]
                return False if False in xs else None if None in xs else True
            return True
        return k in SCALARS or k in SCRIPT_SCALARS or self.gs.get(k,False)

    def ground(self, k):
        k = self.resolved(k)
        if isinstance(k, Shape):
            return k.head not in ("shared", "unique") and all(self.ground(t) for t in k.args)
        return isinstance(k, Meta) or k in TYPES

    def result_item(self, k):
        item = self.unknown()
        value = self.resolved(k)
        if isinstance(value, Shape) and value.head == "Pair":
            self.equal(k, shape("Pair", "Bool", shape("Pair", item, "String")))
        else:
            self.equal(k, shape("Result", item))
        return item

    def access(self,path,at,move=False):
        root,fs=path
        need(not any(r==root and (f[:len(fs)]==fs or fs[:len(f)]==f) for r,f in self.moved),
             f"use after move at {location(at)}",StaticError)
        self.flow.append(("move" if move else "read",at,path))
        if move:
            self.moved.add(path)

    def expr(self,e,p,phase,frames,via):
        env=frames[phase]
        def sub(i):
            return self.expr(e[i],p+(i,),phase,frames,via)
        def at(i,scope):
            return self.expr(e[i],p+(i,),phase,{**frames,phase:scope},via)
        def annotation(i):
            return self.ty(e[i],p+(i,),phase,env,via)
        def operand(i, inspect_place):
            arg = e[i]
            if inspect_place and ((isinstance(arg,str) and arg in env) or form(arg,"field")):
                ty, path = self.place(arg,env)
                self.references[p+(i,)]=path[0]
                self.access(path,p+(i,))
                return ty
            return sub(i)
        if is_string(e):
            need(phase == self.last, "string literal outside executable phase")
            return "String"
        if isinstance(e,dict):
            k=self.hole(e,"expr",p,phase,env,via)
            # A completion can reinitialize any visible mutable owner.
            visible={site for _,site in env.values()}
            self.moved={m for m in self.moved if m[0] not in visible & self.mutable}
            return k
        if numeral(e):
            return "U32"
        literal_type = numeric_type(e)
        if literal_type:
            need(phase == self.last, "numeric literal outside executable phase")
            return literal_type
        if e in ("#t","#f"):
            return "Bool"
        if isinstance(e,str) or form(e,"field"):
            need(isinstance(e,str) or phase==self.last,"field at build phase")
            k,q=self.place(e,env)
            self.references[p]=q[0]
            self.access(q,p,phase==self.last and self.copyable(k) is False)
            return k
        need(isinstance(e,list) and e,"empty expression")
        if form(e,"unit",1):
            return "Unit"
        if form(e,"symbol",2):
            need(identifier(e[1]),"expected symbol spelling")
            return "Symbol"
        if form(e,"quote",2) and phase==self.last:
            def datum(x):
                return isinstance(x,str) and numeric_type(x) is None or isinstance(x,list) and all(map(datum,x))
            need(datum(e[1]),"hole inside quotation")
            return "Datum"
        prim={"add":("U32","U32","U32"),"is-zero":("U32","Bool"),"symbol-equal":("Symbol","Symbol","Bool")}
        if phase==self.last:
            prim.update(HOST_PRIMITIVES)
            prim.update(SCALAR_PRIMITIVES)
            prim.update({"cons":("Datum","Datum","Datum"),"u32->datum":("U32","Datum"),"bool->datum":("Bool","Datum"),"symbol->datum":("Symbol","Datum")})
        if isinstance(e[0],str) and e[0] in prim:
            ks=prim[e[0]]
            need(len(e)==len(ks),"wrong primitive arity")
            for i,k in enumerate(ks[:-1],1):
                inspect_place = e[0] in SCALAR_PRIMITIVES and (e[0] != "bytes-concat" or i != 1)
                self.equal(operand(i, inspect_place), k)
            return ks[-1]
        if form(e,"if",4):
            self.equal(sub(1),"Bool")
            start=self.moved.copy()
            fork=len(self.flow)
            a=sub(2);left=self.moved
            branch=self.flow[fork:];del self.flow[fork:]
            self.moved=start
            self.equal(a,sub(3));self.moved.update(left)
            self.flow[fork:]=[("fork",p,[branch,self.flow[fork:]])]
            return a
        if form(e,"splice") and phase>0 and phase-1 in frames and len(e)>=4:
            need(isinstance(e[1],list),"expected splice type list")
            need(len(e[1])+4==len(e),"splice arity",StaticError)
            ins=[self.ty(t,p+(1,j),phase,env,via) for j,t in enumerate(e[1])]
            ret=annotation(2)
            early={q:v for q,v in frames.items() if q<phase}
            prod=self.expr(e[3],p+(3,),phase-1,early,(*via,("splice-producer",p)))
            self.equal(prod,shape("Code",*ins,ret))
            for j,k in enumerate(ins,4):
                self.equal(k,self.expr(e[j],p+(j,),phase,frames,(*via,("splice-actual",p))))
            return ret
        if phase<self.last:
            if form(e,"glet",5):
                self.binder(e[1])
                k=annotation(2)
                self.equal(k,sub(3))
                return at(4,{**env,e[1]:(k,p+(1,))})
            if form(e,"fold-u32",4):
                self.equal(sub(1),"U32")
                acc=e[2]
                need(isinstance(acc,list) and len(acc)==3,"expected fold accumulator")
                self.binder(acc[0])
                k=self.ty(acc[1],p+(2,1),phase,env,via)
                self.equal(k,self.expr(acc[2],p+(2,2),phase,frames,via))
                self.equal(k,at(3,{**env,acc[0]:(k,p+(2,0))}))
                return k
            if form(e,"lift",3):
                k=self.ty(e[1],p+(1,),phase,env,via,scalar=True)
                self.equal(k,self.expr(e[2],p+(2,),phase,frames,(*via,("lift",p))))
                return shape("Code",k)
            if form(e,"code",4) or (self.contextual and form(e,"box",4)):
                v=(*via,(e[0],p))
                with self.function_body():
                    local,params=self.params(e[1],p+(1,),phase+1,v)
                    k=self.ty(e[2],p+(2,),phase+1,{},v)
                    self.equal(k,self.expr(e[3],p+(3,),phase+1,{**frames,phase+1:local},v))
                return shape("Code",*(t for _,t in params),k)
            raise FrontError("invalid build expression")
        if form(e, "list"):
            need(len(e) >= 2, "list requires an element type")
            item = annotation(1)
            for i in range(2, len(e)):
                self.equal(item, sub(i))
            return shape("List", item)
        if isinstance(e[0], str) and e[0] in LIST_HELPERS:
            op = e[0]
            need(len(e) == LIST_HELPERS[op] + 1, f"wrong arity for {op}")
            item = self.unknown()
            items = shape("List", item)
            self.equal(operand(1, True), items)
            if op == "list-sort":
                self.sort_keys.append(item)
                return items
            if op == "list-fold":
                acc = sub(2)
                self.equal(operand(3, True), shape("Fn", acc, item, acc))
                return acc
            out = "Bool" if op == "list-filter" else self.unknown()
            self.equal(operand(2, True), shape("Fn", item, out))
            if op == "list-sort-by":
                self.sort_keys.append(out)
            return shape("List", out) if op == "list-map" else items
        if form(e,"result-ok",2) or (form(e,"ok",2) and "ok" not in self.signatures):
            return shape("Result", sub(1))
        if form(e,"result-err",3) or (form(e,"err",3) and "err" not in self.signatures):
            k = annotation(1)
            self.equal(sub(2), "String")
            return shape("Result", k)
        if form(e, "from-checked", 3) or form(e, "from-tagged", 2):
            item = self.unknown()
            payload = item if len(e) == 3 else shape("Pair", item, "String")
            self.equal(sub(1), shape("Pair", "Bool", payload))
            if len(e) == 3:
                self.equal(sub(2), "String")
            return shape("Result", item)
        if form(e, "match-result", 4):
            item = self.result_item(sub(1))
            ret = self.unknown()
            start = self.moved.copy()
            ends, branches, fork = set(), [], len(self.flow)
            for i, tag, k in [(2, "ok", item), (3, "err", "String")]:
                arm = e[i]
                need(form(arm, tag, 3), f"expected ({tag} name expression)")
                self.binder(arm[1])
                scope = {**env, arm[1]: (k, p+(i,1))}
                self.moved = start.copy()
                body = self.expr(arm[2], p+(i,2), phase, {**frames,phase:scope}, via)
                self.equal(ret, body)
                ends.update(self.moved)
                branches.append(self.flow[fork:])
                del self.flow[fork:]
            self.flow.append(("fork", p, branches))
            self.moved = ends
            return ret
        if form(e,"pair",3):
            return shape("Pair",sub(1),sub(2))
        if form(e,"begin") and len(e)>=2:
            scope=env.copy()
            exits, segments = set(), []
            for i,s in enumerate(e[1:-1],1):
                self.stmt(s,p+(i,),phase,{**frames,phase:scope},via)
                if form(s,"let-ok",3):
                    exits.update(self.moved)
                    segments.append(len(self.flow))
            result = at(len(e)-1,scope)
            if segments:
                self.equal(result, shape("Result", self.unknown()))
                self.moved.update(exits)
                bounds = [*segments, len(self.flow)]
                suffixes = [self.flow[a:b] for a,b in zip(bounds,bounds[1:])]
                self.flow[segments[0]:] = [("checked", p, suffixes)]
            return result
        if form(e,"load",2):
            h,site=self.handle(e[1],env)
            self.references[p+(1,)]=site
            self.flow.append(("use",p,self.guards.get(site,site)))
            need(self.copyable(h.args[0]) is not False,"load requires Copy",StaticError)
            return h.args[0]
        if form(e,"lambda",4):
            # Resolve uses against the visible immutable owners, including uses
            # by nested lambdas. Only actual captures access the enclosing frame.
            candidates = {n:(k,site) for n,(k,site) in env.items()
                          if site not in self.mutable and self.ground(k)}
            outer_moves = self.moved
            outer_uses = self.used_bindings
            self.used_bindings = set()
            gs=self.gs;self.gs={}
            with self.function_body():
                local,params=self.params(e[1],p+(1,),phase,via)
                k=self.ty(e[2],p+(2,),phase,{},via)
                visible = {n:b for n,b in candidates.items() if n not in local}
                sites = {site for _,site in visible.values()}
                self.moved.update(place for place in outer_moves if place[0] in sites)
                self.equal(k,at(3,{**visible, **local}))
            self.gs=gs
            captured = self.used_bindings & sites
            self.used_bindings = outer_uses
            if outer_uses is not None:
                outer_uses.update(captured)
            for ty,site in visible.values():
                if site in captured:
                    self.capture_types.append(ty)
                    self.access((site, ()), p, self.copyable(ty) is False)
            return shape("Fn",*(k for _,k in params),k)
        if form(e,"invoke") and len(e)>=2:
            fn=sub(1)
            ts=[sub(i) for i in range(2,len(e))]
            k=self.unknown()
            self.equal(fn,shape("Fn",*ts,k))
            return k
        if (form(e,"match-ref",7) or form(e,"match-datum",7)):
            borrowed=e[0]=="match-ref"
            if borrowed:
                h,site=self.handle(e[1],env)
                self.references[p+(1,)]=site
                self.equal(h,shape("shared","Datum"))
                self.flow.append(("use",p,self.guards.get(site,site)))
            else:
                self.equal(sub(1),"Datum")
            ret=self.unknown();start=self.moved.copy();ends=set();fork=len(self.flow);branches=[]
            for i,(tag,ks) in enumerate([("nil",()),("bool",("Bool",)),("num",("U32",)),("sym",("Symbol",)),("cons",("Datum","Datum"))],2):
                arm=e[i]
                need(form(arm,tag,3 if ks else 2),"malformed match arms")
                scope=env.copy()
                if ks:
                    need(isinstance(arm[1],list) and len(arm[1])==len(ks),"wrong pattern binder count")
                    seen=set()
                    for j,(n,k) in enumerate(zip(arm[1],ks)):
                        self.binder(n)
                        need(n not in seen,"duplicate pattern binder");seen.add(n)
                        sitepath=p+(i,1,j)
                        if borrowed and tag=="cons":
                            k=shape("shared",k)
                            self.handles[sitepath]=self.handles.get(site)
                            self.guards[sitepath]=self.guards.get(site,site)
                        scope[n]=(k,sitepath)
                self.moved=start.copy()
                self.equal(ret,self.expr(arm[-1],p+(i,len(arm)-1),phase,{**frames,phase:scope},via))
                ends.update(self.moved)
                branches.append(self.flow[fork:]);del self.flow[fork:]
            self.flow.append(("fork",p,branches))
            self.moved=ends
            return ret
        is_value=form(e,"fn-val") and len(e)>=2
        if is_value:
            n=e[1];types=[self.ty(t,p+(i,),phase,env,via) for i,t in enumerate(e[2:],2)]
        elif isinstance(e[0],list) and form(e[0],"inst") and len(e[0])>=3:
            n=e[0][1];types=[self.ty(t,p+(0,i),phase,env,via) for i,t in enumerate(e[0][2:],2)]
        else:
            n=e[0];types=[]
        need(isinstance(n,str) and n in self.signatures,f"unresolved function {n!r}")
        callsite=p+((1,) if is_value else (0,1) if isinstance(e[0],list) else (0,))
        self.references[callsite]=self.global_sites[n]
        gs,ps,k=self.signatures[n]
        need(len(gs)==len(types),"wrong type argument count")
        subs=dict(zip(gs,types))
        def inst(t):
            if isinstance(t,Shape):
                return Shape(t.head,tuple(inst(a) for a in t.args))
            return subs.get(t,t)
        for n,t in subs.items():
            need(not gs[n] or self.copyable(t) is not False,"missing Copy bound",StaticError)
        if is_value:
            need(all(m!="shared" for m,_ in ps),"shared function cannot be a function pointer",StaticError)
            return shape("Fn",*(inst(t) for _,t in ps),inst(k))
        need(len(e)-1==len(ps),"wrong call arity",StaticError)
        pins=[]
        for i,(mode,t) in enumerate(ps,1):
            actual=e[i]
            if form(actual,"share",2):
                a,path=self.place(actual[1],env)
                need(mode=="shared","argument passing mode mismatch",StaticError)
                self.references[p+(i,1)]=path[0]
                self.access(path,p+(i,))
                guard=p+(i,)
                self.loans[guard]=(path,False)
                self.flow.append(("issue",guard,guard));pins.append(guard)
            elif form(actual,"reborrow",2):
                h,site=self.handle(actual[1],env)
                need(mode=="shared","argument passing mode mismatch",StaticError)
                self.references[p+(i,1)]=site
                guard=self.guards.get(site,site)
                self.flow.append(("use",p+(i,),guard));pins.append(guard)
                need(h.head=="shared","reborrow requires shared handle",StaticError)
                a=h.args[0]
            else:
                a=sub(i)
                need(mode!="shared","argument passing mode mismatch",StaticError)
            self.equal(a,inst(t))
        self.flow.append(("pins",p,pins))
        return inst(k)

    def stmt(self,s,p,phase,frames,via):
        env=frames[phase]
        def expr(i):
            return self.expr(s[i],p+(i,),phase,frames,via)
        if form(s,"let",4) or form(s,"let-mut",4) or form(s,"let",3) or form(s,"let-mut",3) or form(s,"let-ok",3):
            self.binder(s[1])
            if len(s) == 4:
                k=self.ty(s[2],p+(2,),phase,env,via)
                self.equal(expr(3),k)
            else:
                k=expr(2)
                if s[0] == "let-ok":
                    k=self.result_item(k)
            env[s[1]]=(k,p+(1,))
            if s[0]=="let-mut":
                self.mutable.add(p+(1,))
        elif isinstance(s, list) and s and isinstance(s[0], str) and HOST_PRIMITIVES.get(s[0], (None,))[-1] == "Unit":
            self.equal(self.expr(s,p,phase,frames,via),"Unit")
        elif form(s,"drop",2):
            expr(1)
        elif form(s,"borrow",4):
            self.binder(s[1])
            k,q=self.place(s[3],env)
            self.references[p+(3,)]=q[0]
            self.access(q,p)
            mode=s[2]
            if form(mode,"via",2):
                need(mode[1] in self.views,"unknown view")
                self.references[p+(2,1)]=self.global_sites[mode[1]]
                mode,inp,out=self.views[mode[1]]
                self.equal(k,inp);k=out
            need(mode in ("shared","unique"),"invalid borrow mode")
            need(mode=="shared" or q[0] in self.mutable,"unique borrow requires mutable owner",StaticError)
            env[s[1]]=(shape(mode,k),p+(1,))
            self.handles[p+(1,)]=q
            self.loans[p+(1,)]=(q,mode=="unique")
            self.flow.append(("issue",p,p+(1,)))
        elif form(s,"assign-root",3) or form(s,"replace-place",3):
            k,q=self.place(s[1],env)
            self.references[p+(1,)]=q[0]
            self.equal(expr(2),k)
            need(q[0] in self.mutable,"immutable assignment",StaticError)
            self.flow.append(("write",p,q))
            if s[0]=="assign-root":
                need(isinstance(s[1],str),"assign-root needs owner root")
                self.moved={m for m in self.moved if m[0]!=q[0]}
            else:
                self.access(q,p)
        elif form(s,"write-ref",3):
            h,site=self.handle(s[1],env)
            self.references[p+(1,)]=site
            self.equal(h,shape("unique",expr(2)))
            self.flow.append(("write-ref",p,self.guards.get(site,site)))
        elif form(s,"touch",2):
            _,site=self.handle(s[1],env)
            self.references[p+(1,)]=site
            self.flow.append(("use",p,self.guards.get(site,site)))
        else:
            raise FrontError("malformed statement")

    def report(self):
        goals=[]
        for n,(sort,p,phase,scope,via) in sorted(self.goals.items(),key=lambda kv:kv[1][1]):
            def local(scope):
                return {name:{"type":pretty(self.resolved(t)), "binder":location(self.expansion.origin.get(site,site))}
                        for name,(t,site) in scope.items()}
            def occurrence(item):
                pp,ph,sc,via=item
                live,uses=self.flow_goals.get(pp,(set(),[]))
                sites={site for _,site in sc.values()}
                return {"expanded":location(pp),"phase":ph,"locals":local(sc),
                        "rules":list(self.expansion.rules[pp]),
                        "moved_roots":[location(root) for root,fields in self.ownership[pp] if not fields],
                        "moved_places":[{"root":location(root),"fields":list(fields)}
                                        for root,fields in self.ownership[pp]],
                        "live_loans":[{"guard":location(g),"root":location(self.loans[g][0][0]),"fields":list(self.loans[g][0][1]),
                                       "mode":"unique" if self.loans[g][1] else "shared"} for g in sorted(live) if g in self.loans],
                        "continuation":[{"binder":location(q[0]),"fields":list(q[1]),"access":kind,
                                         "occurrence":location(at)} for q,at,kind in uses if q[0] in sites]}
            g={"id":n,"sort":sort,"phase":phase,"origin":location(p),"via":[[r,location(q)] for r,q in via],
               "locals":local(scope),"type_parameters":self.types_in_scope[n],"type_constraint":self.proof_types.get(n,pretty(self.resolved(Meta(n)))),
               "occurrences":[occurrence(row) for row in self.occurrences[n]]}
            if n in self.type_modes:
                q,scalar=self.type_modes[n]
                atoms=SCALARS if scalar or q<self.last else TYPES|self.types_in_scope[n].keys()
                k=self.resolved(Meta(n))
                if isinstance(k, Meta) and any(self.resolved(key) == k for key in self.sort_keys):
                    atoms = atoms & SORT_KEYS
                g["admissible_type_atoms"]=sorted(atoms)
                if not isinstance(k,Meta):
                    need((not scalar or k in SCALARS) and (q==self.last or k in SCALARS or isinstance(k,Shape) and k.head=="Code"),"type outside slot domain",StaticError)
            if phase=="LF":
                g["pending"]=["dependent constraints and replay against the prepared module"]
            elif sort=="expr":
                g["pending"]=["effects of open expressions on initialization and loan liveness"]
            goals.append(g)
        return {"revision":self.doc["revision"],"digest":digest(self.doc),"status":"Incomplete" if goals else "NeedsKernelPreparation","goals":goals}

def edit(parent, forms, expansions=None):
    old = version(parent)
    Inspection(parent,expansions)
    new = {}
    validate_tree(forms,new)
    if shutil.which("lake"):
        request = {key: parent[key] for key in ("forms", "revision", "next_hole")}
        request["replacement"] = forms
        return check_edited({**parent, **verified_editor(request, "revise")}, expansions)
    for n, sort in new.items():
        need(n >= parent["next_hole"] or old.get(n) == sort, "retired ID or changed hole sort")
    doc = {**parent, "revision":parent["revision"]+1,
           "next_hole":max([parent["next_hole"], *(i+1 for i in new)]), "forms":copy.deepcopy(forms)}
    return check_edited(doc, expansions)


def check_edited(doc, expansions):
    inspection = Inspection(doc, expansions)
    if not inspection.goals and not inspection.analyzed:
        kernel("analyze", source(inspection.forms)[0])
    return doc


def verified_editor(payload, *args):
    process = subprocess.run(
        ["lake", "-q", "exe", "editorEdit", *args], cwd=Path(__file__).resolve().parents[1],
        input=json.dumps(payload), text=True, capture_output=True,
    )
    if process.returncode:
        raise DraftError(process.stderr.strip() or "verified editor command failed")
    return json.loads(process.stdout)


def replaced(doc, n, fragment, open_children, expansions=None):
    check = Inspection(doc,expansions)
    need(n in check.goals, "unknown hole")
    nested = {}
    validate_tree(fragment, nested)
    if open_children:
        need(nested and all(i>=doc["next_hole"] for i in nested), "a refinement requires fresh child holes")
    else:
        need(not nested, "a fill must be hole-free")
    if shutil.which("lake"):
        request = {key: doc[key] for key in ("forms", "revision", "next_hole")}
        request.update(operation="refine" if open_children else "give",
                       id=n, sort=check.ids[n], fragment=fragment)
        return check_edited({**doc, **verified_editor(request)}, expansions)
    # The standalone Python distribution also supports installations without Lake.
    forms = copy.deepcopy(doc["forms"])
    path = check.goals[n][1]
    target = forms
    for i in path[:-1]:
        target = target[i]
    target[path[-1]] = copy.deepcopy(fragment)
    return edit(doc, forms,expansions)


def give(doc,n,fragment,expansions=None):
    need(natural(n),"invalid hole id")
    return replaced(doc,n,fragment,False,expansions)


def refine(doc,n,fragment,expansions=None):
    need(natural(n),"invalid hole id")
    return replaced(doc,n,fragment,True,expansions)


def inspect(doc,expansions=None):
    return Inspection(doc,expansions).report()


def expand(doc,expansions=None):
    analysis=Inspection(doc,expansions)
    tree=analysis.expansion
    def step(src,dst,rule):
        before=doc["forms"]
        for i in src:
            before=before[i]
        if rule=="repeat-pair":
            after=["pair",before[1],before[1]]
        else:
            after=["splice",[],before[1],["lift",before[1],before[2]]]
        return {"source":location(src),"expanded":location(dst),"rule":rule,
                "before":before,"one_step":after}
    return {"revision":doc["revision"],"digest":digest(doc),"forms":tree.forms,
            "steps":[step(src,dst,rule) for src,dst,rule in tree.steps],
            "origins":[{"source":location(src),"expanded":location(dst),"rules":list(tree.rules[dst])}
                       for dst,src in sorted(tree.origin.items())],
            "references":[{"expanded":location(site),"source":location(tree.origin[site]),
                           "binder":location(tree.origin[decl])} for site,decl in sorted(analysis.references.items())]}



def prepareDraft(doc,expansions=None):
    if version(doc):
        return inspect(doc,expansions)
    expansion=Expansion(doc["forms"],expansions)
    report={"revision":doc["revision"],"digest":digest(doc),"goals":[]}
    text,spans=source(expansion.forms)
    if shutil.which("lake"):
        checked_text = verified_editor(expansion.forms, "source")
        need(checked_text == text, "source-map offsets disagree with verified source text", DraftError)
        text = checked_text
    ready = json.loads(kernel("describe", text))
    need(ready["status"] == "Ready", "unexpected kernel response")
    origins = ready["origins"]
    def add_path(record):
        p=spans.get((record["start"],record["end"]))
        if p is not None:
            record["expanded"]=location(p)
            record["source"]=location(expansion.origin[p])
    for record in origins:
        add_path(record)
        for call in record["calls"]:
            add_path(call)
    return {**report, **ready}


def classify(doc,selected,domains,budget,expansions=None):
    """Decide a finite joint domain up to exact JSON-tree equality."""
    goals=Inspection(doc,expansions).goals
    need(set(domains)==set(goals) and selected in goals,"supply a finite domain for every goal")
    need(natural(budget),"invalid search budget")
    keys=list(domains)
    for choices in domains.values():
        need(isinstance(choices,list),"expected candidate array")
        for candidate in choices:
            nested={}
            validate_tree(candidate,nested)
            need(not nested,"candidates must be closed fragments")
    witnesses=[]
    probes=[]
    unresolved=False
    checked=0
    for values in itertools.product(*(domains[k] for k in keys)):
        if checked>=budget:
            unresolved=True
            break
        checked+=1
        forms=copy.deepcopy(doc["forms"])
        picks=dict(zip(keys,values))
        for n,answer in picks.items():
            path=goals[n][1]
            parent=forms
            for i in path[:-1]:
                parent=parent[i]
            parent[path[-1]]=answer
        try:
            prepared=Expansion(forms,expansions)
            kernel("check",source(prepared.forms)[0])
        except DraftError as ex:
            if str(ex).startswith(("ReadError ","FrontError ","StaticError ")):
                probes.append(False)
                continue
            probes.append(None)
            unresolved=True
            continue
        probes.append(True)
        if all(w["answer"]!=picks[selected] for w in witnesses):
            witnesses.append({"answer":picks[selected],"completion":picks})
            if len(witnesses)==2:
                break
    if shutil.which("lake"):
        def key(fragment):
            return json.dumps(fragment, sort_keys=True, separators=(",", ":"))
        index = keys.index(selected)
        payload = {
            "before": [len(domains[k]) for k in keys[:index]],
            "choices": [key(answer) for answer in domains[selected]],
            "after": [len(domains[k]) for k in keys[index + 1:]],
            "probes": probes,
            "witnesses": [key(w["answer"]) for w in witnesses],
        }
        verdict = verified_editor(payload, "classify")
    elif len(witnesses)==2:
        verdict="Multiple"
    elif unresolved:
        verdict="Unknown"
    else:
        verdict="Unique" if witnesses else "Impossible"
    return {"revision":digest(doc),"id":selected,"domains":domains,"equality":"exact source tree",
            "verdict":verdict,"witnesses":witnesses,"checked":checked}


def propose(doc, n, fragment, expansions=None):
    need(natural(n), "invalid hole ID")
    give(doc,n,fragment,expansions)
    return {"schema":PROPOSAL,"document":doc["document"],"base":digest(doc),"id":n,"fragment":fragment}


def apply(doc, suggestion, expansions=None):
    exact(suggestion, ("schema","document","base","id","fragment"))
    need(suggestion["schema"] == PROPOSAL and natural(suggestion["id"]), "malformed proposal")
    if suggestion["document"] != doc["document"] or suggestion["base"] != digest(doc):
        raise StaleSuggestion("proposal belongs to another document or snapshot")
    return give(doc, suggestion["id"], suggestion["fragment"],expansions)


def read_file(path):
    return parse_json(Path(path).read_text(encoding="utf-8"))


def save_new(path, obj):
    # Publish a complete new snapshot atomically, even with competing writers.
    target = Path(path)
    fd, name = tempfile.mkstemp(dir=target.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as stream:
            json.dump(obj, stream, ensure_ascii=True, indent=2)
            stream.write("\n")
        os.link(name, target)
    finally:
        Path(name).unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="cmd", required=True)
    for label, keys in (("inspect",("draft",)),("prepare",("draft",)),("expand",("draft",)),("save",("draft","out")),
                        ("give",("draft","hole","fragment","out")),("refine",("draft","hole","fragment","out")),
                        ("propose",("draft","hole","fragment","out")),
                        ("apply",("draft","suggestion","out"))):
        sub = subs.add_parser(label)
        sub.add_argument("--rules", metavar="JSON", help="external expansion sites, e.g. {\"/forms/0/5\":\"repeat-pair\"}")
        for key in keys:
            sub.add_argument(key, type=int if key == "hole" else str)
    a = parser.parse_args()
    doc = read_file(a.draft)
    rules={}
    if a.rules:
        sites=parse_json(a.rules)
        need(isinstance(sites,dict),"expected an expansion site map")
        for key,rule in sites.items():
            need(re.fullmatch(r"/forms(?:/(?:0|[1-9][0-9]*))+",key),"invalid expansion path")
            rules[tuple(map(int,key.split("/")[2:]))]=rule
    if a.cmd == "inspect":
        print(json.dumps(inspect(doc,rules), indent=2))
    elif a.cmd == "expand":
        print(json.dumps(expand(doc,rules),indent=2))
    elif a.cmd == "prepare":
        print(json.dumps(prepareDraft(doc,rules),indent=2))
    elif a.cmd in ("give","refine"):
        operation=give if a.cmd=="give" else refine
        save_new(a.out,operation(doc,a.hole,parse_json(a.fragment),rules))
    elif a.cmd == "save":
        inspect(doc,rules)
        save_new(a.out,doc)
    elif a.cmd == "propose":
        save_new(a.out,propose(doc,a.hole,parse_json(a.fragment),rules))
    else:
        save_new(a.out,apply(doc,read_file(a.suggestion),rules))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as exc:
        message=str(exc)
        if message.startswith(("FrontError ", "StaticError ", "ReadError ", "Limit(", "Limit ")):
            sys.exit(message)
        sys.exit(f"{type(exc).__name__}: {message}")
