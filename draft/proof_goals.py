"""Inspect λΠ holes in the ordered LF signature without executing a replay."""
import importlib.util
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "risp_lf_trial", Path(__file__).resolve().parents[1] / "lf/risp-lf-check.py")
lf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lf)


def display(v, env):
    if v == lf.TYPE:
        return "type"
    if v[0] == "variable":
        return next((n for n, value in reversed(list(env.items())) if value == v), "_")
    if v[0] == "Pi":
        x = lf.fresh()
        n = "_"
        while n in env:
            n += "_"
        return ["Pi", [n, display(v[1], env)], display(v[2](x), {**env, n: x})]
    if v[0] == "family":
        return [v[1], *(display(a, env) for a in v[2])] if v[2] else v[1]
    if v[0] in ("rule", "word"):
        return str(v[1])
    if v[0] in ("core", "file-writer", "writer-factory"):
        return [v[0], v[1]]
    if v[0] == "app":
        return ["app", display(v[1], env), display(v[2], env)]
    if v[0] == "draft":
        return {"pending": v[1]}
    if v[0] == "lam":
        x = lf.fresh()
        return ["lam", "_", display(v[1](x), {**env, "_": x})]
    return list(v)


class Inspector(lf.LF):
    def __init__(self, editor, blocks):
        super().__init__(None)
        self.editor = editor
        self.sites = {}
        self.bindings = {}
        self.family_sites = {}
        self.proof_sites = {}
        def walk(x, p):
            if isinstance(x, dict):
                self.sites[x["id"]] = p
            elif isinstance(x, list):
                self.sites[id(x)] = p
                for i, v in enumerate(x):
                    walk(v, p + (i,))
        for p, block in blocks:
            walk(block, p)
            for i,d in enumerate(block[1:],1):
                self.declare(d)
                path=p+(i,)
                self.link_type(d[2],path+(2,),{})
                if d[0]=="theorem":
                    self.link_term(d[3],path+(3,),{})
                namespace=self.family_sites if d[0]=="family" else self.proof_sites
                namespace[d[1]]=path+(1,)

    def link_type(self, node, path, scope):
        if isinstance(node,dict):
            return
        if isinstance(node,str):
            if node in self.family_sites:
                self.editor.references[path]=self.family_sites[node]
            return
        if node[0]=="Pi":
            name,domain=node[1]
            self.link_type(domain,path+(1,1),scope)
            self.link_type(node[2],path+(2,),{**scope,name:path+(1,0)})
        else:
            self.link_type(node[0],path+(0,),scope)
            for i,argument in enumerate(node[1:],1):
                self.link_term(argument,path+(i,),scope)

    def link_term(self, node, path, scope):
        if isinstance(node,dict):
            return
        if isinstance(node,str):
            target=scope.get(node,self.proof_sites.get(node))
            if target is not None:
                self.editor.references[path]=target
        elif node[0]=="lam":
            self.link_term(node[2],path+(2,),{**scope,node[1]:path+(1,)})
        elif node[0]=="app":
            self.link_term(node[1],path+(1,),scope)
            self.link_term(node[2],path+(2,),scope)
        elif node[0]=="the":
            self.link_type(node[1],path+(1,),scope)
            self.link_term(node[2],path+(2,),scope)
        elif node[0] in ("core","by-run","by-affine","file-writer","by-write-file",
                        "writer-factory","by-writer-factory"):
            self.editor.references[path+(1,)]=self.editor.global_sites[node[1]]

    def goal(self, hole, sort, ctx, env, expected):
        e = self.editor
        p = self.sites[hole["id"]]
        scope = {n: (display(t, env), self.bindings.get(env.get(n), p)) for n,t in ctx.items()}
        e.hole(hole, sort, p, "LF", scope, ())
        e.proof_types[hole["id"]] = display(expected, env)
        return ("draft", hole["id"])

    def eval_type(self, a, env):
        if isinstance(a, dict):
            return ("draft", a["id"])
        return super().eval_type(a, env)

    def eval_term(self, t, env):
        if isinstance(t, dict):
            return ("draft", t["id"])
        return super().eval_term(t, env)

    def wellformed(self, a, ctx, env):
        if isinstance(a, dict):
            return self.goal(a, "type", ctx, env, lf.TYPE)
        if lf.form(a, "Pi", 2):
            x, dom = lf.binder(a[1])
            k = self.wellformed(dom, ctx, env)
            v = lf.fresh()
            self.bindings[v] = self.sites[id(a)] + (1,0)
            self.wellformed(a[2], {**ctx,x:k}, {**env,x:v})
            return self.eval_type(a, env)
        return super().wellformed(a,ctx,env)

    def kind(self,k,ctx,env):
        if not lf.form(k,"Pi",2):
            return super().kind(k,ctx,env)
        x,dom=lf.binder(k[1])
        t=self.wellformed(dom,ctx,env)
        v=lf.fresh()
        self.bindings[v]=self.sites[id(k)]+(1,0)
        self.kind(k[2],{**ctx,x:t},{**env,x:v})
        return self.kind_value(k,env)

    def declare(self,d):
        if lf.form(d,"rule",2):
            _,name,a=d
            if not lf.identifier(name) or name in self.kinds or name in self.types or name in lf.LF_WORDS:
                raise lf.FrontError("duplicate or reserved proof name")
            ty=self.wellformed(a,{},{})
            head=ty
            while head[0]=="Pi":
                head=head[2](lf.fresh())
            if head[0]!="draft" and (head[0]!="family" or head[1] in lf.BUILTIN_FAMILIES):
                raise lf.StaticError("rules must conclude in user-declared families")
            self.types[name]=ty
            self.vals[name]=("rule",name)
            return
        super().declare(d)

    def infer(self,t,ctx,env):
        if isinstance(t,dict):
            return self.goal(t,"expr",ctx,env,("draft","synthesized LF type"))
        if lf.form(t,"writer-factory",1) or lf.form(t,"by-writer-factory",1):
            name=t[1]
            if not isinstance(name,str) or name not in self.editor.signatures:
                raise lf.FrontError("unresolved writer factory")
            gs,params,result=self.editor.signatures[name]
            if gs or len(params)!=1 or params[0][0]!="own":
                raise lf.StaticError("ineligible writer factory")
            self.editor.equal(params[0][1],"String")
            callback=self.editor.ty(["Fn",["String"],"Unit"],self.sites[id(t)],self.editor.last,{},())
            self.editor.equal(result,callback)
            if t[0]=="writer-factory":
                return ("family","WriterFactory",())
            return ("family","LogsThenWritesCaptured",(("writer-factory",name),))
        if lf.form(t,"file-writer",1) or lf.form(t,"by-write-file",1):
            name=t[1]
            if not isinstance(name,str) or name not in self.editor.signatures:
                raise lf.FrontError("unresolved writer function")
            gs,params,result=self.editor.signatures[name]
            if gs or len(params)!=2 or any(mode!="own" for mode,_ in params):
                raise lf.StaticError("ineligible writer function")
            for _,ty in params:
                self.editor.equal(ty,"String")
            self.editor.equal(result,"Unit")
            if t[0]=="file-writer":
                return ("family","FileWriter",())
            return ("family","WritesText",(("file-writer",name),))
        if lf.form(t,"core",1) or lf.form(t,"by-run",3) or lf.form(t,"by-affine",1):
            name=t[1]
            if not isinstance(name,str) or name not in self.editor.signatures:
                raise lf.FrontError("unresolved executable identity")
            gs, params, result = self.editor.signatures[name]
            if gs or len(params)!=1 or params[0][0]=="shared":
                raise lf.StaticError("ineligible word function")
            self.editor.equal(params[0][1],"U32")
            self.editor.equal(result,"U32")
            if t[0]=="core":
                return lf.FN
            if t[0]=="by-affine":
                return ("family","WordAffine",(("core",name),("draft","coefficient"),("draft","offset")))
            n=lf.number(t[2])
            lf.number(t[3])
            return ("family","Returns",(("core",name),("word",n),("draft","replay result")))
        if lf.form(t,"app",2):
            g=self.infer(t[1],ctx,env)
            if g[0]=="draft":
                self.check(t[2],("draft","application argument"),ctx,env)
                return ("draft","application result")
            if g[0]!="Pi":
                raise lf.StaticError("application expects Pi")
            self.check(t[2],g[1],ctx,env)
            return g[2](self.eval_term(t[2],env))
        return super().infer(t,ctx,env)

    def check(self,t,expected,ctx,env):
        if isinstance(t,dict):
            self.goal(t,"expr",ctx,env,expected)
            return
        if lf.form(t,"lam",2) and expected[0] in ("Pi","draft"):
            n,body=lf.binder(t[1:])
            v=lf.fresh()
            self.bindings[v]=self.sites[id(t)]+(1,)
            dom=expected[1] if expected[0]=="Pi" else ("draft","lambda domain")
            cod=expected[2](v) if expected[0]=="Pi" else ("draft","lambda codomain")
            self.check(body,cod,{**ctx,n:dom},{**env,n:v})
            return
        actual=self.infer(t,ctx,env)
        def compatible(a,b):
            if callable(a) and callable(b):
                v=lf.fresh()
                return compatible(a(v),b(v))
            if isinstance(a,tuple) and isinstance(b,tuple):
                if (a and a[0]=="draft") or (b and b[0]=="draft"):
                    return True
                return len(a)==len(b) and all(compatible(x,y) for x,y in zip(a,b))
            return a==b
        if not compatible(expected,actual):
            raise lf.StaticError(f"LF type mismatch: {display(actual,env)} and {display(expected,env)}")
