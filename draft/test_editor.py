"""Editor §§21–22 checked through the same CMTT entry points as text input."""
from pathlib import Path
import os
import unittest
import shutil
from unittest.mock import patch
from draft import DraftError, FrontError, StaticError, inspect, give, refine, expand, prepareDraft, source, kernel, classify, verified_editor
from proof_goals import lf

def hole(n,kind="expr"):
    return {"hole":kind,"id":n}

def doc(forms,next_hole=1):
    return {"schema":"risp-draft/1","document":"d4c4cfdc-80c7-4b93-9f51-fcb5a392dfe5",
            "revision":0,"next_hole":next_hole,"forms":forms}

def testfun(result,body,params=None):
    return ["def","run",[],params or [],result,body]

class EditorTests(unittest.TestCase):
    def test_contextual_drafts_share_the_written_phase_and_import_boundary(self):
        stage = ["contextual", ["phases", "1"], ["base"],
                 ["emit", "f", [], "U32", ["box", [], "U32", hole(0)]]]
        goal = inspect(doc([stage]))["goals"][0]
        self.assertEqual((goal["phase"], goal["type_constraint"]), (1, "U32"))
        stage[1][1] = "129"
        with self.assertRaisesRegex(FrontError, "phase nesting"):
            inspect(doc([stage]))
        stage[1][1] = "1"
        stage[3][4][3] = ["bump", "40"]
        dep = ["import", {"string": "interpreter/tests/cmtt/math.risp"}, ["plus-two", "as", "bump"]]
        checked = doc([dep, stage], 0)
        self.assertEqual(inspect(checked)["status"], "NeedsKernelPreparation")
        self.assertIn("(export f)", prepareDraft(checked)["residual"])
        stage[3][4][3] = ["bump", "#f"]
        with self.assertRaises(StaticError):
            inspect(checked)

    def test_kernel_uses_source_cli_for_expanded_buffers(self):
        root = Path(__file__).resolve().parents[1]
        text = '(def run () () String "雪")\n'
        with patch("draft.subprocess.run") as run:
            run.return_value.returncode = 0
            run.return_value.stdout = "ok\n"
            for command in ("analyze", "describe", "check"):
                for setting in ("", "/custom dir/risp"):
                    with self.subTest(command=command, setting=setting), patch.dict(os.environ, RISP=setting):
                        self.assertEqual(kernel(command, text), "ok")
                        run.assert_called_once_with(
                            [setting or "target/debug/risp", "interpreter/cli.risp", command, "-"],
                            cwd=root, input=text, encoding="utf-8", capture_output=True)
                        run.reset_mock()

    @patch("draft.shutil.which", return_value=None)
    def test_missing_interpreter_is_inconclusive(self, _which):
        draft = doc([testfun("U32", hole(0))])
        with patch("draft.subprocess.run", side_effect=FileNotFoundError()) as run:
            self.assertEqual(classify(draft, 0, {0: ["1"]}, 1)["verdict"], "Unknown")
            run.assert_called_once()

    def test_collection_literal_and_callback_holes(self):
        xs = ["List", "U32"]
        literal = doc([testfun(xs, ["list", hole(0,"type"), "1", hole(1)])], 2)
        self.assertEqual([g["type_constraint"] for g in inspect(literal)["goals"]], ["U32", "U32"])
        with self.assertRaises(StaticError):
            give(literal, 1, "#f")
        for op, args, result, callback, answer in [
                ("list-map", [], ["List","Bool"], ["Fn",["U32"],"Bool"],
                 ["lambda",[["n","U32"]],"Bool",["is-zero","n"]]),
                ("list-filter", [], xs, ["Fn",["U32"],"Bool"],
                 ["lambda",[["n","U32"]],"Bool","#t"]),
                ("list-fold", [{"string":""}], "String", ["Fn",["String","U32"],"String"],
                 ["lambda",[["acc","String"],["n","U32"]],"String","acc"]),
        ]:
            with self.subTest(op=op):
                draft = doc([testfun(result, [op, ["list","U32","1"], *args, hole(0)])])
                self.assertEqual(inspect(draft)["goals"][0]["type_constraint"], callback)
                self.assertEqual(prepareDraft(give(draft, 0, answer))["status"], "Ready")
        sort = doc([testfun(xs, ["list-sort",hole(0)])])
        self.assertEqual(inspect(sort)["goals"][0]["type_constraint"], xs)
        self.assertEqual(prepareDraft(give(sort, 0, ["list","U32"]))["status"], "Ready")

    def test_collection_sort_key_constraints(self):
        pairs = ["List",["Pair","U32","String"]]
        choose = ["lambda",[["entry",pairs[1]]],hole(0,"type"),hole(1)]
        draft = doc([testfun(pairs, ["list-sort-by","xs",choose], [["xs",pairs]])], 2)
        goal = inspect(draft)["goals"][0]
        self.assertEqual(set(goal["admissible_type_atoms"]), {"Bool","U32","I64","F64","String","Date","Symbol"})
        for k in ["Json","Bytes","Datum","Unit",["Map","U32"],pairs,["Fn",[],"Bool"]]:
            with self.subTest(key=k), self.assertRaisesRegex(StaticError, "sort key"):
                give(draft, 0, k)
        filled = give(draft, 1, ["field","entry","1"])
        self.assertEqual(inspect(filled)["goals"][0]["type_constraint"], "String")
        self.assertEqual(prepareDraft(give(filled,0,"String"))["status"], "Ready")
        with self.assertRaisesRegex(StaticError, "sort key"):
            inspect(doc([testfun(pairs, ["list-sort",hole(0)])]))
        with self.assertRaisesRegex(StaticError, "sort key"):
            inspect(doc([["def","sort",[["T"]],[["xs",["List","T"]]],["List","T"],
                          ["list-sort",["if",hole(0),"xs","xs"]]]]))

    def test_collection_ownership_and_captures(self):
        xs = ["List","U32"]
        say = ["lambda",[["n","U32"]],"U32",["begin",["print","line"],hole(0)]]
        body = ["begin", ["let","f",say], ["drop",["list-map","xs","f"]], ["list-map","xs","f"]]
        draft = doc([testfun(xs, body, [["xs",xs],["line","String"]])])
        row = inspect(draft)["goals"][0]["occurrences"][0]
        self.assertEqual(row["moved_roots"], ["/forms/0/3/1/0"])
        self.assertEqual(prepareDraft(give(draft, 0, "n"))["status"], "Ready")
        for stmt in [["drop","line"], ["drop",["list","String","line"]]]:
            with self.subTest(stmt=stmt), self.assertRaisesRegex(StaticError, "move"):
                inspect(doc([testfun(xs, ["begin",["let","f",say],stmt,"xs"], [["xs",xs],["line","String"]])]))
        capture = ["lambda",[],"String","line"]
        nested = ["lambda",[],["Fn",[],"String"],capture]
        with self.assertRaisesRegex(StaticError, "move"):
            inspect(doc([testfun("Unit", ["begin",["let","f",nested],["drop","line"],hole(0)], [["line","String"]])]))
        with self.assertRaises(FrontError):
            inspect(doc([testfun("Unit", ["begin",["let","f",capture],hole(0)], [["mut","line","String"]])]))
        with self.assertRaisesRegex(StaticError, "move"):
            inspect(doc([testfun("String", ["begin",["drop",["list-fold",["list","U32"],"seed",hole(0)]],"seed"],
                                 [["seed","String"]])]))
        with self.assertRaisesRegex(StaticError, "move"):
            inspect(doc([testfun(["List","String"], ["list","String","s","s",hole(0)], [["s","String"]])]))
        unknown_list = doc([testfun("Unit", ["begin",["drop","xs"],["drop",["list-sort","xs"]],hole(1)],
                                    [["xs",hole(0,"type")]])], 2)
        with self.assertRaisesRegex(StaticError, "move"):
            inspect(unknown_list)
        exclusive = ["begin",["borrow","r","unique","xs"],["drop",["list-sort","xs"]],["touch","r"],hole(0)]
        with self.assertRaisesRegex(StaticError, "loan conflict"):
            inspect(doc([testfun("Unit",exclusive,[["mut","xs",xs]])]))

    def test_inferred_result_bindings_and_match_scopes(self):
        body = ["begin", ["let", "r", ["ok", "3"]], ["let-ok", "n", "r"], ["ok", ["add", "n", hole(0)]]]
        draft = doc([testfun(["Result","U32"], body)])
        self.assertEqual(inspect(draft)["goals"][0]["type_constraint"], "U32")
        self.assertEqual(prepareDraft(give(draft, 0, "2"))["public"], ["run"])
        route = ["match-result", ["ok", "1"], ["ok", "n", ["format-i64", "+2"]], ["err", "msg", hole(0)]]
        draft = doc([testfun("String", route)])
        self.assertEqual(inspect(draft)["goals"][0]["type_constraint"], "String")
        self.assertEqual(prepareDraft(give(draft, 0, "msg"))["public"], ["run"])
        with self.assertRaises(FrontError):
            give(draft, 0, "n")

    def test_bytes_and_pipeline_holes(self):
        inspect_byte = doc([testfun("I64", ["bytes-len",hole(0)], [["b","Bytes"]])])
        self.assertEqual(inspect(inspect_byte)["goals"][0]["type_constraint"], "Bytes")
        self.assertEqual(prepareDraft(give(inspect_byte, 0, "b"))["public"], ["run"])
        cmds = ["List", ["List","String"]]
        capture = doc([testfun(["Pair",["List","U32"],"Bytes"], ["pipeline-bytes",hole(0),"b"],
                               [["cmds",cmds],["b","Bytes"]])])
        self.assertEqual(inspect(capture)["goals"][0]["type_constraint"], cmds)
        self.assertEqual(prepareDraft(give(capture, 0, "cmds"))["public"], ["run"])

    def test_script_scalar_holes_and_verified_spelling(self):
        draft = doc([testfun("F64", ["f64-div", hole(0), "2f64"])])
        self.assertEqual(inspect(draft)["goals"][0]["type_constraint"], "F64")
        closed = give(draft, 0, "-1.5e+2")
        self.assertEqual(prepareDraft(closed)["public"], ["run"])
        with self.assertRaises(StaticError):
            give(draft, 0, "+3")
        date = doc([testfun("I64", ["date-days-between", "d", hole(0)], [["d", "Date"]])])
        self.assertEqual(inspect(date)["goals"][0]["type_constraint"], "Date")
        self.assertEqual(prepareDraft(give(date, 0, "d"))["public"], ["run"])

    def test_call_argument_modes_match_kernel(self):
        for formal,actual,expected in [
                (["x","U32"],["share","a"],StaticError),
                (["x","U32"],["reborrow","r"],StaticError),
                (["shared","x","U32"],"a",StaticError),
                (["x","U32"],["share","missing"],FrontError),
                (["shared","x","U32"],"missing",FrontError),
                (["shared","x","U32"],["share","a","a"],FrontError)]:
            with self.subTest(formal=formal,actual=actual):
                defs=[["def","f",[],[formal],"U32","0"]]
                params=[["a","U32"],["shared","r","U32"]]
                call=["f",actual]
                with self.assertRaises(expected):
                    give(doc(defs+[testfun("U32",hole(0),params)]),0,call)
                with self.assertRaises(expected):
                    prepareDraft(doc(defs+[testfun("U32",call,params)],0))

    def test_lambda_ownership_context_is_local(self):
        body=["begin",["drop","a"],["borrow","r","shared","n"],
              ["let","f",["Fn",[],"U32"],["lambda",[],"U32",hole(0)]],
              ["add",["load","r"],["invoke","f"]]]
        d=doc([testfun("U32",body,[["mut","a","Datum"],["mut","n","U32"]])])
        occurrence=inspect(d)["goals"][0]["occurrences"][0]
        for key in ("locals","moved_roots","moved_places","live_loans","continuation"):
            self.assertFalse(occurrence[key],key)
        self.assertEqual(prepareDraft(give(d,0,"1"))["public"],["run"])

    def test_refine_and_fresh_ids(self):
        d=doc([testfun(["Pair","U32","Bool"],hole(0))])
        self.assertEqual(inspect(d)["goals"][0]["type_constraint"],["Pair","U32","Bool"])
        new=refine(d,0,["pair",hole(1),hole(2)])
        self.assertEqual([g["type_constraint"] for g in inspect(new)["goals"]],["U32","Bool"])
        with self.assertRaises(DraftError):
            refine(d,0,["pair",hole(0),hole(1)])
        closed=give(give(new,1,"7"),2,"#t")
        self.assertEqual(prepareDraft(closed)["public"],["run"])

    def test_worked_decision_and_whole_continuation(self):
        src="(def spine () ((shared r Datum)) U32 (match-ref r (nil 0) (bool (b) 0) (num (n) 0) (sym (s) 0) (cons (h t) (add 1 (spine (reborrow t))))))"
        d=doc([*lf.read(src),testfun(hole(0,"type"),["begin",["let","n","U32",hole(1)],["pair","n","xs"]],[["xs","Datum"]])],2)
        g=inspect(d)["goals"]
        self.assertEqual(g[0]["type_constraint"],["Pair","U32","Datum"])
        self.assertEqual(g[1]["occurrences"][0]["continuation"][0]["binder"],"/forms/1/3/0/0")
        with self.assertRaises(DraftError):
            give(d,1,["begin",["drop","xs"],"0"])
        for answer in ["0",["spine",["share","xs"]]]:
            self.assertEqual(prepareDraft(give(give(d,1,answer),0,["Pair","U32","Datum"]))["public"],["spine","run"])

    def test_copy_expansion_and_opaque_quote(self):
        d=doc([testfun(["Pair","Datum","Datum"],["repeat-pair",hole(0)],[["xs","Datum"]])])
        rules={(0,5):"repeat-pair"}
        goal=inspect(d,rules)["goals"][0]
        self.assertEqual([o["expanded"] for o in goal["occurrences"]],["/forms/0/5/1","/forms/0/5/2"])
        with self.assertRaises(DraftError):
            give(d,0,"xs",rules)
        closed=give(d,0,["quote",[]],rules)
        self.assertEqual(expand(closed,rules)["forms"][0][-1],["pair",["quote",[]],["quote",[]]])
        self.assertEqual(prepareDraft(closed,rules)["status"],"Ready")
        quoted=doc([testfun("Datum",["quote",["repeat-pair","xs"]])],0)
        with self.assertRaises(ValueError):
            inspect(quoted,{(0,5,1):"repeat-pair"})

    def test_persist_expansion_returns_to_producer_scope(self):
        st=["staged","1",["base"],["emit","add-offset",["U32"],"U32",
            ["glet","k","U32","4",["code",[["x","U32"]],"U32",["add","x",["persist","U32",hole(0)]]]]]]
        d=doc([st]);rules={(0,3,4,4,3,2):"persist"}
        g=inspect(d,rules)["goals"][0]
        self.assertEqual((g["phase"],set(g["locals"])),(0,{"k"}))
        with self.assertRaises(DraftError):
            give(d,0,"x",rules)
        closed=give(d,0,"k",rules)
        r=prepareDraft(closed,rules)
        self.assertEqual(set(x["kind"] for x in r["origins"]),{"template","lift","export"})
        self.assertTrue(all("source" in x for x in r["origins"]))
        origins = {x["kind"]: x for x in r["origins"]}
        call, = origins["template"]["calls"]
        self.assertEqual(call["target"], origins["lift"]["name"])
        self.assertEqual(call["source"], "/forms/0/3/4/4/3/2")

    def test_nested_stage_and_discarded_branch(self):
        st=["staged","2",["base"],["emit","f",["U32"],"U32",["if","#t",
            ["code",[],["Code",["U32"],"U32"],["code",[["x","U32"]],"U32","x"]],
            ["code",[],["Code",["U32"],"U32"],["code",[["z","U32"]],"U32",hole(0)]]]]]
        d=doc([st])
        with patch("draft.kernel",side_effect=AssertionError("open draft ran a build")):
            g=prepareDraft(d)["goals"][0]
        self.assertEqual((g["phase"],set(g["locals"])),(2,{"z"}))
        self.assertEqual(prepareDraft(give(d,0,"z"))["public"],["f"])

    def test_lf_context_and_replay_boundary(self):
        src=(Path(__file__).resolve().parents[1]/"lf/return-proof.risp").read_text()
        forms=lf.read(src); forms[1][2][3][2][2]=hole(0)
        d=doc(forms)
        g=inspect(d)["goals"][0]
        self.assertEqual((g["phase"],set(g["locals"])),("LF",{"f","h"}))
        self.assertEqual(g["type_constraint"],["Returns","f","41","41"])
        with self.assertRaises(DraftError):
            give(d,0,["app","h","40"])
        ready=prepareDraft(give(d,0,["app","h","41"]))
        self.assertEqual(ready["public"],["inc"])
        forms[1][2][3][2][2]=["app","h","41"]
        forms[1][1][3]=hole(0)
        with patch("draft.kernel",side_effect=AssertionError("open proof executed")):
            self.assertEqual(prepareDraft(d)["goals"][0]["type_constraint"],["Returns",["core","inc"],"41","42"])
        bad=give(d,0,["by-run","inc","41","0"])
        with self.assertRaisesRegex(DraftError,"StaticError"):
            prepareDraft(bad)

    def test_writer_factory_goal_and_definition_link(self):
        factory = ["def","writer",[],[["path","String"]],["Fn",["String"],"Unit"],
                   ["begin",["eprint",{"string":"opening"}],
                    ["lambda",[["text","String"]],"Unit",["write-file","path","text"]]]]
        claim = ["LogsThenWritesCaptured",["writer-factory","writer"]]
        draft = doc([factory,["lf",["theorem","writer-law",claim,hole(0)]]])
        with patch("draft.kernel", side_effect=AssertionError("open proof ran the kernel")):
            self.assertEqual(inspect(draft)["goals"][0]["type_constraint"],claim)
        proved = give(draft,0,["by-writer-factory","writer"])
        links = {r["expanded"]:r["binder"] for r in expand(proved)["references"]}
        self.assertEqual(links["/forms/1/1/2/1/1"],"/forms/0/1")
        self.assertEqual(links["/forms/1/1/3/1"],"/forms/0/1")
        self.assertEqual(prepareDraft(proved)["status"],"Ready")

    def test_loan_goal_and_pending_obligations(self):
        d=doc([testfun("U32",["begin",["let-mut","x","U32","1"],["borrow","r","shared","x"],
             ["let","n","Unit",hole(0)],["load","r"]])])
        live=inspect(d)["goals"][0]["occurrences"][0]["live_loans"]
        self.assertEqual(live[0]["mode"],"shared")
        with self.assertRaisesRegex(DraftError,"loan conflict"):
            give(d,0,["begin",["assign-root","x","3"],["unit"]])

    def test_published_closed_kernel_and_staged_programs(self):
        import re
        root=Path(__file__).resolve().parents[1]
        counts=[0,0]
        for path in ["spec/risp-kernel-spec.md","spec/risp-interpreter-spec.md",
                     "risp-replay-fuel.md","stdlib/core.risp","fuel/extra.risp"]:
            text=(root/path).read_text()
            files=[text] if path.endswith(".risp") else re.findall(r"```lisp\n(.+?)\n```",text,re.S)
            for text in files:
                try:
                    forms=lf.read(text)
                except lf.TrialError:
                    continue
                try:
                    kernel("check", text)
                except DraftError as error:
                    if not str(error).startswith(("ReadError ", "FrontError ", "StaticError ")):
                        raise
                    if text.startswith(";; reject"):
                        with self.assertRaises(DraftError,msg=text):
                            inspect(doc(forms,0))
                        counts[1]+=1
                else:
                    self.assertFalse(inspect(doc(forms,0))["goals"],text)
                    counts[0]+=1
        self.assertGreaterEqual(counts[0],25)
        self.assertGreaterEqual(counts[1],11)

    def test_generic_function_pointers_and_view_constants(self):
        d=doc([["view","peek",["a"],[["r",["ref","a",["Pair","U32","U32"]]]],["ref","a","U32"],
                ["let","scratch","U32",hole(0),["project","r","0"]]],
               ["def","identity",[["A"]],[["x","A"]],"A","x"],
               testfun("U32",["begin",["let","p",["Pair","U32","U32"],["pair","1","2"]],
                             ["borrow","v",["via","peek"],"p"],["invoke",["fn-val","identity","U32"],["load","v"]]])])
        self.assertEqual(inspect(d)["goals"][0]["type_constraint"],"U32")
        with self.assertRaisesRegex(DraftError,"constant"):
            give(d,0,["add","0","1"])
        self.assertEqual(prepareDraft(give(d,0,"1"))["public"],["identity","run"])

    def test_type_solution_can_turn_read_into_move(self):
        # First direct use is unconstrained when reached. The second use forces
        # the parameter to be affine, so returning the pair would move it twice.
        d=doc([testfun(["Pair","Datum","Datum"],["pair","x","x"],[["x",hole(0,"type")]])])
        with self.assertRaisesRegex(DraftError,"move"):
            inspect(d)

    def test_prepare_open_and_closed_outcome_classes(self):
        with self.assertRaises(FrontError):
            prepareDraft(doc([testfun("U32",["add",hole(0),"missing"])]))
        with self.assertRaises(StaticError):
            prepareDraft(doc([testfun("U32",["add",hole(0),"#t"])]))
        bad=doc([testfun("U32","#t")],0)
        with self.assertRaisesRegex(StaticError,"^StaticError "):
            prepareDraft(bad)

    def test_proof_links_use_declaration_order_and_local_shadowing(self):
        forms=lf.read("""(def inc () ((n U32)) U32 (add n 1))
          (lf (family P (Pi (x Word) type))
              (rule make (Pi (n Word) (P n)))
              (theorem use (Pi (make Word) (P make)) (lam x (app make x)))
              (theorem obs (Returns (core inc) 0 1) (by-run inc 0 3)))""")
        links={row["expanded"]:row["binder"] for row in expand(doc(forms,0))["references"]}
        self.assertEqual(links["/forms/1/3/2/2/0"],"/forms/1/1/1")
        self.assertEqual(links["/forms/1/3/2/2/1"],"/forms/1/3/2/1/0")
        self.assertEqual(links["/forms/1/3/3/2/1"],"/forms/1/2/1")
        self.assertEqual(links["/forms/1/3/3/2/2"],"/forms/1/3/3/1")
        self.assertEqual(links["/forms/1/4/2/1/1"],"/forms/0/1")
        self.assertEqual(links["/forms/1/4/3/1"],"/forms/0/1")

    def test_view_projection_lifetime_and_generic_references(self):
        forms=lf.read("""(view fst (a) ((r (ref a (Pair U32 U32)))) (ref a U32) (project r 0))
          (def f () ((p (Pair U32 U32))) U32 (begin (borrow q (via fst) p) (load q)))
          (def id ((T)) ((x T)) T x)""")
        links={row["expanded"]:row["binder"] for row in expand(doc(forms,0))["references"]}
        self.assertEqual(links["/forms/0/5/1"],"/forms/0/3/0/0")
        self.assertEqual(links["/forms/0/4/1"],"/forms/0/2/0")
        self.assertEqual(links["/forms/1/5/1/2/1"],"/forms/0/1")
        self.assertEqual(links["/forms/2/3/0/1"],"/forms/2/2/0/0")
        self.assertEqual(links["/forms/2/4"],"/forms/2/2/0/0")

    def test_goal_reports_partial_move_before_selecting_sibling(self):
        pair=["Pair","Datum","Datum"]
        body=["begin",["drop",["field","p","0"]],hole(0)]
        d=doc([testfun("Datum",body,[["p",pair]])])
        row=inspect(d)["goals"][0]["occurrences"][0]
        self.assertEqual(row["moved_roots"],[])
        self.assertEqual(row["moved_places"],[{"root":"/forms/0/3/0/0","fields":["0"]}])
        with self.assertRaisesRegex(DraftError,"move"):
            give(d,0,["field","p","0"])
        self.assertEqual(prepareDraft(give(d,0,["field","p","1"]))["status"],"Ready")

    def test_finite_candidate_classification_distinguishes_budget(self):
        d=doc([testfun("U32",hole(0))])
        for answers,budget,status in [(["0","1"],1,"Unknown"),(["0","1"],2,"Multiple"),
                                      (["0","#t"],2,"Unique"),(["#t"],1,"Impossible")]:
            self.assertEqual(classify(d,0,{0:answers},budget)["verdict"],status)

    @unittest.skipUnless(shutil.which("lake"), "requires the verified JSON endpoint")
    def test_direct_source_endpoint_checks_atom_spelling(self):
        for invalid in ["", "x y", "a)b", "a;comment", "4294967296", "λ"]:
            with self.subTest(atom=invalid), self.assertRaisesRegex(DraftError, "invalid Risp atom"):
                verified_editor([[invalid]], "source")
        self.assertEqual(verified_editor([["u32->datum", "4294967295"]], "source"),
                         "(u32->datum 4294967295)\n")

    def test_filesystem_primitives_in_drafts(self):
        text = lambda value: {"string": value}
        result = ["Pair", "Bool", ["Pair", ["List", "String"], "String"]]
        tree = doc([testfun(result, ["begin", ["make-dir", text("dir")],
            ["copy-file", text("a"), text("b")], ["rename-path", text("b"), text("c")],
            ["remove-file", text("c")], ["remove-dir", text("dir")],
            ["try-glob", text("."), hole(0)]])])
        self.assertEqual(inspect(tree)["goals"][0]["type_constraint"], "String")
        self.assertEqual(prepareDraft(give(tree, 0, text("*.txt")))["status"], "Ready")
        twice = doc([testfun("Unit", ["begin", ["drop","xs"], ["drop","xs"], ["unit"]],
                             [["xs",["List","String"]]])], 0)
        with self.assertRaises(StaticError):
            inspect(twice)

    def test_string_literal_is_data_and_source_offsets_are_utf8_bytes(self):
        text = '雪; () "quote"\\\n\x00\x7f'
        d = doc([testfun("Unit", ["print", hole(0)]),
                 ["def", "second", [], [], "String", {"string": "next"}]])
        filled = give(d, 0, {"string": text})
        ready = prepareDraft(filled)
        src, _ = source(filled["forms"])
        self.assertEqual(ready["residual"], src)
        self.assertIn(r'\u{0}\u{7f}', src)
        second = next(row for row in ready["origins"] if row["name"] == "second")
        self.assertEqual(second["start"], src.encode("utf-8").index(b"(def second"))
        if shutil.which("lake"):
            self.assertEqual(verified_editor(filled["forms"], "source"), src)
        self.assertEqual(ready["public"], ["run", "second"])

    def test_joint_search_tracks_each_hole_and_empty_domains(self):
        draft = doc([testfun("U32", ["add", hole(0), hole(1)])], 2)
        domains = {0: ["0", "1"], 1: ["#t", "2"]}
        for selected, budget, expected in [(0, 3, "Unknown"), (0, 4, "Multiple"),
                                            (1, 3, "Unknown"), (1, 4, "Unique")]:
            with self.subTest(selected=selected, budget=budget):
                result = classify(draft, selected, domains, budget)
                self.assertEqual(result["verdict"], expected)
        self.assertEqual(classify(draft, 0, {0: ["1"], 1: []}, 0)["verdict"], "Impossible")
        with patch("draft.kernel", side_effect=DraftError("Limit(proof)")):
            self.assertEqual(classify(draft, 1, domains, 4)["verdict"], "Unknown")


if __name__=="__main__":
    unittest.main()
