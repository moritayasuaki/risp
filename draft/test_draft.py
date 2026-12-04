import copy
from pathlib import Path
import tempfile
import unittest

from draft import (DraftError, Inspection, OutsideProfile, StaleSuggestion, apply,
                   digest, edit, parse_json, propose, read_file, save_new)


class DraftTests(unittest.TestCase):
    def setUp(self):
        self.doc = read_file(Path(__file__).with_name("staged-goals.json"))

    def goals(self, doc):
        return {g["id"]: g for g in Inspection(doc).report()["goals"]}

    def test_round_trip_and_phase_provenance(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "snapshot.json"
            save_new(path,self.doc)
            reopened = read_file(path)
            self.assertEqual(self.doc,reopened)
            self.assertEqual(Inspection(self.doc).report(),Inspection(reopened).report())
            with self.assertRaises(FileExistsError):
                save_new(path,self.doc)
        g = self.goals(reopened)
        self.assertEqual([(g[n]["sort"],g[n]["phase"]) for n in g],
                         [("type",1),("expr",1),("expr",0)])
        self.assertEqual(set(g[1]["locals"]), {"x"})
        self.assertEqual(set(g[2]["locals"]), {"k"})
        self.assertEqual(g[2]["locals"]["k"]["binder"], "/forms/0/3/4/1")
        self.assertEqual([step for step,_ in g[2]["via"]], ["code","splice-producer","lift"])
        self.assertTrue(all(entry["type_constraint"] == "U32" for entry in g.values()))

    def test_fills_check_the_whole_draft(self):
        for hole, fragment in [(0,"Bool"), (1,"k"), (2,"x"), (2,"#f")]:
            with self.subTest(hole=hole,fragment=fragment), self.assertRaises(DraftError):
                propose(self.doc,hole,fragment)
        d = self.doc
        for n, fragment in [(0,"U32"),(1,"x"),(2,"k")]:
            d = apply(d,propose(d,n,fragment))
        self.assertEqual((d["revision"], d["next_hole"]), (3,3))
        self.assertEqual(Inspection(d).report()["status"], "NeedsKernelPreparation")

    def test_stale_after_rename_and_same_revision_fork(self):
        original = propose(self.doc,2,"k")
        forms = copy.deepcopy(self.doc["forms"])
        forms[0][3][4][1] = "offset"
        renamed = edit(self.doc,forms)
        with self.assertRaises(StaleSuggestion):
            apply(renamed, original)
        with self.assertRaises(DraftError):
            propose(renamed,2,"k")
        self.assertEqual(set(self.goals(renamed)[2]["locals"]), {"offset"})
        proposal = propose(renamed,2,"offset")
        other_forms = copy.deepcopy(forms)
        other_forms[0][3][4][3] = "5"
        fork = edit(self.doc,other_forms)
        self.assertEqual(renamed["revision"],fork["revision"])
        with self.assertRaises(StaleSuggestion):
            apply(fork,proposal)
        self.assertNotIn(2,self.goals(apply(renamed,proposal)))

    def test_preserve_ids_through_moves_and_refinement(self):
        before = self.goals(self.doc)
        forms = copy.deepcopy(self.doc["forms"])
        body = forms[0][3][4][4]
        body[3] = ["if", "#t", "0", body[3]]
        moved = edit(self.doc,forms)
        self.assertEqual(set(before),set(self.goals(moved)))
        self.assertNotEqual(before[2]["origin"], self.goals(moved)[2]["origin"])
        forms = copy.deepcopy(moved["forms"])
        forms[0][3][4][4][3][2] = {"hole":"expr","id":3}
        refined = edit(moved,forms)
        self.assertEqual(set(self.goals(refined)),{0,1,2,3})
        retired = apply(refined,propose(refined,3,"0"))
        with self.assertRaisesRegex(DraftError, "retired"):
            edit(retired,forms)

    def test_rejects_tampered_cache_and_invalid_data(self):
        with self.assertRaises(DraftError):
            Inspection({**self.doc,"scope":{"x":"U32"}})
        with self.assertRaises(DraftError):
            parse_json('{"forms":[],"forms":[]}')
        for value in ({"hole":"expr","id":3}, "ready?", "bad!", 9):
            forms = copy.deepcopy(self.doc["forms"])
            forms[0][2][1][-1][1] = ["note",value]
            with self.subTest(value=value),self.assertRaises(DraftError):
                edit(self.doc,forms)
        with self.assertRaises(DraftError):
            Inspection({**self.doc, "next_hole":1})
        forms = copy.deepcopy(self.doc["forms"])
        forms[0][3][4][4][3][1] = {"hole":"expr","id":2}
        with self.assertRaisesRegex(DraftError,"duplicate"):
            edit(self.doc,forms)

    def test_splice_actuals_resolve_at_future_phase(self):
        forms = copy.deepcopy(self.doc["forms"])
        forms[0][3][4][4][3][2] = [
            "splice", ["U32"], "U32", ["code", [["y","U32"]],"U32","y"],
            {"id":2,"hole":"expr"}]
        revised = edit(self.doc,forms)
        goal = self.goals(revised)[2]
        self.assertEqual((goal["phase"],set(goal["locals"])), (1,{"x"}))
        self.assertEqual(goal["via"][-1][0],"splice-actual")
        with self.assertRaises(DraftError):
            propose(revised,2,"k")

    def test_schema_and_fragment_boundary(self):
        with self.assertRaises(DraftError):
            Inspection({**self.doc,"schema":"risp-draft/123"})
        incorrect = {**propose(self.doc,2,"k"),"fragment":"x"}
        with self.assertRaises(DraftError):
            apply(self.doc,incorrect)
        forms = copy.deepcopy(self.doc["forms"])
        forms[0][3][4][4][2] = {"id":0,"hole":"expr"}
        with self.assertRaises(DraftError):
            edit(self.doc,forms)
        self.assertFalse(Inspection({**self.doc,"forms":[["lf"]]}).goals)

    def test_unstaged_quotes_are_opaque(self):
        plain = {**self.doc,"forms":[["def","datum",[],[],"Datum",["quote",["code","unbound"]]]]}
        self.assertEqual(self.goals(plain),{})
        self.assertEqual(digest(plain),digest(dict(reversed(list(plain.items())))))


if __name__ == "__main__":
    unittest.main()
