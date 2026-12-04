"""Recheck Rust's accepted ownership graphs in the independent Lean analyzers."""
import copy
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    subprocess.run(["cargo", "build", "--offline", "-p", "risp-interpreter"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "graphCheck"], cwd=ROOT, check=True)
    rust = ROOT / "target/debug/risp"
    lean = ROOT / ".lake/build/bin/graphCheck"
    source = (ROOT / "spec/risp-kernel-spec.md").read_text()
    cases = [snippet for snippet in re.findall(r"```lisp\n(.*?)\n```", source, re.S)
             if snippet.startswith(";; accept")]
    if len(cases) != 8:
        raise AssertionError(f"expected all eight accepted §10 programs, found {len(cases)}")
    cases += [(ROOT / "stdlib/core.risp").read_text(), (ROOT / "ownership/last-use.risp").read_text()]
    with tempfile.TemporaryDirectory(prefix="risp-flow-") as d:
        graph_file = Path(d) / "graphs.json"

        def verify(graphs, expected):
            graph_file.write_text(json.dumps(graphs))
            outcome = subprocess.run([lean, graph_file], text=True, capture_output=True)
            if (outcome.returncode == 0) != expected:
                raise AssertionError((outcome.stdout, outcome.stderr, graphs))

        def prepare(text):
            command = subprocess.run([rust, "flow-graphs", "-"], input=text, capture_output=True,
                                     text=True, check=True)
            return json.loads(command.stdout)

        graphs = [graph for source in cases for graph in prepare(source)]
        verify(graphs, True)
        original = graphs[-1]
        stale = copy.deepcopy(original)
        use = next(n for n in stale["nodes"] if n["loan"][0] == "use")
        write = next(n for n in stale["nodes"] if n["loan"][0] == "owner" and n["loan"][2])
        use["loan"], write["loan"] = write["loan"], use["loan"]
        verify([stale], False)

        moved = copy.deepcopy(original)
        del_init = moved["nodes"][moved["entry"]]
        assert del_init["memory"] == ["assign", 0]
        del_init["memory"] = ["idle"]
        verify([moved], False)
        bad_edge = copy.deepcopy(original)
        bad_edge["nodes"][0]["succ"] = [len(bad_edge["nodes"])]
        verify([bad_edge], False)
    print(f"Lean accepted {len(graphs)} Rust-resolved function graphs across {len(cases)} programs,"
          " and rejected an uninitialized read, live-loan write and dangling edge.")


if __name__ == "__main__":
    main()
