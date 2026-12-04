"""Check transitive axiom dependencies of compiled Lean project libraries."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]

AUDIT = """
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.imports.map (·.module)
  let foundations := [`propext, `Classical.choice, `Quot.sound]
  let mut counts : NameMap Nat := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless owner != `Lean && modules.contains owner do continue
    match info with
    | .thmInfo .. | .axiomInfo .. =>
      let deps ← collectAxioms name
      let unexpected := deps.filter fun a => !foundations.contains a
      unless unexpected.isEmpty do throwError "{name} depends on {unexpected}"
      counts := counts.insert owner (counts.getD owner 0 + 1)
    | _ => pure ()
  let total := counts.toList.foldl (fun n entry => n + entry.2) 0
  if total == 0 then throwError "No project theorem declarations were audited"
  logInfo m!"Audited {total} compiled theorem and axiom declarations across {counts.size} project libraries with proofs."
"""


def main():
    config = (ROOT / "lakefile.toml").read_text()
    targets = re.findall(r'\[\[lean_lib\]\]\s*name\s*=\s*"([A-Za-z][\w.]*)"', config)
    if not targets or len(targets) != config.count("[[lean_lib]]"):
        raise ValueError("Could not enumerate every Lean library in lakefile.toml")
    # Standalone use also checks that the object files correspond to the current sources.
    subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL)
    with tempfile.TemporaryDirectory() as directory:
        script = Path(directory) / "Audit.lean"
        imports = ["import Lean"] + [f"import {name}" for name in targets]
        script.write_text("\n".join(imports) + "\n" + AUDIT)
        subprocess.run(["lake", "env", "lean", str(script)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
