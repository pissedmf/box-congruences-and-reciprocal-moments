"""Build, inspect all constants and replay the BeyondBox library."""
import re
from tempfile import TemporaryDirectory

from verify import ROOT, run


def audit(modules):
    imports = "\n".join(f"import all {m}" for m in sorted(modules))
    check = """module

import Lean.Util.CollectAxioms
""" + imports + """

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for i in [:header.moduleNames.size] do
    let mod := header.moduleNames[i]!
    if (`BeyondBox).isPrefixOf mod then
      let mut count : Nat := 0
      for ci in header.moduleData[i]!.constants do
        if let .axiomInfo _ := ci then
          throwError "Unexpected axiom {ci.name} in {mod}"
        for dep in ← collectAxioms ci.name do
          unless allowed.contains dep do
            throwError "Unexpected dependency {dep} in {ci.name}"
        if ci.isTheorem && !ci.name.isInternal && !isPrivateName ci.name then
          count := count + 1
      logInfo m!"AUDIT {mod} {count}"
"""
    with TemporaryDirectory(dir=ROOT / ".lake", prefix="beyond-") as tmp:
        target = ROOT / tmp / "Axioms.lean"
        target.write_text(check, encoding="utf-8")
        return run("lake", "env", "lean", str(target))


def main():
    sources = sorted((ROOT / "BeyondBox").rglob("*.lean")) + [ROOT / "BeyondBox.lean"]
    expected = {".".join(f.relative_to(ROOT).with_suffix("").parts) for f in sources}
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "BeyondBox").strip())
    result = audit(expected)
    counts = re.findall(r"(?m)^AUDIT (\S+) (\d+)$", result)
    seen = {m for m, _ in counts}
    if seen != expected or len(counts) != len(seen):
        raise SystemExit(f"Incomplete dependency inspection {sorted(expected ^ seen)}")
    print(f"All constants passed the axiom check in {len(seen)} modules.")
    print(f"{sum(int(n) for _, n in counts)} public theorems including generated lemmas.")
    content = [f.read_text(encoding="utf-8") for f in sources]
    written = sum(len(re.findall(r"(?m)^(?:@\[.*?\] )?(?:theorem|lemma) ", s))
                  for s in content)
    print(f"{written} explicit theorem or lemma declarations in "
          f"{sum(len(s.splitlines()) for s in content)} source lines.")
    if not written:
        raise SystemExit("No explicit theorems found")
    log = run("lake", "env", "leanchecker", "-v", "BeyondBox")
    replayed = set(re.findall(r"(?m)^replaying (\S+)", log))
    if replayed != expected:
        raise SystemExit(f"Unexpected replay set {sorted(replayed ^ expected)}\n{log[:1000]}")
    print(f"Kernel replay passed for all {len(expected)} modules including the root.")


if __name__ == "__main__":
    main()
