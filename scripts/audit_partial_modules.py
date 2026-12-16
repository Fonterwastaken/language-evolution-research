"""Audit successful new modules after an unsuccessful aggregate build.
A module is counted only if its own import and every declared axiom report pass.
This diagnostic does not replace or relax the full project build/audit.
"""
from pathlib import Path
import json
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
log = (root / "lean-build.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = sorted(set(re.findall(r"Built Formal\.(RC\d+\w*)\b", log)))
out = []
with tempfile.TemporaryDirectory() as tmp:
    for name in names:
        if int(re.match(r"RC(\d+)", name).group(1)) < 118:
            continue
        path = root / "Formal" / (name + ".lean")
        if not path.is_file():
            continue
        src = path.read_text()
        namespace = re.search(r"^namespace (\w+)$", src, re.M).group(1)
        declarations = [namespace + "." + t for t in re.findall(r"^theorem (\w+)", src, re.M)]
        stripped = re.sub(r"/-.*?-/", "", src, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        if re.search(r"\b(sorry|admit|axiom|unsafe|sorryAx)\b", stripped):
            out.append({"module": name, "status": "proof_escape", "count": 0})
            continue
        test = Path(tmp) / (name + ".lean")
        test.write_text("import Formal." + name + "\n" + "\n".join("#print axioms " + t for t in declarations) + "\n")
        try:
            run = subprocess.run(["lake", "env", "lean", str(test)], cwd=root, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
            (root / ("partial-" + name + "-axioms.log")).write_text(run.stdout)
            bad = []
            for t in declarations:
                m = re.search(r"'" + re.escape(t) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", run.stdout)
                if not m or ({x.strip() for x in (m.group(1) or "").split(",") if x.strip()} - allowed):
                    bad.append(t)
            ok = run.returncode == 0 and not bad
            out.append({"module": name, "status": "pass" if ok else "failure",
                        "count": len(declarations) if ok else 0, "missing_or_unapproved": bad})
        except subprocess.TimeoutExpired:
            out.append({"module": name, "status": "timeout", "count": 0})
report = {"scope": "exact checkout, individually imported modules; not full project approval",
          "modules": out, "audited_new_declarations": sum(x["count"] for x in out)}
(root / "partial-audit.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
