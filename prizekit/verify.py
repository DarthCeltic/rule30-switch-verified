"""Replay partial results with Lean 4.35.0 and the pinned Rule30PrizeKit checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "f954af90b0d011dcee9c77b00eef9c0fe4dda52a"
UNITS = ["Hybrid", "Seeds", "WhiteRuns", "Grouped", "Echoes", "Rule30TwoVisits"]
RECEIPT = ROOT / "checks.json"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def theorems(text):
    """Each public theorem in these files is at the top of one named namespace."""
    names = []
    namespace = None
    for line in text.splitlines():
        if line.startswith("namespace "):
            namespace = line.split()[1]
        if line.startswith("theorem "):
            require(namespace, line)
            names.append(namespace + "." + line.split()[1])
    require(names and len(names) == len(set(names)), "Invalid theorem manifest")
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kit", type=Path, help="Rule30PrizeKit root, with imports already built")
    parser.add_argument("--lean", type=Path, default=Path("lean"))
    parser.add_argument("--tmp", type=Path)
    parser.add_argument("--only", choices=UNITS)
    args = parser.parse_args()
    kit = args.kit.resolve()
    lib = kit / "lean" / ".lake" / "build" / "lib" / "lean"
    require(lib.is_dir(), "Build the imports as described in README.md first.")
    expected = json.loads(RECEIPT.read_text(encoding="utf8"))
    header = {"kit_commit": PIN, "checker_sha256": sha(kit / "Check.lean"),
              "toolchain": (kit / "lean-toolchain").read_text().strip()}
    require(header["toolchain"] == "leanprover/lean4:v4.35.0", "Wrong kit toolchain")
    require(header == expected["toolkit"], "Kit checker or toolchain differs")
    for rel, digest in expected["sources"].items():
        require(sha(kit / rel) == digest, "Kit source differs at " + rel)
    lean = shutil.which(str(args.lean))
    require(lean, "Lean executable unavailable")
    lean = str(Path(lean).absolute())
    checker = Path(lean).with_name("leanchecker" + Path(lean).suffix)
    env = dict(os.environ, LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=header["toolchain"])
    for unit in ([args.only] if args.only else UNITS):
        with tempfile.TemporaryDirectory(dir=args.tmp) as name:
            temp = Path(name)
            env.update(LEAN_PATH=os.pathsep.join([name, str(lib)]), TMP=name, TEMP=name, TMPDIR=name)

            def run(*cmd):
                p = subprocess.run(cmd, cwd=temp, env=env, encoding="utf8", stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=480)
                require(p.returncode == 0, unit + "\n" + p.stdout[:2500] + p.stdout[2500:][-400:])
                return p.stdout.strip()

            src = ROOT / (unit + ".lean")
            text = src.read_text(encoding="utf8")
            require(not re.search(r"\b(sorry|admit|native_decide|bv_decide|axiom|unsafe|extern|implemented_by)\b", text), unit)
            require("version 4.35.0," in run(lean, "--version"), "Wrong Lean version")
            require(sha(src) == expected["modules"][unit]["sha256"], unit + " has changed")
            shutil.copyfile(src, temp / src.name)
            log = run(lean, "-j1", "-s", "65536", "-o", unit+".olean", src.name)
            require(not log, log[:2500])
            replay = run(checker, "-v", unit)
            require(replay == "replaying " + unit, replay[:500])
            names = theorems(text)
            options = [arg for thm in names for arg in ("--headline", thm)]
            report = run(lean, "-j1", "-s", "65536", "--run", kit / "Check.lean", unit,
                         "--claim", "partial", *options)
            data = json.loads(report.splitlines()[-1])
            require(data["claim"] == "partial" and data["verdict"] == "pass"
                    and data["replay"]["ok"] and not data["official"] and not data["verifiedTargets"]
                    and not data["newAxioms"] and all(d["standardAxioms"] for d in data["declared"])
                    and len(data["headlines"]) == len(names)
                    and all(d["ok"] and d["typeMatches"] for d in data["headlines"]), report[-700:])
            row = {"sha256": sha(src), "theorems": names, "replayed_constants": data["replay"]["constants"],
                   "kit_partial": data["verdict"], "leanchecker": "pass", "new_axioms": data["newAxioms"]}
            require(row == expected["modules"][unit], unit + " receipt mismatch")
            print(unit, len(names), "theorems,", row["replayed_constants"], "constants passed", flush=True)


if __name__ == "__main__":
    main()
