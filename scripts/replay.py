"""Check reports and replay the freshly built objects. Run from lean/ under lake env."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path.cwd()
AUDIT = Path(__file__).resolve().parents[1] / "audit"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, msg):
    if not condition:
        raise SystemExit(msg)


def reports(source, output):
    expected = re.findall(r"^#print axioms (\S+)", source, re.M)
    entries = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
                         output, re.M)
    require(sorted(expected) == sorted(n for n, _ in entries), f"Missing or unexpected reports: {expected}")
    for name, items in entries:
        extra = {a.strip() for a in items.split(",") if a.strip()} - PERMITTED
        require(not extra, f"Extra axioms for {name}: {extra}")
    return expected


def verify(out):
    modules = json.loads((HERE / "modules.json").read_text())
    obj = out / "objects"
    require(int((out / "built").read_text()) == len(modules) == 732, "Incomplete build")
    objects = {p.relative_to(obj).with_suffix("").as_posix().replace("/", ".")
               for p in obj.rglob("*.olean")}
    require(objects == set(modules), "Wrong set of objects")
    libs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj), *libs]), LEAN_NUM_THREADS="1")

    def step(label, *cmd):
        print(f"Starting {label}", flush=True)
        before = time.monotonic()
        log = out / (label + ".log")
        with log.open("w") as f:
            proc = subprocess.Popen(cmd, env=env, cwd=HERE / "proof", stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            for line in proc.stdout:
                f.write(line)
                print(line, end="", flush=True)
            require(proc.wait() == 0, f"{label} failed (exit {proc.returncode})")
        print(f"{label} passed in {time.monotonic()-before:.2f}s", flush=True)
        return log.read_text()

    queries = []
    for name in modules:
        text = (HERE / "proof" / Path(*name.split(".")).with_suffix(".lean")).read_text()
        output = (out / "logs" / f"{name}.txt").read_text()
        if "#print axioms" in text:
            print(output)
        queries.extend(reports(text, output))
    require(len(queries) == len(set(queries)) == 48, "Expected 48 distinct reports")
    print("All 48 proof dependency reports passed.", flush=True)

    census = step("census", "lean", "--run", HERE / "Census.lean", *sorted(modules))
    require("Unique checked declaration names: 21727" in census.splitlines(), "Changed declaration total")
    excluded = [s for s in census.splitlines() if " unsafe=" in s]
    require(len(excluded) == 14 and all(s.endswith("._unsafe_rec unsafe=false partial=true")
                                       for s in excluded), "Inspect skipped declarations")
    repeated = [s for s in census.splitlines() if s.startswith("Duplicate ")]
    require(len(repeated) == 85 and all(s.endswith((".eq_1", ".congr_simp")) for s in repeated),
            "Inspect duplicate declarations")
    for group, total, skipped in [("Profile", 18877, 14), ("Upper", 8556, 9)]:
        order = (HERE / (group.lower() + "-order.txt")).read_text().splitlines()
        log = step(group.lower(), "lean", "--run", HERE / f"{group}Replay.lean", *order)
        require(f"Kernel replay completed. {total} declarations. {skipped} unsafe or partial entries excluded by Lean."
                in log.splitlines(), "Inspect replay counts")
    result = step("conclusion", "leanchecker", "-v", "ThomsonConclusion")
    require("replaying ThomsonConclusion" in result, "No final module replay")
    join = step("join", "lean", "--run", HERE / "KernelJoin.lean")
    require("Lean kernel accepted the application" in join, "No application check")
    statements = AUDIT / "Statements.lean"
    output = step("statements", "lean", "-DwarningAsError=true", statements)
    require(len(reports(statements.read_text(), output)) == 14, "Missing review checks")
    print("Clean source verification and statement checks finished.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]).resolve())
