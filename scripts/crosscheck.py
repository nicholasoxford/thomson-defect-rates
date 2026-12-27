"""Additional checks. Run under lake env from lean/ after the full verification."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from replay import AUDIT, PERMITTED, reports, require


def crosscheck(out):
    obj = out / "objects"
    require((obj / "ThomsonConclusion.olean").is_file(), "Missing build. Run scripts/verify.sh first.")
    env = dict(os.environ, LEAN_PATH=str(obj) + os.pathsep + os.environ["LEAN_PATH"], LEAN_NUM_THREADS="1")
    config = AUDIT / "nanoda.json"
    settings = json.loads(config.read_text())
    names = settings["pp_declars"]
    require(names == ["Thomson.ground_nonempty"] + ["Thomson.Email.Verified." + n for n in (
        "all_rates", "minimum_energy", "fixed_tolerance", "vanishing_tolerance",
        "simultaneous_test", "schedule")], "Wrong root declarations")
    require(set(settings["permitted_axioms"]) == PERMITTED and
            settings["unpermitted_axiom_hard_error"] is True, "Unexpected axiom policy")

    def step(label, *cmd, **kwargs):
        print(f"Starting {label}", flush=True)
        then = time.monotonic()
        proc = subprocess.run(cmd, env=env, **kwargs)
        if proc.returncode:
            if proc.stdout:
                print(proc.stdout.decode(errors="replace"), flush=True)
            proc.check_returncode()
        print(f"{label} passed in {time.monotonic() - then:.2f}s", flush=True)
        if proc.stdout is not None:
            print(proc.stdout.decode(), flush=True)
            return proc.stdout.decode()

    client = AUDIT / "Compatibility.lean"
    output = step("compatibility", "lean", "-DwarningAsError=true", client, stdout=subprocess.PIPE)
    require(len(reports(client.read_text(), output)) == 5, "Missing compatibility reports")
    walk = step("dependency walk", "lean", "--run", AUDIT / "Dependencies.lean",
                "ThomsonConclusion", *names, stdout=subprocess.PIPE)
    for dep in ("Email.Imported.profile", "Competitor.Cylinder.Globe.atlas", "DyadicGeo.ShellMix.collar_input"):
        require(f"Thomson.{dep} reached=true" in walk.splitlines(), f"Missing input {dep}")
    for dep in ("Trade.from_sphere", "Trade.cost_from_goel"):
        require(f"Thomson.{dep} reached=false" in walk.splitlines(), f"Unexpected reliance on {dep}")

    binary = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    # Finish exporting before starting the second checker to keep memory demand lower.
    with tempfile.TemporaryFile(dir=out) as stream:
        step("leanexport", binary / "leanexport", "ThomsonConclusion", "--", *names, stdout=stream)
        print(f"Export size {stream.tell()} bytes", flush=True)
        stream.seek(0)
        meta = json.loads(stream.readline())["meta"]
        require(meta["lean"]["version"] == "4.35.0", "Unexpected Lean in export")
        print(meta, flush=True)
        stream.seek(0)
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(2**20), b""):
            digest.update(block)
        print(f"Export SHA256 {digest.hexdigest()}", flush=True)
        stream.seek(0)
        result = step("Nanoda", binary / "nanoda_bin", config, stdin=stream, stdout=subprocess.PIPE)
    require(re.search(r"^Checked [1-9]\d* declarations with no errors$", result, re.M), "No success message")
    for name in names:
        require(re.search(r"^theorem " + re.escape(name) + r"\s", result, re.M), f"Missing {name}")
    print("Independent checker reported success and printed all seven requested declarations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=AUDIT.parent / ".verify")
    crosscheck(parser.parse_args().output.resolve())
