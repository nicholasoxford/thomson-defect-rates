"""Check provenance and dependency closure without running the proof code."""
import argparse
import graphlib
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PROOF = LEAN / "proof"
GOEL = "b2aed0b90d99f62d61a4859663d0321983a40e01"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_manifest(path):
    names = set()
    for line in path.read_text().splitlines():
        checksum, name = line.split("  ", 1)
        file = path.parent / name
        require(file.resolve().is_relative_to(path.parent) and name not in names, name)
        require(sha256(file.read_bytes()).hexdigest() == checksum, f"Digest mismatch: {name}")
        names.add(name)
    return names


def uncomment(text):
    # This is a conservative screen for this archive, not a general Lean parser.
    pieces, depth, pos = [], 0, 0
    for match in re.finditer(r"/-|-/(?!-)|--[^\n]*", text):
        token = match.group()
        if not depth:
            pieces.append(text[pos:match.start()])
            pieces.append(" ")
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        pos = match.end()
    require(depth == 0, "Unbalanced comment in source screen")
    return "".join(pieces) + text[pos:]


def proof_graph():
    graph = json.loads((LEAN / "modules.json").read_text())
    files = {p.relative_to(PROOF).with_suffix("").as_posix().replace("/", "."): p
             for p in PROOF.rglob("*.lean")}
    require(len(graph) == 732 and graph.keys() == files.keys(), "Module set changed")
    for name, file in files.items():
        source = uncomment(file.read_text())
        source = re.sub(r"^#print axioms .*$", "", source, flags=re.M)
        suspect = re.search(
            r"\b(sorry|sorryAx|admit|axiom|axioms|native_decide|ofReduceBool|ofReduceNat|"
            r"implemented_by|extern|unsafe|partial|run_cmd|setEnv|addDecl)\b|#(eval|exit)\b", source)
        require(suspect is None, f"Inspect {name}: {suspect}")
        imports = re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)\s*$",
                             source, re.M)
        local = sorted(dep for dep in imports if dep in files)
        require(local == graph[name], f"Import mismatch in {name}")
        for dep in set(imports) - set(local):
            require(dep.split(".")[0] in {"Mathlib", "Init"}, f"Unexpected import {dep}")
    order = list(graphlib.TopologicalSorter(graph).static_order())
    reachable = {"ThomsonConclusion"}
    for name in reversed(order):
        if name in reachable:
            reachable.update(graph[name])
    require(set(order) - reachable == {"GeoDeepAudit"}, "Unexpected theorem closure")
    print("732 modules, acyclic imports, 731 in the conclusion's import closure.")
    print("No flagged constructs in proof sources. This is not a kernel check.")


def compare_goel(repo, names):
    # Read the pinned Git objects, independent of the other checkout's working files.
    pairs = {name: name.replace("proof/", "lean/", 1) for name in names}
    pairs.update({"Upstream-" + f: f for f in ("LICENSE", "LICENSE-APACHE", "NOTICE")})
    for local, upstream in pairs.items():
        contents = subprocess.check_output(["git", "-C", repo, "show", f"{GOEL}:{upstream}"])
        require((LEAN / local).read_bytes() == contents, f"Goel mismatch: {local}")
    print(f"Matched 227 files and three notices to Goel v3 {GOEL}.")


def dependencies():
    lock = json.loads((LEAN / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in lock["packages"]}
    require(pins.get("mathlib") == MATHLIB, "Wrong Mathlib pin")
    for name, pin in pins.items():
        repo = LEAN / ".lake/packages" / name
        actual = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True)
        require(actual.strip() == pin, f"Wrong revision for {name}")
        subprocess.run(["git", "-C", repo, "diff", "--quiet", "HEAD", "--"], check=True)
    print(f"Matched {len(pins)} dependency checkouts including Mathlib {MATHLIB}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--goel", type=Path, help="Local clone containing Goel's v3 tag")
    parser.add_argument("--dependencies", action="store_true", help="Check initialized Lake packages")
    args = parser.parse_args()
    require(check_manifest(ROOT / "SHA256SUMS") == {
        "archive/Thomson-Combined.zip", "archive/Thomson-Combined.md", "lean/lake-manifest.json"
    }, "Unexpected outer manifest")
    with ZipFile(ROOT / "archive/Thomson-Combined.zip") as z:
        expected = check_manifest(LEAN / "SHA256SUMS") | {"SHA256SUMS"}
        require(set(z.namelist()) == expected and len(z.infolist()) == len(expected) == 771,
                "Archive membership mismatch")
        for name in expected:
            require((LEAN / name).read_bytes() == z.read(name), f"Archive mismatch: {name}")
        require(z.read("README.md") == (ROOT / "archive/Thomson-Combined.md").read_bytes(),
                "Companion Markdown mismatch")
    vendor = check_manifest(LEAN / "Upstream-SHA256.txt")
    require(len(vendor) == 227 and vendor == {
        str(p.relative_to(LEAN)) for p in (PROOF / "SphericalCrystallization").rglob("*.lean")
    }, "Unexpected upstream file set")
    print("ZIP and companion verified. All 771 members match the expanded tree.")
    proof_graph()
    if args.goel:
        compare_goel(args.goel, vendor)
    if args.dependencies:
        dependencies()


if __name__ == "__main__":
    main()
