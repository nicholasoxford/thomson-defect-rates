# Reproducing the formal checks

Use a fresh directory on a 64-bit machine with Bash, Git, Python 3.10 or newer and [elan](https://github.com/leanprover/elan). The first run needs network access for the pinned toolchain and Mathlib cache. No API keys, model calls or credentials for the source repository are required. See [measured resources and results](reproduction.md) before choosing parallelism. Allow substantial scratch space for the toolchain, dependency cache and project objects.

## 1. Fetch and inspect

```bash
git clone https://github.com/nicholasoxford/thomson-defect-rates.git
cd thomson-defect-rates
git rev-parse HEAD
git status --porcelain
python3 scripts/integrity.py
python3 -m unittest discover -s tests
```

For the recorded Linux run use `git checkout --detach 8da903519abf687926802f7ecd14e0c6292cb88b`. For all steps including the optional cross-check use `git checkout --detach 84556eb226bde25fd842e96edac2f515bf455a28`. The Lean sources, lockfile and full build and replay scripts are identical in these revisions. See [the results](reproduction.md). The integrity command checks the outer digests, every expanded ZIP member, the original manifest, 227 upstream digests and the proof import graph. It screens source text for placeholders and several ways to bypass ordinary proof checking. A source scan is only a warning system.

To compare the actual upstream Git objects independently of the embedded manifest, use the following commands. The script reads the pinned commit even if the clone's working files change.

```bash
git clone --depth 1 --branch v3 https://github.com/david44hello/paper_spherical-crystallization.git ../goel-v3
python3 scripts/integrity.py --goel ../goel-v3
```

## 2. Rebuild and replay

```bash
set -o pipefail
JOBS=2 bash scripts/verify.sh 2>&1 | tee ../thomson-verification.log
```

`JOBS` limits simultaneous compiler processes. Start at 1 on a memory-constrained machine. Each compiler gets one Lean worker thread. The script uses the pinned [lockfile](../lean/lake-manifest.json) and runs `lake exe cache get`. The standard library and Mathlib are trusted dependencies for this replay. Project modules, including the triangular certificate, build **from source**. An existing `.verify` directory causes a stop. Use a new clone, or move the previous output aside. Use an idle machine for reliable timings.

The stages are deliberately separate.

1. Match installed dependencies to their recorded Git revisions. Check the Lean version and original archive restrictions with `verify.py --structural`.
2. [build.py](../scripts/build.py) schedules all 732 modules in dependency order, with the original per-module flags. It saves new objects under `.verify/objects` and per-module output under `.verify/logs`. Sources and saved logs remain unchanged.
3. [replay.py](../scripts/replay.py) requires all source objects and all 48 named axiom reports. The allowlist contains only `propext`, `Classical.choice` and `Quot.sound`. [Census](../lean/Census.lean) inspects the compiled declarations, including duplicate names and compiler helpers.
4. [ProfileReplay](../lean/ProfileReplay.lean) and [UpperReplay](../lean/UpperReplay.lean) use Lean's kernel. They replay 552 and 495 modules, with 316 in common. The two groups cover 731 distinct files including `GeoDeepAudit`. `leanchecker -v ThomsonConclusion` replays the remaining file over its imports. [KernelJoin](../lean/KernelJoin.lean) checks the application term using the three contributing modules without importing the conclusion.
5. [Statements.lean](../audit/Statements.lean) checks the claims from a downstream file, including the expanded shared-witness criterion and the upstream definition by reflexivity. Fourteen further reports cover the projections, nonemptiness, definitions and normalization. The script rechecks source integrity and dependency pins.

Trust only a zero exit from the complete script. The messages `Verified source graph`, `Checked ... dependency reports`, and a single successful group replay describe intermediate steps. The initial checks do not certify a proof. Preserve the command, commit, raw output and process exit status if reporting a problem.

## 3. Inspect a built theorem

After the build, from the repository root, print the types and recheck the downstream file with the project objects first on Lean's search path.

```bash
cd lean
lake env bash -c '
  export LEAN_PATH="$PWD/../.verify/objects:$LEAN_PATH"
  lean -DwarningAsError=true ../audit/Statements.lean
'
cat ../.verify/logs/ThomsonConclusion.txt
cd ..
```

For a quick change to the inspection code only, write a separate client file containing `import ThomsonConclusion` followed by `#print Thomson.Email.SimultaneousRates`, `#print Thomson.Email.Admissible` or `#print axioms Thomson.Email.Verified.all_rates`. Run it with the same environment. Keep the original proof files unchanged.

## 4. Cross-check with the upstream types and a second checker

For the optional checks, keep the objects produced in step 2 and run from the repository root. This command uses the same Lake environment. The only extra disk use of consequence is a temporary declaration export written inside `.verify`. Its size and SHA-256 are printed during the run.

```bash
set -o pipefail
cd lean
LEAN_NUM_THREADS=1 lake env python3 ../scripts/crosscheck.py 2>&1 | tee ../../thomson-crosscheck.log
cd ..
```

* [Compatibility.lean](../audit/Compatibility.lean) checks five statements in Goel's configuration and Riesz conventions. The last two assert divergence for **every** witness and existence of at least one witness for every such optimal sequence.
* [Dependencies.lean](../audit/Dependencies.lean) reads the kernel constants of the six final declarations and `Thomson.ground_nonempty`. It follows type and value references, rejects reachable partial and unsafe entries and allows only the three standard axioms. The script checks that the profile, atlas and collar construction are reached and that two conditional shortcuts using Goel's theorem are absent. Reachability cannot by itself verify a proof.
* [crosscheck.py](../scripts/crosscheck.py) exports those seven roots and their dependencies with `leanexport`. It passes the export to `nanoda_bin`, a separate type checker. Both executables ship with the pinned toolchain used for the recorded run. The [configuration](../audit/nanoda.json) requires an error on any other axiom. The `proofs` field under `pp_options` controls pretty-printing. Proofs are checked. The driver requires the success message and all seven requested names in the printed declarations.

Nanoda checks the exported declarations, including dependencies outside this archive. It relies on the exporter to select and represent them correctly. No assertion of bit-for-bit identical exports across platforms is needed. The additional audit clients are elaborated by Lean and are outside the exported roots. This procedure does not run Goel's Comparator infrastructure or register anything externally.

## Original serial verifier

The preserved path uses a temporary build directory and removes it on exit. It repeats the compilation. The wrapper above retains objects and adds downstream statement checks. To reproduce the historical procedure independently of the new scheduler, use a separate checkout and run the following instead.

```bash
python3 scripts/integrity.py
cd lean
lake exe cache get
python3 ../scripts/integrity.py --dependencies
LEAN_NUM_THREADS=1 lake env python3 verify.py --split
```

The untouched ZIP alone requires `lake update` to generate its missing manifest before fetching the cache. The repository already supplies it. `--geometry`, `--upper` and `--profile` select subsets. `--structural` skips elaboration. Running the original script with no flags attempts one large replay. Use a single mode at a time.

## CI and failure modes

[Archive integrity](../.github/workflows/check.yml) runs without Lean on pushes and pull requests. [Full Lean verification](../.github/workflows/lean.yml) runs for main-branch changes under `lean/` or `archive/` and can be started manually. The full job starts without a project object cache, reports time and memory using GNU time and retains the console transcript for 30 days. A green integrity workflow alone says nothing about the full build.

A missing dependency, failed cache download, exhausted disk, killed compiler or timeout is an incomplete check. A Lean type error, unexpected axiom, missing report, mismatched declaration or replay error requires investigation. Keep the first failing module and its log. Never repair a run by skipping a module, relaxing the axiom allowlist, deleting a hypothesis or copying a prior project's objects into the build.

## Typesetting the note

The [four-page mathematical guide](../paper/defect-rates.pdf) links to fixed proof sources. To typeset its [source](../paper/defect-rates.tex) with a TeX Live installation including the newtx fonts, run the following from the repository root. The PDF is separate from the verification.

```bash
mkdir -p paper/build
cd paper
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build defect-rates.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build defect-rates.tex
```
