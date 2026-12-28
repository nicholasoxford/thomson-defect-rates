# Verification record

**Clean Linux reproduction passed.** The build, declaration census, split kernel replay, final application and downstream checks completed with exit status 0. This is machine verification of the specified propositions. The [scope audit](audit.md) addresses their interpretation. [Instructions](verification.md) · [Full Actions run](https://github.com/nicholasoxford/thomson-defect-rates/actions/runs/52053487245)

## Inputs

* **26 December 2026 package.** [Source snapshot 91fba6b](https://github.com/nicholasoxford/thomson-defect-rates/tree/91fba6b1a22d78c5d49171d730bf2fd478c2b1b3) preserves the two files, expanded ZIP and dependency lock. The [verification revision 8da9035](https://github.com/nicholasoxford/thomson-defect-rates/tree/8da903519abf687926802f7ecd14e0c6292cb88b) adds the parallel driver, statement checks and workflows.
* **ZIP** · `1ef15196cd711b194600fa4fd82217ff4eb88c2f04336eb50661287e2ebd202e`
* **Markdown** · `b231123b606297801edc785063bdcb2fd8352cd736df894dfb4cae83900ca0ee`
* **Source comparison.** A fresh anonymous clone matched the 771 archive members. The separate Markdown is byte-identical to the archived README. All 227 incorporated files and three upstream notices matched Goel's v3 commit. The original project contains no prebuilt objects. [Integrity run](https://github.com/nicholasoxford/thomson-defect-rates/actions/runs/52053466763)

## Clean checkout on Linux

[GitHub Actions run 52053487245](https://github.com/nicholasoxford/thomson-defect-rates/actions/runs/52053487245/job/160949774507) ran on 27 December 2026 UTC from a clean checkout of `8da903519abf687926802f7ecd14e0c6292cb88b` with Ubuntu 24.04 x86-64, elan 4.5.0 and Python 3. The run obtained Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency revisions were checked before and after. The normal Mathlib cache supplied dependency objects. No project, certificate or previous run objects were supplied. The build used the original compiler flags and the unmodified split replay programs, with a new parallel scheduler. The archived serial invocation was not run separately.

```bash
JOBS=3 /usr/bin/time -v bash scripts/verify.sh
```

| Stage | Elapsed seconds | Result |
| --- | ---: | --- |
| [Build through ThomsonConclusion](../evidence/linux-8da9035.log#L816) | 1,882.93 | 732 modules completed in dependency order, including 227 upstream sources |
| [Census](../evidence/linux-8da9035.log#L1749) | 0.58 | 21,727 distinct checked names |
| [Profile replay](../evidence/linux-8da9035.log#L2305) | 1,459.92 | 552 modules, 18,877 declarations |
| [Upper replay](../evidence/linux-8da9035.log#L2813) | 33.11 | 495 modules, 8,556 declarations |
| [Final module](../evidence/linux-8da9035.log#L2816) | 9.35 | `leanchecker` replayed `ThomsonConclusion` |
| [Application](../evidence/linux-8da9035.log#L2819) | 3.92 | Kernel accepted the constructed inputs directly |
| [Downstream checks](../evidence/linux-8da9035.log#L2823-L2838) | 4.37 | 14 axiom reports including existence, shared budget, energy and spacing |
| Setup and other checks, by subtraction | 86.18 | Includes toolchain, dependencies, integrity and report checks |
| **[Whole script](../evidence/linux-8da9035.log#L2843-L2865)** | **3,480.36** | **58 min 0.36 s, exit 0** |

**Resources.** The runner reported 15 GiB RAM, no swaps in GNU time, and 85 GiB initially free on disk. GNU time reported a maximum resident set of 9,739,300 KiB (about 9.29 GiB), 6,679.59 s user and 1,017.07 s system CPU time. This maximum is not a sum of simultaneous workers. Final disk use was 589 MiB for `.verify`, 7.3 GiB for `lean/.lake` and 3.0 GiB for `~/.elan`, excluding other caches and transient downloads. These are observations, not minimum requirements. Plan for at least 16 GiB RAM and 20 GiB of free space, more on a busy system. Use fewer parallel jobs if necessary. The replay alone can be memory intensive.

**Transcript.** The [exact verification.log artifact](../evidence/linux-8da9035.log) is retained here beyond the Actions retention period. Its SHA-256 is `09e2af26b59570dd616b7e4400042e686e84ca666d5dc37177d77f8e47a1823a`. The artifact captures the timed script. The surrounding workflow log records the runner and disk measurements. The driver saves compiler diagnostics in separate per-module logs and prints the requested report files, so the transcript does not enumerate all compiler warnings.

**What was checked.** A second pass through the transcript matched all 732 completion records to the import order, both complete replay orders to their respective manifests and the 62 distinct axiom reports to the names requested in source. All 62 list precisely `propext`, `Classical.choice` and `Quot.sound`, including the [six endpoints](../evidence/linux-8da9035.log#L883-L888). The import graph is acyclic. The conclusion reaches 731 modules including itself. The separate `GeoDeepAudit` also compiled and was replayed. The source scan flagged no placeholders, custom axioms or unsafe declarations.

**Exclusions and overlaps.** There were 21,812 safe name occurrences, including 85 repeated names ending in `.eq_1` or `.congr_simp`. The census requires equality or matching theorem names, universes, types and mutual groups. It need not identify the proof terms of duplicate theorems. Lean's replay excludes 14 compiler-generated partial `._unsafe_rec` entries in the profile group and nine in the upper group, 14 distinct entries overall. They are auxiliary recursive implementations. The two replays share 316 modules. Adding their declaration counts would double count shared work. Their union covers all modules except the separately replayed conclusion.

## Additional checks on Apple silicon

A second [source build](../evidence/macos-build.log) completed on an Apple M1 Pro, 16 GiB RAM, macOS 26.2 arm64. A local clone of `91fba6b` had no project objects. Its Lake dependencies alone were prepared in a separate directory with the same toolchain and Lake file, then moved into the checkout. The generated lock is the one in the repository. Installing Lean took 36.12 s, resolving and caching dependencies with `lake update` took 98.76 s, and a subsequent cache check took 16.74 s.

The build used the `8da9035` driver and four single-threaded compiler workers at most. It took **4,717.99 s** (1 h 18 min 37.99 s) under macOS `time -l`, which reported 6,050,332,672 bytes maximum resident set. This figure excludes aggregate pressure across workers. During the three large finite reductions two workers at a time were briefly paused in two intervals of about 47 and 45 seconds to relieve heavy system paging. All work resumed in the same processes with unchanged flags and inputs. Choose one or two workers on a similar laptop. The objects and logs occupied 596 MiB, Lake 7.2 GiB and the toolchain 2.8 GiB.

After checking that the archive and Lean tree were identical, the checkout advanced to `8da9035` for the downstream checks. The 48 reports matched the requested names and contained only the three standard axioms. [Statements and KernelJoin](../evidence/macos-reports.log#L144-L160) passed together in 40.50 s. The complete two-group replay and census were performed on Linux. On the Mac the additional checks below used the independently built objects.

The [combined diagnostic and axiom output](../evidence/macos-reports.log) includes all nonempty compiler logs, grouped by module with trailing whitespace trimmed. Nine warnings appeared. [AtlasCoulombBound](../lean/proof/AtlasCoulombBound.lean#L1) imports a deprecated module accepted by the pinned version. Four upstream files generated eight [unused tactic warnings](../evidence/macos-reports.log#L79-L109). All compiled without source edits.

**Goel compatibility and reachability.** All five [checks on Goel's domain](../audit/Compatibility.lean) passed in 15.53 s. A separate reference traversal took 25.54 s. It reached 82,328 declarations from the six original endpoints and `Thomson.ground_nonempty`, with no unsafe or partial declarations and only the three standard axioms. It found the profile, atlas and collar input and neither of the two implications assuming a qualitative sphere theorem. This also checks that the partial helpers excluded by the census are outside the reachable proof terms.

## External type checking

**Nanoda 0.4.19 accepted 83,284 declarations with no errors.** The [full output](../evidence/nanoda-macos.log) includes the five compatibility checks, reference walk, export metadata, names, printed types and final status. The [driver and configuration at 84556eb](https://github.com/nicholasoxford/thomson-defect-rates/tree/84556eb226bde25fd842e96edac2f515bf455a28) used the same Mac objects as above. See [how to rerun it](verification.md#4-cross-check-with-the-upstream-types-and-a-second-checker).

* The seven roots were `Thomson.ground_nonempty` and all six theorems in `Thomson.Email.Verified`. Lean4export 3.1.0 took 66.12 s to produce 754,450,309 bytes, SHA-256 `18414debdaf4e5b571f624c01a490e2a23ad2bfad23a41c982fb9366891a18c8`. This digest identifies the measured run. The temporary export is regenerated by the script.
* Nanoda took **1,245.46 s** (20 min 45.46 s). The full additional command, including compatibility, traversal and export, took 1,356.67 s with maximum resident set 6,284,591,104 bytes as reported by macOS `time -l`. Exit status was 0.
* The [printed types](../evidence/nanoda-macos.log#L25-L113) omit proof bodies by design. An underscore in this diagnostic output is a display convention. Nanoda checked the exported terms and the driver required all seven names in the output. Only the [three permitted axioms](../evidence/nanoda-macos.log#L115-L122) were reported.
* This is a separate checker for the exported dependency closure. Its count includes library and associated declarations. It has a different scope from the direct reference walk and the project-only census. The result depends on faithful export and correct identification of the propositions. It supplies no human review of that identification.

## Palomar mechanical preflight

[GitHub Actions run 52223425044](https://github.com/nicholasoxford/thomson-defect-rates/actions/runs/52223425044) passed on 28 December 2026 UTC in **1 h 33 min 58 s** from queue to completion. This was a mechanical test of the [module port at ba31804](https://github.com/nicholasoxford/thomson-defect-rates/tree/ba318041de7b55eaab9882d5a373911e37a0c667) using the [pinned Palomar workflow](https://github.com/nicholasoxford/thomson-defect-rates/blob/ba318041de7b55eaab9882d5a373911e37a0c667/.github/workflows/palomar.yml). It establishes neither registry acceptance nor independent mathematical review.

**What was compared.** The [six statements](https://github.com/nicholasoxford/thomson-defect-rates/blob/ba318041de7b55eaab9882d5a373911e37a0c667/Challenge.lean#L134) have fully specified definitions. Only their proofs are omitted in this standalone file, with six explicit `sorry` markers. The [solution](https://github.com/nicholasoxford/thomson-defect-rates/blob/ba318041de7b55eaab9882d5a373911e37a0c667/Solution.lean) does not import it. The solution uses a separately compiled [copy of the definitions](https://github.com/nicholasoxford/thomson-defect-rates/blob/ba318041de7b55eaab9882d5a373911e37a0c667/RegistryDefinitions.lean) and applies the [six released theorems](https://github.com/nicholasoxford/thomson-defect-rates/blob/ba318041de7b55eaab9882d5a373911e37a0c667/Verified.lean) directly. This requires definitional equality. The arrangement keeps compiler-generated names for auxiliary numeral proofs consistent across the two exports. There are no definition holes. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

**Source comparison.** The [port check](https://github.com/nicholasoxford/thomson-defect-rates/blob/ba318041de7b55eaab9882d5a373911e37a0c667/scripts/check_port.py) matched all 732 proof modules to the digest-pinned archive. Of these, 234 match byte for byte and 498 have module header, visibility or import changes. It also matched the six proved declarations verbatim to [the released client](https://github.com/nicholasoxford/thomson-defect-rates/blob/v1.0.0/audit/Statements.lean). The [branch instructions](https://github.com/nicholasoxford/thomson-defect-rates/blob/ba318041de7b55eaab9882d5a373911e37a0c667/README.md#reproduce) give the commands to repeat both checks.

| Phase | Elapsed seconds | Peak memory (GiB) |
| --- | ---: | ---: |
| Build solution | 1,843.312 | 9.48 |
| Export solution | 63.115 | 5.80 |
| Compare statements and run the Lean kernel | 2,109.550 | 3.85 |
| con-ron | 599.718 | 3.75 |
| NanoDa | 763.482 | 8.77 |

These are selected phases from the `palomar-standard-v1` report. They exclude setup and workflow overhead. The Lean kernel accepted the solution. con-ron accepted 80,888 declarations on its first attempt and NanoDa also accepted the export. The seven-root Apple silicon check above used a different set of entry points. Declaration counts from the two exports should be read separately.

The Actions artifact `mechanical-report-preflight001` contains `mechanical-report.json` with SHA-256 `5e3f0abea93fbec3df8fe91ef5596719e2dd2c46526b4bed2813143a0dd30f6e`. GitHub limits artifact retention. Repeating the workflow creates a new report with its own timestamps and digest.

## Evidence supplied in the ZIP

The [archived logs](../lean/checks/) report 21,727 distinct safe names, 85 repetitions and 14 compiler-generated partial recursion helpers. The replayed profile and upper groups report 18,877 and 8,556 declarations respectively. The 316 shared modules make the counts nonadditive. The log labelled `aggregate.log` describes the 552-module profile group. It does not document a single clean build of the whole archive. The [historical README](../lean/README.md) explicitly identifies that limitation.

The package [lists six final axiom reports](../lean/checks/ThomsonConclusion.log). Those reports and the prior incremental builds are historical evidence. For assessment, use the fresh measurements above and inspect [what the types assert](audit.md).
