# Verification record

**Separate reproduction in progress.** The results below distinguish the preserved development evidence from new checks. A clean run requires compilation, axiom checks and replay. [Instructions](verification.md) · [Full Actions run](https://github.com/nicholasoxford/thomson-defect-rates/actions/runs/52053487245)

## Inputs

* **26 December 2026 package.** [Source snapshot 91fba6b](https://github.com/nicholasoxford/thomson-defect-rates/tree/91fba6b1a22d78c5d49171d730bf2fd478c2b1b3) preserves the two files, expanded ZIP and dependency lock. The [verification revision 8da9035](https://github.com/nicholasoxford/thomson-defect-rates/tree/8da903519abf687926802f7ecd14e0c6292cb88b) adds the parallel driver, statement checks and workflows.
* **ZIP** · `1ef15196cd711b194600fa4fd82217ff4eb88c2f04336eb50661287e2ebd202e`
* **Markdown** · `b231123b606297801edc785063bdcb2fd8352cd736df894dfb4cae83900ca0ee`
* **Source comparison.** A fresh anonymous clone matched the 771 archive members. The separate Markdown is byte-identical to the archived README. All 227 incorporated files and three upstream notices matched Goel's v3 commit. The original project contains no prebuilt objects. [Integrity run](https://github.com/nicholasoxford/thomson-defect-rates/actions/runs/52053466763)

## Fresh checks

* The import graph, internal manifests and toolchain check passed over all 732 modules. The conclusion has 731 modules in its import closure, including itself. `GeoDeepAudit` is separate. No placeholder, custom axiom or unsafe proof declaration was found in the source inspection.
* In a clean local checkout on an Apple M1 Pro with 16 GiB RAM, Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` built `Existence`. An independent traversal from `Thomson.ground_nonempty` reached 27,460 declarations, with only `propext`, `Classical.choice` and `Quot.sound` as axioms.
* Exporting this existence theorem took 22.37 s. Nanoda 0.4.19 accepted 28,054 exported declarations in 7.84 s. The export includes associated declarations, so its count need not equal a reference walk. This check alone gives no evidence about the rate inequalities.

## Evidence supplied in the ZIP

The [archived logs](../lean/checks/) report 21,727 distinct safe names, 85 repetitions and 14 compiler-generated partial recursion helpers. The replayed profile and upper groups report 18,877 and 8,556 declarations respectively. The 316 shared modules make the counts nonadditive. The log labelled `aggregate.log` describes the 552-module profile group. It does not document a single clean build of the whole archive. The [historical README](../lean/README.md) explicitly identifies that limitation.

The package [lists six final axiom reports](../lean/checks/ThomsonConclusion.log). Those reports and the prior incremental builds are historical evidence. For assessment, use the fresh measurements above and inspect [what the types assert](audit.md).
