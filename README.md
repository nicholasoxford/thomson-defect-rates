# Defect rates and the Coulomb energy remainder on the sphere

**Nicholas Oxford** · Palomar submission branch · Lean 4.35.0

[Paper](https://github.com/nicholasoxford/thomson-defect-rates/releases/download/v1.0.0/defect-rates.pdf) · [Original release](https://doi.org/10.5281/zenodo.25703556) · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Original statements and proofs](Verified.lean) · [Metadata](formalization.yaml)

This branch contains the complete development. It addresses the Coulomb case of Dave Goel's Open Question 7.1. First read the definitions in `Challenge.lean`. Its six deliberate `sorry` lines mark the statements submitted for comparison. All definitions there have explicit values. `Solution.lean` applies the six theorems in [Verified.lean](Verified.lean) directly. They have the original names in `Thomson.Audit` and import `ThomsonConclusion`. Neither the Solution nor any proof module imports the Challenge. Compile the Challenge and Solution separately.

The [registry definitions](RegistryDefinitions.lean) reproduce the mathematical definitions from the Challenge in a separate compilation unit. They live in `DefectRates` so they can coexist with the original definitions. Lean can give auxiliary proofs for numerals different names when compiling many files instead of one. Comparator checks those names as well. The matching definition blocks give Comparator the same single-file presentation on each side. Lean accepts each released proof at the new type by definitional equality. No equivalence theorem or additional hypothesis intervenes.

## The six statements in `DefectRates.Thomson.Audit`

* `minimizers_exist` proves existence at every size. A competitor is an injective family of unit vectors in three-space. In the double sum every off-diagonal pair appears in both orders. The diagonal adds zero.
* `fixed` counts failures of the cyclic chord and arc tests separately. At each sufficiently small fixed positive tolerance both counts exceed √N and are at most a tolerance-dependent multiple of √N, eventually for every global minimizer.
* `fixed_shared` gives these bounds when a single ordered set of neighbors must work in both metrics, using Goel's path metric and no separate angular-order assumption.
* `shrinking` makes all three ratios to √N diverge for every positive tolerance sequence tending to zero, uniformly over the minimizers.
* `shared_budget` characterizes the possible eventual upper bounds on the exceptional sets in Goel's definition. For each sequence of minimizers a witness exists precisely for allowances b(N) with b(N)/√N tending to infinity. The same sets occur in the size bound and the common-neighbor predicate.
* `ordered_energy` gives a positive remainder of order N after subtracting N² and adding the triangular coefficient times N to the power 3/2. The coefficient is fixed by the origin-deleted theta sum and integral in the Challenge.

The proofs leave the logarithmic case, the degree of vertices in arbitrary hull triangulations and convergence of the normalized energy remainder open. A fixed relative tolerance and a sequence tending to zero have different quantifiers.

## Reproduce

Use the pinned toolchain and manifest. With elan, Git, Python 3 and curl, run these commands from the root. Comparator additionally needs Linux with bubblewrap and user namespaces. The complete [mechanical workflow](.github/workflows/palomar.yml) applies the pinned Palomar checks, including the external kernels.

```sh
curl -fL https://raw.githubusercontent.com/nicholasoxford/thomson-defect-rates/62e71f133a844bba9600972b2fc8668a68d15626/archive/Thomson-Combined.zip -o /tmp/Thomson-Combined.zip
curl -fL https://raw.githubusercontent.com/nicholasoxford/thomson-defect-rates/62e71f133a844bba9600972b2fc8668a68d15626/audit/Statements.lean -o /tmp/Thomson-Statements.lean
python3 scripts/check_port.py /tmp/Thomson-Combined.zip /tmp/Thomson-Statements.lean
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The port check verifies the archive digest and compares every proof file byte by byte after converting the module headers, public imports and exposed public sections of 498 legacy files. Two files need explicit imports that used to be available transitively. `GeoGreenDisk` imports the chain rule, power rules and mean value theorem. `CellTileBase` imports `PolarCoord` for Mathlib’s translation-invariant volume instance on the real plane. The `ThomsonPort` library uses Lean’s `backward.privateInPublic` migration option so exposed definitions can still use their existing private helpers. Warnings remain enabled. The Challenge uses neither this option nor any project imports. The remaining 234 files already use modules.

The same script checks that all six declarations in `Verified.lean` occur verbatim in the release, each proof in `Solution.lean` applies its counterpart directly, the two definition blocks agree and the Challenge signatures and Comparator names match. This is a source comparison. The [verification record](https://github.com/nicholasoxford/thomson-defect-rates/blob/v1.0.0/docs/reproduction.md) describes the original tree. Results for this branch must be checked separately at its exact commit.

Nicholas Oxford directed the research. OpenAI's ChatGPT contributed extensively to developing the mathematics, devising arguments and writing and testing Lean proofs. OpenAI Codex prepared the additional checks, technical exposition and module conversion. This is an AI-assisted research contribution awaiting independent mathematical review. No endorsement by any cited author is implied.

The [Apache 2.0 license](LICENSE) applies to this branch. See [NOTICE](NOTICE) and the [original notice](Upstream-NOTICE) for Goel's sources and his adaptation of OpenAI's triangular certificate. The [release](https://github.com/nicholasoxford/thomson-defect-rates/releases/tag/v1.0.0) preserves the originals and credits, the companion paper under CC BY 4.0, and the original verification transcripts.
