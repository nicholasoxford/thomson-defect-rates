# Authorship, sources and dependencies

## Research and AI disclosure

**Nicholas Oxford** directed this project, selected the research questions, pursued the comparison with the Coulomb case of Goel's question and requested the formalization and adversarial checks. He is the named human author of this research package.

**OpenAI's ChatGPT had a substantial role throughout.** Its contributions included proposing and developing mathematical arguments, exploring alternatives and possible gaps, translating arguments to Lean, constructing and debugging proof files, running verification and preparing the original documentation. The use of AI extended to the substance of the research. Codex subsequently assembled the public repository, wrote the additional review tools and guides, and carried out a separate AI-assisted technical review. These activities do not constitute independent human peer review. There is no claim that OpenAI, Goel or the upstream authors endorse this work.

The original archive is a historical record. Its first-person narrative and “private” status line belong to that record. The repository contains no private correspondence or copies of the earlier manuscripts. The namespace `Thomson.Email` survives in the sources as a historical identifier.

## Primary comparison

Dave Goel, *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks*, [version 3](https://doi.org/10.5281/zenodo.25586793), 24 December 2026. See [the uniform error clause](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/paper/spherical_crystallization_v3.tex#L128-L139), [Question 7.1](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/paper/spherical_crystallization_v3.tex#L718-L720) and [the original definition](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/lean/SphericalCrystallization/Defs.lean#L305-L322). Goel's `Section 7` is a discussion in prose. The formal comparison is with his definitions and the sphere specialization of [Corollary 1.2](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/lean/SphericalCrystallization/MainTheorems.lean#L116-L126).

The reference repository separates its [claim map](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/lean/CLAIM_MAP.tsv), axiom reports and verification instructions from its paper. Here the [audit](audit.md) and [typed statements](../audit/Statements.lean) serve that reading order. Goel's comparator checks and external registrations concern his own work.

## Related results

The second term in the spherical energy expansion has a substantial history. [Brauchart, Hardin and Saff, Conjecture 3](https://arxiv.org/pdf/1202.4037#page=11) specializes at $d=2$, $s=1$ to an expansion through order $N^{3/2}$ with an $o(N^{3/2})$ remainder. [Kitamura's formalization](https://github.com/KitaKen1/riesz-energy-spheres) covers this regime, as [Goel notes](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/paper/spherical_crystallization_v3.tex#L215-L218). The result under review bounds the remainder above and below by positive multiples of $N$ using the explicit triangular integral in [TriangleTheta](../lean/proof/TriangleTheta.lean). This audit has not checked a Lean identity with Kitamura's zeta-function notation or replayed his development.

For background on defects, [Bausch et al.](https://arxiv.org/abs/cond-mat/0303289) report experiments on spherical crystals. [Calef et al.](https://arxiv.org/abs/1307.0409) study the numerical energy differences between stable and low-energy configurations and discuss nonhexagonal Voronoi cells. Their observations concern different tests and populations. None of these works is imported as an assumption. These references give context, without establishing priority.

## What is bundled

The expanded tree includes 505 project modules and the following 227 files under [SphericalCrystallization](../lean/proof/SphericalCrystallization/). All are compared to [Goel v3](https://github.com/david44hello/paper_spherical-crystallization/tree/b2aed0b90d99f62d61a4859663d0321983a40e01) at commit `b2aed0b90d99f62d61a4859663d0321983a40e01`. The same source bytes were present at the inspected main-branch commit `f641c3496b29e4790565ac9a0e60f5cd95199e4e`.

| Component | Origin and role |
| --- | --- |
| [Defs.lean](../lean/proof/SphericalCrystallization/Defs.lean) | Goel's actual configuration, energy, path distance, optimality and regularity predicates |
| [FastIntervals.lean](../lean/proof/SphericalCrystallization/FastIntervals.lean) | Goel's kernel-computable arithmetic and table macros |
| [External/Triangular](../lean/proof/SphericalCrystallization/External/Triangular/) | 225 files adapted upstream by Goel from OpenAI, *An atomic certificate for triangular-lattice universal optimality*, [source revision 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Triangular). The adaptation includes module, interval-arithmetic and table changes described in item 4 of the notice. |

The OpenAI triangular certificate and ChatGPT's project-specific mathematical work are distinct contributions. The original notes also discuss OpenAI's [DiskMaximal sources](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal) as a reference for smoothing. No DiskMaximal module is imported.

The bundled census and replay tools acknowledge their adaptation from [LeanChecker](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/LeanChecker.lean) by Kim Morrison and Sebastian Ullrich. They are outside the theorem import graph.

## Environment

* [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), pinned in [lean-toolchain](../lean/lean-toolchain), compiler revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at `56a005855ea17e0b0958f73ec801ae140b0a1679`. [lakefile.toml](../lean/lakefile.toml) pins that Git commit. [lake-manifest.json](../lean/lake-manifest.json) adds the resolved transitive pins for Batteries, Qq, Aesop, ProofWidgets, importGraph, LeanSearchClient, plausible and Cli. All nine dependency revisions agree with the inspected Goel checkout.
* [elan](https://github.com/leanprover/elan/releases/tag/v4.5.0) selects the Lean toolchain. Git, Bash and Python 3.10 or newer are used for reproduction. The project scripts require only the Python standard library.
* [Nanoda](https://github.com/ammkrn/nanoda_lib) is a separate type checker. The optional cross-check uses `leanexport` and `nanoda_bin` supplied with the pinned Lean distribution. It relies on the export identifying the intended declarations.

## Attribution and reuse

The original [upstream license](../lean/Upstream-LICENSE), [Apache 2.0 text](../lean/Upstream-LICENSE-APACHE), [notice](../lean/Upstream-NOTICE), source headers and [upstream digests](../lean/Upstream-SHA256.txt) are preserved. Paths in the upstream notice refer to Goel's distribution, which includes additional material outside this subset. Goel's manuscript and figures have separate terms and are linked here. Nicholas Oxford’s code, verification scripts and documentation are licensed under [Apache 2.0](../LICENSE). The [paper and TeX source](../paper/LICENSE.md) are available under CC BY 4.0. See [NOTICE](../NOTICE). All upstream components retain their licenses.

## How to cite this release

**Paper.** [Nicholas Oxford](https://orcid.org/0009-0002-1234-468X) (2026). *Defect rates and the Coulomb energy remainder on the sphere*. Hexagon preprint [hexagon:2612.10339v1](https://hexagonmath.org/2612.10339v1). [PDF](https://hexagonmath.org/pdf/2612.10339v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.10339v1).

The [Hexagon source ZIP](https://hexagonmath.org/src/2612.10339v1) contains `main.tex`, byte-identical to [the release source](https://github.com/nicholasoxford/thomson-defect-rates/blob/v1.0.0/paper/defect-rates.tex). Hexagon compiled its own PDF and added the preprint identifier. The public record discloses that AI generated most of the text and a human checked and understood some parts.

**Lean formalization and verification archive.** Nicholas Oxford (2026). *Defect rates and the Coulomb energy remainder on the sphere* (Version 1.0.0) [Computer software]. Zenodo. [https://doi.org/10.5281/zenodo.25703556](https://doi.org/10.5281/zenodo.25703556)

This version corresponds to [commit 62e71f1](https://github.com/nicholasoxford/thomson-defect-rates/tree/62e71f133a844bba9600972b2fc8668a68d15626) and the [GitHub release](https://github.com/nicholasoxford/thomson-defect-rates/releases/tag/v1.0.0). The [all-versions DOI](https://doi.org/10.5281/zenodo.25703555) identifies the project across versions. The version DOI was assigned after the snapshot was frozen and appears in the [current citation metadata](../CITATION.cff). Goel’s DOI above is for his separate work.
