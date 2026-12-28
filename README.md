# Defect rates and the Coulomb energy remainder on the sphere

**[Nicholas Oxford](https://orcid.org/0009-0002-1234-468X)** · [Hexagon preprint](https://hexagonmath.org/2612.10339v1) · Lean 4.35.0 · [Version 1.0.0](https://github.com/nicholasoxford/thomson-defect-rates/releases/tag/v1.0.0) · [DOI 10.5281/zenodo.25703556](https://doi.org/10.5281/zenodo.25703556) · Independent mathematical review invited

How many points in a minimum-energy configuration of $N$ charges on the unit sphere fail to have a regular hexagonal neighborhood? The answer depends on how much error is allowed. This project studies the **Coulomb case** of [Dave Goel's Open Question 7.1, version 3](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/paper/spherical_crystallization_v3.tex#L718-L720).

**Verification.** A [clean Linux build and kernel replay](https://github.com/nicholasoxford/thomson-defect-rates/actions/runs/52053487245) passed in 58 minutes at [8da9035](https://github.com/nicholasoxford/thomson-defect-rates/tree/8da903519abf687926802f7ecd14e0c6292cb88b). All 732 modules compiled. All 48 proof reports and 14 downstream reports use only Lean's three standard axioms. A second build on Apple silicon reproduced the reports. [Nanoda](evidence/nanoda-macos.log#L115-L124) accepted 83,284 exported declarations covering all six endpoints and the existence theorem. See the [measurements and limitations](docs/reproduction.md) and [Linux transcript](evidence/linux-8da9035.log).

**Statement comparison.** On a [separate module port](docs/reproduction.md#palomar-mechanical-preflight), Lean checked all six results against a standalone specification. The Lean kernel, con-ron and NanoDa accepted the exported solution. The [original statements](audit/Statements.lean) and archive are unchanged.

**Research status.** Independent mathematical review is invited. No priority claim is made. OpenAI's ChatGPT contributed extensively to developing the mathematics, finding proof strategies, writing Lean proofs and checking them. Codex prepared this repository and its additional audit tools.

[Four-page note (PDF)](paper/defect-rates.pdf) · [Mathematical guide](docs/mathematics.md) · [Claim audit](docs/audit.md) · [Verification results](docs/reproduction.md) · [Open questions](docs/open-questions.md) · [Attribution](docs/sources.md)

## Read the statements first

The [six final declarations](lean/proof/ThomsonConclusion.lean) start with `Thomson.Email.Verified.all_rates`. The [standalone statement checks](audit/Statements.lean) expose the exact quantifiers and the common-neighbor condition. For a version in Goel's own types, start with [the exceptional-set criterion and its two consequences](audit/Compatibility.lean#L50-L79). All bounds below concern **every global minimizer**, eventually in $N$.

| Question | Statement in the sources | Declaration |
| --- | --- | --- |
| Small fixed relative tolerance $\eta>0$ | The number of failures has order $\sqrt N$. Both the constant and starting size can depend on $\eta$. | [fixed_tolerance](lean/proof/ThomsonConclusion.lean#L29-L34), [simultaneous_test](lean/proof/ThomsonConclusion.lean#L46-L51) |
| Any positive $\eta_N\to0$ | Failures divided by $\sqrt N$ tend to infinity. No monotonicity or rate is required. | [vanishing_tolerance](lean/proof/ThomsonConclusion.lean#L36-L44) |
| How slowly can the excess grow? | For each sequence of minimizers a Goel witness with eventual allowance $b_N$ exists exactly when $b_N/\sqrt N\to\infty$. | [shared_budget](audit/Statements.lean#L57), projected from [all_rates](lean/proof/ThomsonConclusion.lean#L16-L17) |
| Minimum ordered energy $U_N$ | $cN\le U_N-N^2+C_\triangle N^{3/2}\le CN$ for some positive $c,C$. | [minimum_energy](lean/proof/ThomsonConclusion.lean#L18-L27), [coefficient](lean/proof/TriangleTheta.lean#L19-L22) |

[Goel's definition](lean/proof/SphericalCrystallization/Defs.lean#L305-L322) requires one list of six neighbors that works for both chordal and intrinsic distances. The formalization also studies two separate tests with explicit tangent-plane cyclic order. Their counts need not be identified. The bounds do not settle the logarithmic case, the number of vertices of degree other than six in arbitrary hull triangulations, or a limiting third energy coefficient.

## Reproduce

See the [complete verification instructions](docs/verification.md) for prerequisites, disk usage and the original serial verifier. With Git, Python 3.10+, Bash and [elan](https://github.com/leanprover/elan) available, start in a clean clone.

```sh
python3 scripts/integrity.py     # Source files and graph only
JOBS=2 bash scripts/verify.sh   # Full build, axiom checks, replay and statement checks
# Optional, after the full build. Check Goel's types and run Nanoda.
(cd lean && LEAN_NUM_THREADS=1 lake env python3 ../scripts/crosscheck.py)
```

The [archive](archive/) contains the exact original files. [lean/](lean/) expands the ZIP without changes and adds the Lake lockfile. The original README and logs describe the state at capture, including earlier provisional language. The two workflows distinguish [source integrity](https://github.com/nicholasoxford/thomson-defect-rates/actions/workflows/check.yml) from [full Lean verification](https://github.com/nicholasoxford/thomson-defect-rates/actions/workflows/lean.yml).

The 227 files from Goel v3 include adapted OpenAI triangular-lattice certificate sources. See the retained [license](lean/Upstream-LICENSE), [Apache 2.0 text](lean/Upstream-LICENSE-APACHE) and [notice](lean/Upstream-NOTICE). Oxford’s code and repository documentation are licensed under [Apache 2.0](LICENSE). The [paper](paper/LICENSE.md) is licensed under CC BY 4.0. See [NOTICE](NOTICE) and cite the version or commit using [CITATION.cff](CITATION.cff).
