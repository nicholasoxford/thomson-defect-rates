# What the formal statements cover

The release target is a reviewable Lean formalization of three asymptotic assertions about **global Coulomb minimizers**. The source package contains several stages of the argument. Historical comments sometimes still describe inputs as open. Start at [ThomsonConclusion](../lean/proof/ThomsonConclusion.lean), read the types, then check the dependencies. [Verification results](reproduction.md) distinguish the archived logs from subsequent runs.

## Claim-by-claim audit

| Mathematical claim | Where to inspect it | Scope or possible misreading |
| --- | --- | --- |
| Fixed tolerances give order $\sqrt N$ | [fixed_tolerance](../lean/proof/ThomsonConclusion.lean#L29-L34) and [simultaneous_test](../lean/proof/ThomsonConclusion.lean#L46-L51) | Every sufficiently small **positive** fixed relative tolerance. The threshold and upper constant may deteriorate as tolerance decreases. |
| For shrinking tolerances the ratio to $\sqrt N$ diverges | [vanishing_tolerance](../lean/proof/ThomsonConclusion.lean#L36-L44) | Every positive null sequence, uniformly over all minimizers. Divergence alone supplies no vanishing-fraction guarantee for a prescribed sequence. |
| Two-sided positive linear order for the remainder | [minimum_energy](../lean/proof/ThomsonConclusion.lean#L19-L27) | Both orders of each pair. Strict positivity of $c,C$ is explicit. The displayed type does not separately assert $c\le C$, which follows by existence at a large positive size. |
| An arbitrarily slowly diverging factor over $\sqrt N$ suffices | [schedule](../lean/proof/ThomsonConclusion.lean#L53), [Schedule](../lean/proof/GoelEmail.lean#L16-L22) | One positive nonincreasing tolerance schedule gives both cyclic upper bounds for all minimizers and a uniformly vanishing fraction. |
| Goel's uniform shared witness fits $b_N$ iff $b_N/\sqrt N\to\infty$ | [SimultaneousRates, fourth component](../lean/proof/GoelCounts.lean#L86-L101) and [shared_budget](../audit/Statements.lean#L57-L75) | Per sequence of minimizers. The exceptional sets in the budget must be the same ones appearing in the witness. |
| Square-root count of vertices of non-six degree in arbitrary convex-hull triangulations | No corresponding endpoint | This requires a separate proof. Six neighbors can have distorted lengths. Metric defects and combinatorial degree count different phenomena. |

The first three rows match the three proposed claims. The broad phrase “any tolerance tending to zero” is made precise by positivity in the shrinking-count theorem. The witness criterion separately handles Goel's real error sequence. No assertion here resolves all of Section 7.

## Check the interfaces

1. **Domain and energy.** [Coulomb](../lean/proof/Coulomb.lean#L9-L25) uses an injective labelled map on the unit sphere in real Euclidean three-space. The diagonal contributes zero because Lean sets $0^{-1}=0$. Injectivity rules out off-diagonal collisions. [energy_one](../lean/proof/GoelLink.lean#L20-L26) identifies the double sum with Goel's ordered Riesz energy at exponent one. [optimal_sequence](../lean/proof/GoelLink.lean#L28-L35) constructs his positive-exponent branch. His full [IsOptimalSequence](../lean/proof/SphericalCrystallization/Defs.lean#L344-L352) also accepts other optimization problems. Inferring the Coulomb results from that disjunction alone would be invalid.
2. **Nonempty minimizer type.** A universal statement over an empty subtype would prove nothing. [ground_nonempty](../lean/proof/Existence.lean#L103-L117) starts with a feasible point set $z$ and $E=U(z)+1$. Competitors of energy at most $E$ have all distinct pairs at distance at least $1/E$. The energy attains a minimum on this compact separated set, and higher-energy competitors cannot improve it. This works also at $N=0,1$. The asymptotic filter is `atTop` on the natural numbers.
3. **Other quantifiers.** The fixed threshold is strictly positive. The allowance criterion is an equivalence for every real sequence $b$. Positive null sequences exist, for instance $1/(N+1)$. For an allowance such as $N$, the criterion gives genuine witnesses. A schedule may exempt all points for finitely many small sizes, but the vanishing fraction rules this out eventually. [failedSites_subset_iff](../lean/proof/Order.lean#L19-L35) verifies exactly which failures must be exempted.
4. **Witness identity.** [Goel's original predicate](../lean/proof/SphericalCrystallization/Defs.lean#L310-L322) and the existence of [Witness](../lean/proof/GoelWitness.lean#L10-L19) agree by `Iff.rfl`. [spacing_eq](../lean/proof/DualTest.lean#L16-L20) gives the normalization. [GoelDistance](../lean/proof/GoelDistance.lean) bounds the path metric below by chord and above by arc, sufficient for [the transfer](../lean/proof/GoelBoth.lean). No assumption that passing separately gives the same six labels enters this step.
5. **Normalization.** [TriangleTheta](../lean/proof/TriangleTheta.lean) proves summability for $t>0$, integrability from 1 to infinity and a strictly positive coefficient. A floating-point cross-check of the formula gives about $1.10610258671519$ for the ordered convention. The formal proof uses the integral. [Reproduce the numerical check](../scripts/coefficient.py).

## Starting with Goel's own types

A reader can start with [Compatibility.lean](../audit/Compatibility.lean). Its input is a sequence of Goel configurations that minimize his `rieszEnergy 1` among **all** configurations for each $N\ge 2$, exactly the Coulomb specialization. At $N=0,1$ the ordered energy is zero for every configuration. Hence the use of `Ground n` for all $n$ imposes no missing small-size assumption.

For this input, [goel_coulomb_budget](../audit/Compatibility.lean#L53-L58) characterizes all eventual allowances. Setting $b_N=|E_N|$ for any one witness gives [goel_coulomb_growth](../audit/Compatibility.lean#L61-L67). Conversely, $b_N=N$ satisfies the criterion since $N/\sqrt N=\sqrt N$. The resulting [goel_coulomb_hexagonal](../audit/Compatibility.lean#L71-L79) proves Goel's qualitative predicate itself in the Coulomb case. That predicate still requires a vanishing exceptional fraction. This rules out vacuity of the divergence statement through absence of any shared witnesses.

## Conditional results and the final proof

An axiom report alone cannot distinguish a theorem from an implication with an unproved premise. In particular, [exact_budget](../lean/proof/GoelExact.lean#L65-L75) takes geometric and cost inputs, and [Imported.rates](../lean/proof/AtomicImportedProof.lean#L145-L148) still takes charts and a collar field. The complete application is the closed [all_rates](../lean/proof/ThomsonConclusion.lean#L16-L17).

| Potential gap | Construction to inspect |
| --- | --- |
| Gaussian interpolation and inverse transfer | [profile from actual and envelope](../lean/proof/AtomicImportedProof.lean#L94-L147), [AbelSolution](../lean/proof/AbelSolution.lean), [GoelInverse](../lean/proof/GoelInverse.lean) |
| A competitor at all sufficiently large sizes | [Globe.atlas and upper](../lean/proof/AtlasGlobeFinish.lean#L87-L102). Check the exact-population completion and the bound uniform in $N$. |
| Curvature obstruction | [ShellMix.collar_input](../lean/proof/GeoAssemble.lean#L39-L60) through stretching, development and phase. Check orientation, overlap and the order of the circle and field quantifiers in [CollarInput](../lean/proof/GoelCollar.lean#L15-L25). |

The import graph is acyclic. The three construction modules have overlapping prerequisites. None imports either of the other two construction endpoints or the conclusion. There are conditional comparisons taking a `GoelSphere` argument in [GoelLink](../lean/proof/GoelLink.lean#L38-L58) and [GoelWitness](../lean/proof/GoelWitness.lean#L83-L86). The imported Goel files include definitions and the triangular certificate. His sphere crystallization theorem is absent. A separate [walk of kernel references](../audit/Dependencies.lean) from the six endpoints and the existence theorem found all three constructed inputs and neither conditional comparison. The [kernel application test](../lean/KernelJoin.lean) explicitly applies the constructed arguments without importing `ThomsonConclusion`. The kernel checks proof terms and recursion in addition to the file ordering.

## Where earlier arguments require care

* An earlier exposition of the upper bound described Lambert charts and hexagonal tiles. The final spherical construction uses cylindrical area charts and parallelograms. Earlier mesh and degree arguments cannot be treated as verified just because the asymptotic conclusions overlap.
* The geometric formalization has its own [signed planar pair estimate](../lean/proof/GeoGreenHalf.lean#L97-L122). An unsigned metric estimate would allow folding. A continuum rigidity theorem used in an informal argument is not automatically a premise here.
* The shorter argument's particular powers of the tolerance, and supplementary claims about logarithmic energy, are outside the three audited statements. The formal divergence result gives no matching sharp rate in the tolerance.
* The original README counts 45 axiom queries in four files. There are **48** in seven proof files, including one each in `GeoGreenHalf`, `GeoGreenLocal` and `GeoGreenSky`. This is a documentation discrepancy. The preserved `verify.py` already expects all 48. The README's “private” label also describes the original snapshot.

The audit inspected all source files mechanically, followed the main proof chain and compared the definitions and quantifiers in an AI-assisted review. It did not reconstruct each of the 120,790 lines of proof independently. A successful replay supplies evidence about typed propositions. It cannot decide the intended meaning of “regular,” validate an earlier manuscript wholesale, or establish priority.
