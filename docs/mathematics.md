# Defect rates for Coulomb minimizers on the unit sphere

Nicholas Oxford · Mathematical guide to the Lean development · [Attribution](sources.md)

This guide states the results in ordinary mathematical language and derives the rates from three estimates. It identifies where to examine the proofs of those estimates. It is a reading guide to a formal proof, with no claim of independent peer review.

## Configurations and the three counts

For $N\ge1$, take $N$ distinct points $x_i$ on $S^2\subset\mathbb R^3$ minimizing

$$
U(x)=\sum_{i\ne j}\frac{1}{\|x_i-x_j\|}.
$$

Both orders count. Write $U_N$ for the minimum, $h=N^{-1/2}$ and $\sigma=\sqrt{8\pi/\sqrt3}\,h$. A triangular lattice at this spacing has area $4\pi/N$ per site. [Coulomb](../lean/proof/Coulomb.lean) quantifies over every feasible competitor. [Existence](../lean/proof/Existence.lean#L103-L117) gives minimizers for every size.

Fix a site $i$ and a relative tolerance $\eta>0$. In a metric $d$ require exactly six **other** points in the **closed** ball of radius $11\sigma/10$. For an enumeration $j_0,\ldots,j_5$ of them, the six distances $d(x_i,x_{j_k})$ and the six distances $d(x_{j_k},x_{j_{k+1}})$ must all lie in $[(1-\eta)\sigma,(1+\eta)\sigma]$, with indices taken modulo six.

| Failure count | Additional requirements | Lean definition |
| --- | --- | --- |
| $K_c$ | Chord distance and cyclic angular order in a tangent frame | [Hexagon and K](../lean/proof/Hexagon.lean#L20-L72) |
| $K_a$ | Great-circle distance $2\arcsin(\|p-q\|/2)$ and cyclic angular order | [Geodesic and geodesicCount](../lean/proof/EmailMetrics.lean#L14-L21), [arc](../lean/proof/Arc.lean#L17) |
| $K_G$ | A single enumeration must work for both chord distance and Goel's intrinsic path distance. Adjacency is in the enumeration. There is no additional angular-order clause. | [both](../lean/proof/DualTest.lean#L24-L36), [exceptionsFor](../lean/proof/GoelExact.lean#L14-L15), [Goel v3](../lean/proof/SphericalCrystallization/Defs.lean#L305-L322) |

In $K_G$ the existential quantifier for the enumeration precedes the quantifier over metrics. Even a union of failure sets for separate tests can miss an incompatibility of witnesses. Taking the maximum of two cardinalities loses more information. The argument bounds $K_G$ directly.

## Statements and interpretation

**Fixed tolerance.** For each of these counts there is $\tau>0$ such that for every fixed $0<\eta\le\tau$ there are $B_\eta$ and $N_\eta$ for which, for every $N\ge N_\eta$ and every minimizer,

$$
\sqrt N < K(x,\eta)\le B_\eta\sqrt N.
$$

The lower constant 1 is obtained by restricting to sufficiently small tolerances. It has no claim to optimality. There is no assertion for a chosen numerical tolerance at a given $N$.

**Shrinking tolerance.** For every positive sequence $\eta_N\to0$ and every real $M$, eventually every minimizer satisfies $K(x,\eta_N)>M\sqrt N$ for all three counts. The tolerance can oscillate. The threshold may depend on the sequence and $M$. This result alone does not say that every shrinking schedule gives $o(N)$ failures.

**Which exceptional sets are possible?** Fix any sequence of minimizers. Call a real allowance $b_N$ admissible if there exist $\varepsilon_N\to0$ and sets $E_N$ such that $|E_N|/N\to0$, every site outside $E_N$ has the shared witness at $\varepsilon_N$, and $|E_N|\le b_N$ eventually. Then

$$
b\text{ is admissible}\quad\Longleftrightarrow\quad
\lim_{N\to\infty}\frac{b_N}{\sqrt N}=+\infty .
$$

See [the explicit projection](../audit/Statements.lean#L57-L75). The witness uses Goel's real tolerances without adding a positivity restriction. Applying necessity to the actual cardinalities of any witness rules out even an infinite subsequence with bounded ratio. An allowance of $10^6\sqrt N$ fails. An allowance of $\sqrt N\log\log N$ eventually works, with arbitrary choices of its first few values. This does not prescribe the tolerance to use for a particular finite population.

For $K_c,K_a$, [Schedule](../lean/proof/GoelEmail.lean#L14-L22) gives one positive nonincreasing sequence tending to zero **for all minimizers** whenever $b_N/\sqrt N\to\infty$. The larger cyclic count eventually fits the allowance and its fraction tends to zero uniformly. The shared-witness equivalence and this common schedule have different quantifiers.

[Goel's equation (1.2)](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/paper/spherical_crystallization_v3.tex#L128-L139) requires uniform asymptotically vanishing errors. [Question 7.1](https://github.com/david44hello/paper_spherical-crystallization/blob/b2aed0b90d99f62d61a4859663d0321983a40e01/paper/spherical_crystallization_v3.tex#L718-L720) does not choose a numerical tolerance. Under that uniform reading the Coulomb answer is negative for an $O(\sqrt N)$ exceptional set. For small fixed tolerances the answer is affirmative. The logarithmic interaction remains outside these statements.

**Ordered energy.** Let $Q(a,b)=a^2+ab+b^2$ and define

$$
\theta(t)=\sum_{(a,b)\in\mathbb Z^2\setminus\{(0,0)\}}
  \exp\left(-\frac{2\pi t}{\sqrt3}Q(a,b)\right),\qquad
C_\triangle=\frac{2-\int_1^\infty\theta(t)t^{-1/2}\,dt}{\sqrt\pi}.
$$

There are positive constants $c,C$ such that, eventually,

$$
cN\le R_N:=U_N-N^2+C_\triangle N^{3/2}\le CN .
$$

In [TriangleTheta](../lean/proof/TriangleTheta.lean) the zero vector contributes zero. The squared-length factor $2/\sqrt3$ normalizes the cell area to one. Summability, integrability and $1<C_\triangle<2/\sqrt\pi$ are separate lemmas. The series and integral therefore have mathematical content despite Lean's conventions for divergent sums and nonintegrable functions. Switching to unordered energy divides the entire expansion and the bounds by two. No limit for $R_N/N$ is identified.

## Why these estimates suffice

For a center $i$ let $e_i$ be the infimum of nonnegative relative tolerances for which at least six other points are within the upper chord radius and no other point lies below the lower radius, capped at $10^{-5}$. This weaker radial test allows ties. Define

$$
S_t=\sum_i\min(e_i,t)^2,\quad D_t=\#\{i:e_i>t\},\quad
\delta=1/200000 .
$$

[Radial errors](../lean/proof/Cumulative.lean), [capped sums](../lean/proof/StrainCounts.lean#L22-L24) and [the bridge to the cyclic test](../lean/proof/StrainHex.lean) make these definitions precise. In particular $t^2D_t\le S_t$.

1. **Energy penalty.** The Gaussian profile and transfer give $S_\delta\le D(1+hR_N)$ with $D>0$ eventually, uniformly over minimizers. [AtomicImportedProof](../lean/proof/AtomicImportedProof.lean#L94-L147) assembles the interpolant and envelope. [AtomicLower](../lean/proof/AtomicLower.lean#L12-L17) uses the Abel transfer. The weaker standalone lower bound for all feasible configurations would not suffice.
2. **Geometric obstruction.** For every fixed $M\ge1$, constants $\kappa,\tau>0$ can be chosen so that for small fixed $0<t\le\tau$ and sufficiently large $N$, if $D_t\le M/h$ then $\kappa\le h t^2 S_t$. See [the circle period](../lean/proof/GoelCollar.lean#L15-L25), [its construction](../lean/proof/GeoAssemble.lean#L39-L60) and [the scalar consequence](../lean/proof/StrainBridge.lean#L45-L64). At each eligible scale one field works for all qualifying circles. The integer in the period may vary by circle.
3. **Competitor.** [AtlasGlobeFinish](../lean/proof/AtlasGlobeFinish.lean#L87-L102) constructs a feasible competitor for every sufficiently large $N$ with remainder at most $GN$. Minimality transfers that inequality to $R_N$. The construction uses cylindrical area coordinates and centered lattice parallelograms. The weighted cost of cuts matters, including their depths. See [cells](../lean/proof/AtlasGlobeArea.lean), [cuts](../lean/proof/AtlasCuts.lean) and [local matching](../lean/proof/AtlasGlobeMatch.lean).

Take $M=1$ and fix $0<t\le\min(\tau,\delta)$. When $D_t>1/h$, $hS_\delta>t^2$. Otherwise the obstruction gives $hS_\delta\ge\kappa/t^2$. Hence $hS_\delta\ge a>0$ in either case. Combining with the penalty and $h^2=1/N$ gives $a\le D(h+R_N/N)$, which yields a positive linear lower bound once $h$ is small. This direction needs no competitor.

Conversely, the competitor and penalty give $hS_\delta\le D(h+G)$, bounded by some $B$. For any fixed $M\ge1$ choose $t$ so small that $Bt^2<\kappa(M)$. The obstruction now forces $D_t>M/h$. A smaller tolerance only increases the radial failure count. This order of choices is why one can let the tolerance tend to zero without requiring a rate.

For the fixed upper bound, [hex_compare](../lean/proof/StrainHex.lean#L123) gives $K_c(\eta)\le7D_{\eta/256}$ eventually, for sufficiently small fixed $\eta$. The tail bound gives $hK_c(\eta)\le7\cdot256^2B/\eta^2$. The starting size here depends on $\eta$. [EmailMetrics](../lean/proof/EmailMetrics.lean) and [GoelCounts](../lean/proof/GoelCounts.lean) transfer the bounds. The chord-to-intrinsic comparison allows a tolerance increment $8\sigma^2$ which tends to zero. At fixed $\eta$ one can start with $\eta/2$. For shrinking tolerances the lower bound uses the weaker radial condition directly or enlarges the tolerance by a vanishing error.

Finally, the [diagonal choice](../lean/proof/Budget.lean#L87-L120) holds successive fixed tolerances long enough for both the allowance and the fractional bound to apply. This yields a slowly shrinking schedule without interchanging the limits in $N$ and $\eta$.

[Claim audit](audit.md) · [Reproduction](verification.md) · [Open questions](open-questions.md)
