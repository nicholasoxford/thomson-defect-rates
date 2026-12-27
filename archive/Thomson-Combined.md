# Three quantitative claims for the Thomson problem

**Private Lean 4.35.0 verification record · 26 December 2026**

Lean accepted all three claims together for minimum Coulomb configurations on the unit sphere. The proof uses the triangular constant from the manuscripts. All three original inputs are constructed. The final declaration **Thomson.Email.Verified.all_rates** has no arguments, and its dependency report contains only propext, Classical.choice and Quot.sound.

The shortest route through the package is to open **proof/ThomsonConclusion.lean**, then **checks/ThomsonConclusion.log**. The theorem **minimum_energy** gives both sides of the energy inequality. **fixed_tolerance** and **vanishing_tolerance** give the two counting statements. The remaining files explain the predicates, prove the inputs, and allow a fresh verification.

This is a machine-checked result with internal source review. It has not received independent outside mathematical review. No priority or novelty claim is made here.

## What is being checked

The question concerns ordered Coulomb energy on the unit two-sphere. In **Coulomb.lean**, a feasible configuration is an injective map from $\mathrm{Fin}\,N$ into $\mathbb R^3$ with every norm equal to one. **Ground** requires comparison with every feasible configuration of the same size. **Existence.lean** proves that this type is inhabited at every size. The sum includes both orders of a pair. Its diagonal vanishes under Lean's convention for the inverse of zero.

Let $h=N^{-1/2}$ and $\sigma_N=\sqrt{8\pi/\sqrt3}\,h$. A neighborhood passes the cyclic test if exactly six other sites lie in the closed ball of radius $1.1\sigma_N$. In cyclic order around the center, the six radial and six consecutive distances must each differ from $\sigma_N$ by at most $\eta\sigma_N$. The count of failed sites is computed separately for Euclidean chords and for great-circle distance. The respective definitions are **Hexagon.lean** and **EmailMetrics.lean**.

| Claim | Exact scope of the Lean statement |
|---|---|
| Fixed tolerance | There is $\tau>0$ such that each fixed $0<\eta\le\tau$ admits a constant $B_\eta$. Eventually every minimizer has more than $\sqrt N$ and at most $B_\eta\sqrt N$ failed sites in each metric. The threshold can depend on $\eta$. |
| Shrinking tolerance | For every sequence of positive tolerances tending to zero, and every real $M$, eventually every minimizer has more than $M\sqrt N$ failures in both metrics. There is no assumption on the speed or monotonicity of the tolerance sequence. |
| Energy | There are $0<c\le C$ such that eventually every minimizer satisfies $c N\le U-N^2+C_\triangle N\sqrt N\le C N$. This gives the order and positive sign of the remainder. It does not identify a limiting coefficient of $N$. |

For the coefficient, **TriangleTheta.lean** uses the unit-covolume triangular lattice with the origin excluded,
$$
\theta_\triangle(t)=
\sum_{(a,b)\in\mathbb Z^2\setminus\{(0,0)\}}
\exp\!\left(-\frac{2\pi t}{\sqrt3}(a^2+ab+b^2)\right),\qquad
C_\triangle=\frac{2-\int_1^\infty \theta_\triangle(t)t^{-1/2}\,dt}{\sqrt\pi}.
$$
No decimal approximation is used as the coefficient. With unordered pairs the entire energy formula must be divided by two.

### Reading the main proof

In **ThomsonConclusion.lean**, the central application is

~~~lean
theorem all_rates : SimultaneousRates ∧ Schedule :=
  Imported.rates Competitor.Cylinder.Globe.atlas DyadicGeo.ShellMix.collar_input
~~~

**Imported.rates** already supplies the interpolation profile. The second line instantiates its remaining inputs. The declarations in **Thomson.Email.Verified** extract the actual inequalities from the conjunction. The several files written during intermediate reductions still have explicit inputs. The dependency reports check for axioms, while the types of the final theorems show which hypotheses, if any, remain. Both checks matter.

1. **AtomicImportedProof.lean** supplies the profile. The Gaussian comparison gives a uniform bound on the squared local error cost by $D(1+h\,R_N)$, where $R_N=U-N^2+C_\triangle N\sqrt N$.
2. **GeoAssemble.lean** supplies the geometric obstruction. The shell estimate forces $h$ times that cost to stay above a positive constant. With $h^2=1/N$, the previous inequality forces a positive linear lower bound on $R_N$. No upper estimate is needed in this direction.
3. **AtlasGlobeFinish.lean** constructs competitors with $R_N\le G N$. By minimality, the same upper bound holds for every minimizer. This controls the scaled cost uniformly. The multiscale estimate and the cost bound together force the count conclusions.

### Relation to Goel's test and the manuscripts

**GoelLink.lean** matches ordered energy at exponent one and compares the sphere definitions. **GoelWitness.lean** checks the simultaneous witness. Goel's test uses one choice of six labels that works in both metrics. It is tracked separately from the two cyclic counts. **GoelCounts.lean** includes both the fixed and shrinking conclusions for this simultaneous failure set. Its size cannot in general be recovered by taking the maximum of the two separate counts.

For an allowance $b_N$ with $b_N/\sqrt N\to\infty$, **GoelEmail.lean** defines a common nonincreasing positive tolerance schedule tending to zero for the two cyclic counts, eventually within the allowance and uniformly $o(N)$. **GoelExact.lean** gives the admissibility criterion for the simultaneous test for each sequence of minimizers. These quantifiers differ.

The three claims in the sent email concern defective neighborhoods and the energy remainder. The separate assertion about degree in arbitrary triangulations of convex-hull faces requires its own argument. This verification does not cover that assertion, the logarithmic supplement, a classification of exact minimizers or a fixed small population. It does not establish a result for every Riesz exponent.


## How the proof uses the triangular certificate

The selected [Goel v3 sources](https://github.com/david44hello/paper_spherical-crystallization/tree/b2aed0b90d99f62d61a4859663d0321983a40e01) incorporate [OpenAI’s triangular certificate](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Triangular). The archive includes 225 files under **External/Triangular**, **FastIntervals.lean**, and Goel’s **Defs.lean**. **GoelLink.lean** compares the spherical definitions. The proof uses no imported theorem asserting a crystallization rate on the sphere.

- The upstream construction supplies the Fourier pair for $\alpha\ge1$, lattice contact, signs and Poisson summation. **large_origin** subtracts the origin explicitly to recover the zero-omitted theta series.
- **AtomicImportedMargins.lean** extracts quantitative margins from polynomial certificates before the estimates are reduced to nonnegativity. A uniform positive factor is needed only on $1\le\alpha\le2$. The Gaussian parameter is $\alpha=u^2$ on the integration range. The extension below $u=1$ uses $\max(1,u)^2$.
- The local wave, spectral and envelope modules control the real family and the complex continuation. **actual**, **envelope** and **profile** join these estimates. **AtomicLower.lean** then uses the existing Abel transfer and harmonic analysis to obtain the cost estimate.



## How the rigidity estimate preserves the exact period

Start with **proof/GeoAssemble.lean** and read the statement in **proof/GoelCollar.lean**. For each allowed count bound $M\ge1$, the proof fixes $H=128$ and $L=32$ and uniform constants before choosing $N$, a minimum configuration, its tolerance, or a scale. At every eligible scale it constructs one field $F$ satisfying the required pointwise estimates. For every center $z$ whose circle has the specified collar, the curvature average obeys the exact period condition

$$
\big|\operatorname{average}_{\theta}(F.\mathrm{curvature}_j)(z)\big|
=\big| k\pi/3 - 2\pi\cos\theta \big|,\qquad k\in\mathbb Z .
$$

The integer can vary with the circle. The field is chosen first. The construction selects an orientation on local maps after the field is fixed. The metric giving the field is unchanged by that choice.

## What the OpenAI sources contributed

I read [Approximation.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal/Approximation.lean) and [Basic.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal/Basic.lean) at commit 25d68c071b4859f800ddbe07a3d51f37830104d2. Both GitHub blobs matched the default branch at the time of the comparison. OpenAI used Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. This package stays with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. There is no dependency on OpenAI's DiskMaximal development.

| Proof examined | What transfers | Quantitative decision |
|---|---|---|
| [gradient_convolution](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal/Approximation.lean#L120-L148) | Differentiation on the kernel side followed by evaluation of a linear map inside the integral. | The gradient identity moves the derivative onto the source via a distributional identity for Haar measure. Spherical area, as a measure in three-space, fails translation invariance. We keep the derivatives on the kernel and take two derivatives. |
| [smoothVector_contDiff](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal/Approximation.lean#L219-L228) | Compact support gives differentiability of a vector-valued average. | Put the compact kernel in the **right** slot. Mathlib's right regularity lemma admits our singular source measure. A twice continuously differentiable map suffices at this stage. |
| [smoothVector_norm_le](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal/Approximation.lean#L230-L242) | The argument bounds the integral of a norm for a positive normalized Euclidean mollifier. | A global integral estimate cannot recover pointwise derivatives on moving caps or control the signed Jacobian. We retain the signed-area and pair argument. |
| [cutoff_gradient_bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal/Approximation.lean#L293-L308) | Bound a single compact profile, then rescale. | We prove dilation identities for both derivatives. The normalization contributes two powers of the inverse radius and each derivative adds one. |
| [localized_cancellation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/DiskMaximal/Basic.lean#L50-L89) | Localization of a zero-integral test removes a constant. | A single Lipschitz oscillation bound would discard the cancellation of a rigid motion. We polarize against **two** zero-integral tests, using the existing pair identity in GeoDiskMoment.lean. |

The useful technical distinction is visible in [Mathlib's convolution source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Convolution.lean). The ordinary right derivative theorem in this version requires an invariant measure. The parameterized theorem accepts an arbitrary source measure. In **GeoSourceKernel.lean** we use a constant dummy parameter, restrict the derivative to the center variable and apply the formula a second time. The right regularity theorem and the evaluation lemma also work without an invariance hypothesis. **GeoRoundKernel.lean** then pushes normalized spherical area into the ambient space. This bypasses any need to prove a weak gradient for the cap extension at its boundary.


## Quantitative content

The support radius in the Lean files is $r=\ell/2$ in the notation of the manuscript. The Euclidean chart disk has radius $4r$. With normalized spherical area $\mu$, the kernel is

$$
K_r(x)=\frac{28}{r^2}\left(1-\frac{\|x\|^2}{r^2}\right)_+^6 .
$$

**GeoBumpMass.lean** proves unit mass and mean squared chord $r^2/8$ for $0<r\le 2$. For a linear reference map $Z$, **GeoBumpReference.lean** proves that averaging on the sphere gives $(1-r^2/16)Z(p)$. The averaging center is extended by radial normalization. With unit tangent arguments $v,w$, the second test is

$$
D^2K_r(p-q)[w,v]-\langle w,v\rangle\,DK_r(p-q)[p].
$$

Dropping the second summand would invalidate the justification for second-order cancellation. **GeoZeroKernel.lean** and **GeoBumpMass.lean** prove the zero integrals with the correction included. **GeoKernelBounds.lean** and **GeoWeightedKernel.lean** give bounds $C/r^3$ and $C/r^4$ for the first and corrected second tests, uniformly for $0<r\le1$. Both vanish outside the closed chord cap. The proof keeps the source development fixed while differentiating.

**GeoGreenHalf.lean** establishes the following planar estimate for $R>0$. Let $Y$ be Lipschitz on the open disk, with integrable $\delta\ge0$ and, almost everywhere, signed determinant at least $1-\delta$ and squared speeds at most $(1+\delta)|v|^2$ in every direction. Then

$$
\iint_{B_{R/2}\times B_{R/2}}
\left|\|Y(u)-Y(v)\|^2-\|u-v\|^2\right|\,du\,dv
\le\frac{272\pi}{9}R^4\int_{B_R}\delta.
$$

The proof uses a finite-difference Green identity, a weighted variance estimate, and an integral along straight segments. It does not assume boundary smoothness, a decomposition into triangles, or injectivity. Signed orientation is essential. The fold $(x,y)\mapsto(x,|y|)$ has isometric differential almost everywhere yet shortens distances across the fold.

**GeoKernelDisk.lean** combines the two-point estimate with the actual differentiated averages. **GeoAlignedKernel.lean** supplies the disk hypotheses for aligned developments. Write $M$ for the error in the Gram matrix of the averaged map relative to the round metric, and $e$ for our local strain. For unit tangent vectors the componentwise estimate is

$$
|M(u,v)|+r\,|(\nabla_w M)(u,v)|
\le C\left(r^2+\frac{1}{r^2}\int_{\overline B(p,4r)}e\,d\mu\right).
$$

The ball on the right uses chord distance. **GeoMetricCovariant.lean** identifies the derivative along moving tangent vectors with normal velocities. **GeoKernelDensity.lean** bounds the right side by $C(1+18 B^2)\sqrt{\mathrm{aver}(g,t,a,p)}$ when $2h\le a\le1/8$, $0<r\le a\le Br$ and $h=n^{-1/2}$. This allows any fixed finite ratio $B$. Unbounded ratios would lose uniform control.


## How the fixed-radius estimates give one field

1. **Choose compatible developments.** GeoAtlasPairs provides a family of source maps with pair estimates on clean caps. The same sixth-turn motion is valid throughout the common part used for smoothing. The compatibility is independent of the averaging radius. This is needed because products between two different radii enter a single squared length.
2. **Differentiate the actual sum.** GeoMixJets and GeoMixTests differentiate the product of a spatially varying weight and a fixed-radius map. For the second derivative the proof keeps both mixed terms and the second derivative of the weight. The individual weighted kernels need not have zero derivative mass. The partition of unity gives exact zero mass after summing. This distinction rules out applying a one-scale cancellation estimate to each weighted term in isolation.
3. **Retain the derivative powers.** At an active scale $a$, set $R=a/512$. The tests are supported within $R$ and bounded by $C/R^3$ and $C/R^4$. GeoMixMoments uses these bounds and the exact masses. GeoMixRefScreen bounds the corresponding reference metric error, including its derivative multiplied by $R$, by $C R^2$. GeoMixMetric then proves the required estimate
$$
|\operatorname{coeff}-\langle u,v\rangle|+
a\,|\operatorname{change}|\le B\sqrt{\operatorname{aver}(g,t,a,p)}.
$$
   The constant is uniform in the scale, population, configuration, point, and admissible tolerance. The proof handles either kind of active scale. GeoMixSmall supplies the smallness threshold used for the polar decomposition.
4. **Check orientation and overlaps.** GeoMixPatchMetric, GeoPositiveCharts and GeoOrientShell place these maps on components with clearance from defects. Reflection supplies the positive orientation when necessary. The transition motions preserve the sixth-turn condition. GeoGlobalTensor and GeoTensorPatches identify the tensor on overlaps. A zero extension in regions without a map is allowed only where the active cutoff vanishes. The coverage proof gives a positive chart at each required point on a collar.
5. **Recover the period.** GeoFrameTensor, GeoFrameParallel and GeoStretchLocal relate this tensor to the moving frame and to the exact model along each circle. GeoAssemble invokes the earlier implications through compatible maps, stretch, development, phase and the period. This is the pointwise route. An integrated weakening of the statement and an external discrete curvature theorem are unnecessary for this implication.

**Scope.** CleanAtlas in the geometry proof concerns developments of the minimum configuration. The separate Atlas in the energy proof requires a construction of competing points. No spherical competitor is assumed in either of the two geometric endpoints or fast_tolerance. They do not on their own supply an upper bound on the energy. This archive is independent of the large Gaussian interpolation certificate.


## How the spherical competitor meets the sharp upper bound

**Endpoint.** The theorem **Thomson.Competitor.Cylinder.Globe.upper** constructs a feasible configuration for every sufficiently large integer $N$ with
$$
U \le N^2-C_\triangle N\sqrt{N}+G N .
$$
One constant $G$ is fixed before $N$. The more detailed results **cut_charts** and **atlas** supply the intermediate interfaces without free parameters. All three are in **AtlasGlobeFinish.lean**. No choice of a subsequence of sizes is involved.

**Geometry and cells.** The formal proof uses cylindrical area coordinates, compatible local inverse maps and centered triangular-lattice parallelograms. The description based on Lambert charts and hexagons in the longer manuscript needs revision to match this implementation. AtlasGlobeMesh fixes finitely many roots before $N$. Write $R=\sqrt{N}/(2\sqrt\pi)$ so the scaled sphere has area $N$. Refinement uses a side length $s$ with $1/R\le s^4<16/R$. AtlasGlobeArea proves the exact law of a retained cell. Its scaled mass is one. AtlasGlobeOverlap and AtlasGlobeTiles give finite sampling, disjointness up to null sets and coverage away from the cuts. These arguments use the closed tile for coverage and an open representative for the measure calculation.

**Why the cuts are affordable.** The important estimate is the integral of the inverse square of the effective depth, with a unit floor. The raw sum of seam lengths need not be $O(R)$. At level $k$ a seam length allowance of order $R\,2^k$ comes with a depth offset of order $4^k$. Exceptional tips are separately counted. AtlasWireCuts, AtlasCuts, AtlasScales and AtlasArea combine these estimates to give a uniform $O(R)$ bound on the weighted integral in scaled area. A proof using an unweighted length bound would require additional justification.

**Comparison in the interior.** AtlasGlobePaths constructs the determinant-one metric and proves that its squared strain and the norm of the second derivative of the scaled map have upper bounds proportional to $d^{-2}$ at depth $d$. AtlasGlobeMatch recovers a single injective label map through planar radius $d/131072$ and gives the same spherical map on moving tiles. The disk estimates use a lift defined on the larger radius $d/65536$.

For nearby points let $r$ be their scaled chord distance and $s'$ the distance for the derivative at the central site. AtlasDiskTaylor and AtlasDiskChord give
$$
|r-s'|\le \frac{L^2}{d^2}\min(r,s').
$$
This still holds when both vanish. For nonzero distances it bounds the error of the inverse-distance kernel without losing a further inverse power near contact. The zero case agrees with Lean's convention at the omitted diagonal. AtlasDiskVelocity gives the center offset and both path derivative estimates on the prescribed intervals. Matching through radius three supplies the open margin for differentiating beyond the closed radius-two tile bound.

**Boundary and completion.** The constants are chosen independently of the population. When $d\le 2M$, only the separation guard with scaled lower bound $1/10000$ is used. At larger depths the argument supplies the full window with matching divisor $10^9$. The signed error per row is bounded by a constant times $d^{-2}$. Missing points are filled to the exact population using the residual measure. The completion argument also treats the case of no missing sites.

**Normalization.** With the origin omitted from the theta sum, the neutral triangular row is $2\int_1^\infty \theta_\triangle(t)t^{-1/2}\,dt-4=-2\sqrt{\pi}C_\triangle$. Scaling the $N$ rows back to the unit sphere multiplies by $R$, giving $-C_\triangle N\sqrt N$. Similarly the $O(R)$ total scaled error becomes $O(R^2)=O(N)$. The energy counts both orders of a pair throughout.


## Verification record

| Check | Result |
|---|---|
| Source dependencies | 732 modules in total. The 505 local modules and the 227 pinned upstream files import only their listed dependencies, Init and Mathlib. The main theorem uses 731 modules. The remaining file, GeoDeepAudit, is an audit root. No project build objects are shipped. |
| Axioms | 45 named queries across four files, including the six final endpoints. Each returned only propext, Classical.choice and Quot.sound. |
| Geometry and competitor | All 495 modules replayed against the required standard imports. The log records 8,556 declarations and names the nine excluded compiler-generated recursion helpers. |
| Gaussian profile | All 552 modules replayed against Mathlib. The log records 18,877 declarations. Lean excluded 14 unsafe or partial entries from this run. The proof files contain no unsafe source declarations. |
| Coverage | The two replay sets share 316 modules with identical sources. Together they cover 731 distinct modules. The only other module, ThomsonConclusion, passed a direct leanchecker run over its imports. |
| Independent application | KernelJoin.lean constructs the application term from the three compiled results and checks its expected type in a new Lean kernel environment. It is verification tooling and is never imported as a proof. |

The successful replays used the working build. Smaller clean builds had already completed. At the time of this snapshot a new full local source build had not completed. Replaying compiled declarations and repeating the source build are distinct checks.

**Duplicate names and generated helpers.** A separate pass over the 732 compiled modules found 21,727 distinct safe declaration names. The 85 repeated entries have names ending in eq_1 or congr_simp. Census.lean requires matching declaration data, allowing different proof terms only for theorems with identical names, universes, types and mutual blocks. Its per-module counts after deduplication matched all three group replay logs exactly. The 14 entries excluded from the complete census are compiler-generated partial recursion helpers ending in _unsafe_rec. The geometric exclusions are a subset. The supplied replay scripts enforce the stricter name checks directly. The initial group runs compared types at repeated names. The separate declaration census subsequently verified each of those repeats.

The two older logs for the fixed-radius development are subset checks. The first standalone runs used an incremental build. Some proof files include historical introductions referring to inputs that were still open at their stage. The final types, imports and dependency reports determine the result.

## Reproduction

Extract the ZIP into an empty directory. Start at its root with Python 3, elan and access to the pinned dependencies. Allow substantial time and free disk space for the numerical certificates. Run a single verification at a time on a memory-constrained machine.

~~~sh
sha256sum --quiet -c SHA256SUMS
lake update
lake exe cache get
LEAN_NUM_THREADS=1 lake env python3 verify.py --split
~~~

This command builds all modules in a temporary directory, checks the printed axiom dependencies and examines duplicate names. It then replays the two overlapping groups and runs leanchecker on the final joining module. The verifier also checks the direct application. Running without a flag requests one aggregate kernel replay. The **--separate** flag invokes leanchecker for each module. The **--geometry**, **--upper** and **--profile** modes check the corresponding subsystems. **--structural** only validates the source graph, version and manifests. It never counts as a proof check.

The verification scripts are separate from the Lean proof. They rely on the pinned Lean compiler, kernel and Mathlib. The exact upstream license and attribution files are included.
