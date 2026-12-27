# Questions left by the formalization

These are limits of this package. No literature-wide assertion of novelty or unsolved status is intended.

### The other half of Question 7.1

Do logarithmic minimizers admit the same fixed-tolerance and shrinking-tolerance conclusions? The spherical geometry is suggestive, but the penalty and competitor estimates in the current proof concern a specific interaction. An extension must supply the corresponding analytic estimates for logarithmic energy.

### Degree and triangulation

For the convex hull of a minimizing configuration, triangulate polygonal faces by arbitrary diagonals. Does the number of vertices of degree different from six have order $\sqrt N$, uniformly over those choices? A proof must address nonsimplicial faces and both bounds. Even for a triangulated sphere the identity $\sum_i (6-d_i)=12$ controls signed excess, and allows extensive cancellation. A lower bound on failures of a metric test does not give a lower bound on this degree count.

### Dependence on accuracy

Can one give sharp upper and lower bounds as joint functions of $N$ and $\eta$? The tolerance dependence and the starting population in fixed-tolerance estimates matter. The allowance criterion is existential and does not determine optimal counts at a prescribed schedule such as $1/\log N$. Effective constants useful at accessible populations would be valuable.

### The next energy term

Does $(U_N-N^2+C_\triangle N^{3/2})/N$ converge, and if so to what value? Positive upper and lower bounds alone allow oscillation. A limit would require more information about the cost of defects and the efficiency of competing constructions.

### Exact configurations and wider scope

The statements give no classification of minimizers, equality cases or certified small-population examples. They do not cover arbitrary near-minimizers, other Riesz exponents, planar domains or other manifolds. Anyone proposing such an extension should specify the optimizer class, metric, normalization and order of quantifiers independently.

[Mathematical guide](mathematics.md) · [Claim audit](audit.md)
