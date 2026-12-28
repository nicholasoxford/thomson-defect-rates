module

public import GeoKernelTransfer
public import GeoBasis

@[expose] public section

/-! # The symmetric polar stretch in fixed ambient coordinates

For an axis a the rotation direction is perpendicular to the projection of
that axis. In dimension two the trace complement converts the metric on
rotation directions into the metric on projected axes. The determinant
and the square root formula use only these three by three entries.
-/
noncomputable section
namespace Thomson.DyadicGeo.Frame
open SourceKernel Real

def gram (Y : Development) (p : Point) (a b : Fin 3) :=
  coeff Y p (generator a p) (generator b p)

def metric (p : Point) (a b : Fin 3) :=
  inner ℝ (generator a p) (generator b p)

def trace (Y : Development) (p : Point) := ∑ i, gram Y p i i

def det (Y : Development) (p : Point) :=
  ((trace Y p)^2 - ∑ i, ∑ k, gram Y p i k * gram Y p k i) / 2

def raw (Y : Development) (ab : Fin 3 × Fin 3) (p : Point) :=
  (trace Y p * metric p ab.1 ab.2 - gram Y p ab.1 ab.2 +
    √(det Y p) * metric p ab.1 ab.2) / √(trace Y p + 2 * √(det Y p)) - metric p ab.1 ab.2

end Thomson.DyadicGeo.Frame
