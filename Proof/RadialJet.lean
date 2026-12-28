module

public import HankelCutoff

@[expose] public section

/-!
# Four derivatives away from the origin

Each entry is an ordinary function, so the step and its constant
continuation may use different fourth derivatives at the join.
-/
noncomputable section
namespace Thomson.Email
open Real Set
structure Jet4 where
  v : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  g : ℝ → ℝ
  k : ℝ → ℝ

namespace Jet4

structure Smooth (f : Jet4) (r : ℝ) : Prop where
  d0 : HasDerivAt f.v (f.d r) r
  d1 : HasDerivAt f.d (f.e r) r
  d2 : HasDerivAt f.e (f.g r) r
  d3 : HasDerivAt f.g (f.k r) r
  c4 : ContinuousAt f.k r

structure Bound (f : Jet4) (r b : ℝ) : Prop where
  b0 : |f.v r| ≤ b
  b1 : |f.d r| ≤ b
  b2 : |f.e r| ≤ b
  b3 : |f.g r| ≤ b
  b4 : |f.k r| ≤ b

def op (f : Jet4) (r : ℝ) := f.v r - f.e r - f.d r / r
def opD (f : Jet4) (r : ℝ) := f.d r - f.g r - f.e r / r + f.d r / r^2
def op2 (f : Jet4) (r : ℝ) :=
  f.v r - 2*f.e r - 2*f.d r/r + f.k r + 2*f.g r/r - f.e r/r^2 + f.d r/r^3

end Jet4
end Thomson.Email
