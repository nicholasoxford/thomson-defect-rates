module

public import GeoTorsion

@[expose] public section

/-! # Derivatives of the two chart columns in a moving latitude frame -/
noncomputable section
namespace Thomson.DyadicGeo

theorem column_derivatives {p x y : ℝ → Point}
    {A : Point → (Point →L[ℝ] ℂ)} {B : Point →L[ℝ] (Point →L[ℝ] ℂ)}
    {s c t : ℝ} {j : PolarJet}
    (hp : HasDerivAt p (s • y t) t) (hx : HasDerivAt x (c • y t) t)
    (hy : HasDerivAt y ((-c) • x t - s • p t) t)
    (hA : HasFDerivAt A B (p t)) (tangential : A (p t) (p t) = 0)
    (a : A (p t) (x t) = j.a) (b : A (p t) (y t) = j.b)
    (ay : B (y t) (x t) = j.ay) (byy : B (y t) (y t) = j.byy) :
    HasDerivAt (fun r => A (p r) (x r)) ((s:ℂ)*j.ay + (c:ℂ)*j.b) t ∧
    HasDerivAt (fun r => A (p r) (y r)) ((s:ℂ)*j.byy - (c:ℂ)*j.a) t := by
  have d := hA.comp_hasDerivAt t hp
  rw [map_smul] at d
  constructor
  · simpa only [Function.comp_apply,smul_apply,map_smul,ay,b,Complex.real_smul] using
      d.clm_apply hx
  · simpa only [Function.comp_apply,smul_apply,map_sub,map_smul,byy,a,tangential,smul_zero,
      sub_zero,Complex.real_smul,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] using d.clm_apply hy

theorem column_transition {A₁ A₂ : Point →L[ℝ] ℂ} {ξ : ℂ}
    (hξ : ξ^6 = 1) (overlap : ∀ v, A₁ v = ξ*A₂ v) (x y : Point) :
    ∃ ζ : ℂ, ζ^6 = 1 ∧ A₁ x = ζ*A₂ x ∧ A₁ y = ζ*A₂ y :=
  ⟨ξ,hξ,overlap x,overlap y⟩

end Thomson.DyadicGeo
