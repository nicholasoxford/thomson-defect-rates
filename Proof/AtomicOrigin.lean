module

public import AtomicProfile

@[expose] public section

/-!
# Normalization of the atomic perturbation at the origin

The variable of the profile is the square root of the lattice theta
parameter. The Jacobian of this substitution cancels the square root in
the denominator and contributes a factor of two.
-/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set

theorem AtomicProfile.origin_integral (A : AtomicProfile) :
    (∫ t in Ioi (1 : ℝ), Triangle.theta t / √t) =
      2 * ∫ u in Ioi (1 : ℝ), A.D u 0 := by
  have img : (fun u : ℝ => u^2) '' Ioi 1 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨u, (hu : 1 < u), rfl⟩
      change 1 < u^2
      nlinarith
    · intro (ht : 1 < t)
      have eq := sq_sqrt (zero_lt_one.trans ht).le
      refine ⟨√t, ?_, eq⟩
      change 1 < √t
      nlinarith [sqrt_nonneg t]
  have inj : InjOn (fun u : ℝ => u^2) (Ioi 1) := by
    intro u hu v hv e
    exact (sq_eq_sq₀ (zero_lt_one.trans (mem_Ioi.mp hu)).le
      (zero_lt_one.trans (mem_Ioi.mp hv)).le).mp e
  have deriv : ∀ u ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x^2) (2*u) (Ioi 1) u := by
    intro u _
    simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt (s := Ioi 1)
  have sub := integral_image_eq_integral_abs_deriv_smul
    (f' := fun u => 2*u) measurableSet_Ioi deriv inj (fun t => Triangle.theta t / √t)
  rw [img] at sub
  rw [sub,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have pos := zero_lt_one.trans (mem_Ioi.mp hu)
  dsimp only
  rw [smul_eq_mul,abs_of_pos (by positivity : 0 < 2*u),sqrt_sq pos.le,A.zero u hu]
  field_simp

theorem AtomicProfile.perturb_zero (A : AtomicProfile) :
    1/√π - perturb A.D 0 = Triangle.constant/2 := by
  rw [Triangle.constant,A.origin_integral,perturb]
  ring

end Thomson.Email
