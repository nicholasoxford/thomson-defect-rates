module

public import GeoChordBump
public import GeoZeroKernel
public import CapLip

@[expose] public section

/-! # Exact spherical mass and second moment from the uniform height law -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Set Spherical RoundCenter
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {r : ℝ}

def profile (r : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  4*((m:ℝ)+1)/r^2 * positive m (1-(2-2*t)/r^2)

theorem profile_mass (hr : 0 < r) (hr' : r ≤ 2) (z : Center) {m : ℕ} (hm : 0 < m) :
    (∫ q, profile r m (height z q) ∂round) = 1 := by
  have eq := map_slice z (le_refl (-1))
  have full : slice z (-1) = univ := eq_univ_iff_forall.mpr (fun q => (height_bounds z q).1)
  rw [full,Measure.restrict_univ] at eq
  have cc : Continuous (profile r m) := by unfold profile positive; fun_prop
  rw [← integral_map (height_cont z).measurable.aemeasurable cc.aestronglyMeasurable,eq,
    integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have d (t : ℝ) : HasDerivAt (fun x : ℝ => 2*positive (m+1) (1-(2-2*x)/r^2))
      (profile r m t) t := by
    have u := ((((hasDerivAt_id' t).const_mul 2).const_sub 2).div_const (r^2)).const_sub 1
    apply (((positive_derivative hm _).comp t u).const_mul 2).congr_deriv
    unfold profile
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (cc.intervalIntegrable _ _)]
  have lo : 1-(2-2*(-1:ℝ))/r^2 ≤ 0 := sub_nonpos.mpr ((one_le_div (by positivity)).mpr
    (by linarith only [pow_le_pow_left₀ hr.le hr' 2]))
  unfold positive
  rw [max_eq_right lo]
  norm_num

theorem bump_mass (hr : 0 < r) (hr' : r ≤ 2) (z : Center) :
    (∫ q : Center, bump r (z.val-q.val) ∂round) = 1 := by
  refine Eq.trans ?_ (profile_mass hr hr' z (by decide : 0 < 6))
  apply integral_congr_ae
  filter_upwards with q
  rw [bump,←dist_eq_norm,CapLip.dist_sq]
  norm_num [profile,height]



theorem bump_moment (hr : 0 < r) (hr' : r ≤ 2) (z : Center) :
    (∫ q : Center, bump r (z.val-q.val) * dist z.val q.val^2 ∂round) = r^2/8 := by
  have ih : Integrable (fun q : Center => bump r (z.val-q.val)) round :=
    Spherical.integrable ((bump_smooth r).continuous.comp (continuous_const.sub continuous_subtype_val))
  have ig : Integrable (fun q => profile r 7 (height z q)) round := by
    apply Spherical.integrable
    exact (show Continuous (profile r 7) by unfold profile positive; fun_prop).comp (height_cont z)
  have eq (q : Center) : bump r (z.val-q.val) * dist z.val q.val^2 =
      r^2 * bump r (z.val-q.val) - (7*r^2/8) * profile r 7 (height z q) := by
    rw [bump,← dist_eq_norm,CapLip.dist_sq]
    unfold profile positive height
    rcases le_total 0 (1-(2-2*⟪z.val,q.val⟫)/r^2) with h|h
    · rw [max_eq_left h]
      norm_num only [Nat.cast_ofNat]
      rw [show (1-(2-2*⟪z.val,q.val⟫)/r^2)^7 =
        (1-(2-2*⟪z.val,q.val⟫)/r^2)^6*(1-(2-2*⟪z.val,q.val⟫)/r^2) by ring]
      generalize (1-(2-2*⟪z.val,q.val⟫)/r^2)^6 = u
      field_simp
      ring
    · simp [max_eq_right h]
  simp_rw [eq]
  rw [integral_sub (ih.const_mul _) (ig.const_mul _),integral_const_mul,integral_const_mul,
    bump_mass hr hr',profile_mass hr hr' z (by decide : 0 < 7)]
  ring

theorem bump_zero_mass (hr : 0 < r) (hr' : r ≤ 2) {p v w : Point} (hp : ‖p‖ = 1)
    (hv : ⟪p,v⟫ = 0) (hw : ⟪p,w⟫ = 0) :
    (∫ q, first (bump r) p v q ∂round) = 0 ∧
    (∫ q, second (bump r) p w v q ∂round) = 0 :=
  zero_mass (bump_compact hr) (bump_smooth r) (bump_mass hr hr') hp hv hw

end Thomson.DyadicGeo.SourceKernel

