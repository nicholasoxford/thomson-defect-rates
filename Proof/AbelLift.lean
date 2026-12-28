module

public import AbelProfile

@[expose] public section

/-!
# Support, positivity and continuity of the lifted radial function

Above the cutoff the increment is an empty integral. The leading
term also vanishes there, since the arc map is monotone. Near any
positive radius we can therefore clamp to the cutoff and apply the
continuous inverse formula on an interval bounded away from zero.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

variable {h L : ℝ} {w : ℝ → ℝ}

theorem liftRad_off (hh : 0 < h) (hl : 0 < L) (sm : h^2*L^2 < 4)
    (cut : ∀ y, L ≤ y → w y = 0) (y : ℝ) (le : L ≤ y) :
    liftRad h L w y = 0 := by
  have above := (psi_ge hh hl sm).trans (psi_increases hh le)
  have sq := pow_le_pow_left₀ hl.le le 2
  rw [liftRad,restored,weights_sq h w (hl.le.trans le),cut _ above,increment,
    Ioo_eq_empty_of_le sq,setIntegral_empty,mul_zero,zero_add]

theorem liftRad_lower (hh : 0 < h) (sm : h^2*L^2 < 4)
    (nn : ∀ r, 0 < r → 0 ≤ w r) (y : ℝ) (hy : 0 < y) :
    w (psi h y) ≤ liftRad h L w y := by
  have pos (s : ℝ) (hs : 0 < s) : 0 ≤ weights h w s :=
    nn _ (psi_pos hh (sqrt_pos.mpr hs))
  rw [← weights_sq h w hy.le,liftRad]
  exact restored_lower (extendedSlope_pos sm) (extendedCurve_nonneg _ _)
    (extendedSlope_one_le sm (sq_nonneg L) (sq_nonneg y)) (pos _ (sq_pos_of_pos hy))
    (fun _ hs => pos _ ((sq_nonneg y).trans_lt hs.1))

private theorem liftRad_interval (hh : 0 < h) (sm : h^2*L^2 < 4)
    (c : ContinuousOn w (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (liftRad h L w) (Icc a L) := by
  have cw := (weights_cont hh c).mono
    (show Icc (a^2) (L^2) ⊆ Ioi 0 from fun _ ht => (sq_pos_of_pos ha).trans_le ht.1)
  have cp := extendedSlope_cont sm
  have ci := increment_cont cp (extendedCurve_cont sm) (extendedSlope_pos sm) cw
  have cr : ContinuousOn
      (restored (extendedSlope h (L^2)) (extendedCurve h (L^2)) (weights h w) (L^2))
      (Icc (a^2) (L^2)) := (cp.sqrt.continuousOn.mul cw).add ci
  refine cr.comp (f := fun y : ℝ => y^2) (continuous_id'.pow 2).continuousOn ?_
  intro y hy
  exact ⟨pow_le_pow_left₀ ha.le hy.1 2,pow_le_pow_left₀ (ha.le.trans hy.1) hy.2 2⟩

theorem liftRad_cont (hh : 0 < h) (hl : 0 < L) (sm : h^2*L^2 < 4)
    (c : ContinuousOn w (Ioi 0)) (cut : ∀ y, L ≤ y → w y = 0) :
    ContinuousOn (liftRad h L w) (Ioi 0) := by
  intro x hx
  let a := min x L / 2
  have pos : 0 < min x L := lt_min hx hl
  have ha : 0 < a := half_pos pos
  have low : a < min x L := half_lt_self pos
  have ax : a < x := low.trans_le (min_le_left _ _)
  have al : a ≤ L := low.le.trans (min_le_right _ _)
  let clamp := fun y => max a (min y L)
  have cc : Continuous clamp := by unfold clamp; fun_prop
  have mem (y : ℝ) : clamp y ∈ Icc a L :=
    ⟨le_max_left _ _,max_le al (min_le_right _ _)⟩
  have cg := (liftRad_interval hh sm c ha).comp_continuous cc mem
  apply ContinuousAt.continuousWithinAt
  apply cg.continuousAt.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds ax] with y hy
  rw [Function.comp_apply,show clamp y = min y L from max_eq_right (le_min hy al)]
  rcases le_total y L with left|right
  · rw [min_eq_left left]
  · rw [min_eq_right right,liftRad_off hh hl sm cut y right,
      liftRad_off hh hl sm cut L le_rfl]

end Thomson.Email
