module

public import AbelTriangle

@[expose] public section

/-!
# Fubini and continuity on a triangular region

All continuity assumptions are local to the closed square.
For the moving boundary, first extend the continuous function by
clamping both of its arguments to the interval.
-/
noncomputable section
namespace Thomson.Email
open MeasureTheory Set

variable {H : ℝ → ℝ → ℝ}

theorem simplex_swap (a b : ℝ) (hc : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc a b)) :
    (∫ x in Ioo a b, ∫ y in Ioo x b, H x y) =
      ∫ y in Ioo a b, ∫ x in Ioo a y, H x y := by
  let F := fun x y => if x < y then H x y else 0
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
    have full : IntegrableOn (Function.uncurry H) (Icc a b ×ˢ Icc a b) (volume.prod volume) :=
      hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have sub : Ioo a b ×ˢ Ioo a b ⊆ Icc a b ×ˢ Icc a b :=
      fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    have h := (full.mono_set sub).indicator (measurableSet_lt measurable_fst measurable_snd)
    have eq : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator (Function.uncurry H) := by
      ext p
      simp [F,Function.uncurry,indicator]
    rw [Measure.prod_restrict,eq]
    exact h
  calc
    _ = ∫ x in Ioo a b, ∫ y in Ioo a b, F x y := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have eq : F x = (Ioi x).indicator (H x) := by
        ext y
        simp [F,indicator]
      dsimp only
      rw [eq,setIntegral_indicator measurableSet_Ioi,Ioo_inter_Ioi,max_eq_right hx.1.le]
    _ = ∫ y in Ioo a b, ∫ x in Ioo a b, F x y := integral_integral_swap hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      have eq : (fun x => F x y) = (Iio y).indicator (fun x => H x y) := by
        ext x
        simp [F,indicator]
      dsimp only
      rw [eq,setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,min_eq_right hy.2.le]

theorem simplex_cont (a b : ℝ) (hc : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ y in Ioo x b, H x y) (Icc a b) := by
  rcases le_or_gt a b with ab | ba
  · let clamp := fun t => max a (min b t)
    have cc : Continuous clamp := by unfold clamp; fun_prop
    have mem (x : ℝ) : clamp x ∈ Icc a b :=
      ⟨le_max_left _ _,max_le ab (min_le_left _ _)⟩
    have fix (x : ℝ) (hx : x ∈ Icc a b) : clamp x = x := by
      rw [show clamp x = max a (min b x) from rfl,min_eq_right hx.2,max_eq_right hx.1]
    let F := fun x y => H (clamp x) (clamp y)
    have ct : Continuous (Function.uncurry F) :=
      hc.comp_continuous ((cc.comp continuous_fst).prodMk (cc.comp continuous_snd))
        (fun _ => ⟨mem _,mem _⟩)
    have cont : Continuous (fun x => ∫ y in b..x, F x y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ct continuous_id'
    refine cont.neg.continuousOn.congr ?_
    intro x hx
    dsimp only [Pi.neg_apply]
    rw [← intervalIntegral.integral_symm,intervalIntegral.integral_of_le hx.2,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [F,fix x hx,fix y ⟨hx.1.trans hy.1.le,hy.2⟩]
  · rw [Icc_eq_empty_of_lt ba]
    exact continuousOn_empty _

end Thomson.Email
