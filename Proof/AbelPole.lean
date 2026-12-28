module

public import AbelProfile
public import AbelSmoothIncrement
public import AbelJoin

@[expose] public section

/-! Continuity after cancellation of the pole in the inverse formula. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology
variable {w : ℝ → ℝ} {h L c : ℝ}

private theorem right_lim : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem slope_lim (sm : h^2*L^2 < 4) :
    Tendsto (fun y => √(extendedSlope h (L^2) (y^2))) (𝓝[>] 0) (𝓝 1) := by
  have t := ((extendedSlope_cont sm).sqrt.tendsto 0).comp
    (show Tendsto (fun y : ℝ => y^2) (𝓝[>] 0) (𝓝 0) by simpa using right_lim.pow 2)
  simpa only [Function.comp_def,extendedSlope_eq h (sq_nonneg L),arcSlope_zero,sqrt_one] using t

theorem slope_pole (hh : 0 < h) (hl : 0 < L) (sm : h^2*L^2 < 4)
    (pole : Tendsto (fun y => 1/y - w y) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun y => 1/y - √(extendedSlope h (L^2) (y^2)) * weights h w (y^2))
      (𝓝[>] 0) (𝓝 c) := by
  have p : Tendsto (psi h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [psi,mul_zero,zero_div,arcsin_zero] using
        ((psi_cont h).continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact psi_pos hh hy
  have l := (arc_origin hh).add ((slope_lim sm).mul (pole.comp p))
  rw [one_mul,zero_add] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,right_lim.eventually (ge_mem_nhds hl)] with y hy ly
  change y ≤ L at ly
  change 0 < y at hy
  simp only [Function.comp_apply,extendedSlope_eq h (pow_le_pow_left₀ hy.le ly 2),
    weights_sq h w hy.le]
  ring


theorem weights_origin (hh : 0 < h) (hl : 0 < L) (sm : h^2*L^2 < 4)
    (pole : Tendsto (fun y => 1/y - w y) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun y => y * weights h w (y^2)) (𝓝[>] 0) (𝓝 1) := by
  have n := (right_lim.mul (slope_pole hh hl sm pole)).const_sub 1
  have d := n.div (slope_lim sm) (by norm_num : (1:ℝ) ≠ 0)
  rw [zero_mul,sub_zero,div_one] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  have pos := sqrt_pos_of_pos (extendedSlope_pos sm (y^2))
  simp only [Pi.div_apply]
  field_simp
  ring


theorem liftRad_pole (hh : 0 < h) (hl : 0 < L) (sm : h^2*L^2 < 4)
    (cw : ContinuousOn w (Ioi 0)) (pole : Tendsto (fun y => 1/y - w y) (𝓝[>] 0) (𝓝 c)) :
    ∃ v : ℝ, Tendsto (fun y => 1/y - liftRad h L w y) (𝓝[>] 0) (𝓝 v) := by
  have cg : ContinuousOn (fun y => y * weights h w (y^2)) (Ioi 0) :=
    continuousOn_id.mul ((weights_cont hh cw).comp (continuous_id'.pow 2).continuousOn
      (fun _ hy => pow_pos (mem_Ioi.mp hy) 2))
  obtain ⟨R,cr,eq⟩ := join_origin cg (weights_origin hh hl sm pole)
  have i := increment_smooth (extendedSlope_cont sm) (extendedCurve_cont sm)
    (extendedSlope_pos sm) cr eq hl
  have t := i 0 ⟨le_rfl,hl.le⟩
  have s : Icc (0:ℝ) L ∈ 𝓝[>] 0 :=
    mem_of_superset (Ioc_mem_nhdsGT hl) Ioc_subset_Icc_self
  have lim := t.tendsto.mono_left (nhdsWithin_le_of_mem s)
  refine ⟨_,((slope_pole hh hl sm pole).sub lim).congr' ?_⟩
  filter_upwards with y
  simp only [liftRad,restored,← sub_sub]

end Thomson.Email

