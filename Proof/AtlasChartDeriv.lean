module

public import AtlasCylinderBound
public import AtlasPartial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Differential estimates for longitude and height

On the closed strip the clamped map locally agrees with a smooth formula.
Changing the pole postcomposes this formula with an isometry. The first
derivative has an explicit metric and the second admits a uniform bound
by compactness of a longitude period.
-/

noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set RoundCenter DyadicGeo Spherical Spherical.Zonal Filter Topology

def chartVal (z : Center) (p : Grid) : Point := (chart z p).val

namespace ChartAux

def base (p : Grid) : Point :=
  p.2 • axis 0 + (√(1-p.2^2)*cos p.1) • axis 1 + (√(1-p.2^2)*sin p.1) • axis 2

theorem coord (t u v : ℝ) :
    t • axis 0 + u • axis 1 + v • axis 2 = (!₂[t,u,v] : Point) := by
  ext i
  fin_cases i <;> simp [axis]

theorem gap {p : Grid} (hp : |p.2| ≤ 19/20) : 1/20 ≤ 1-p.2^2 := by
  have low : p.2^2 ≤ (19/20:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
  linarith only [low]

theorem positive {p : Grid} (hp : |p.2| ≤ 19/20) : 0 < 1-p.2^2 :=
  lt_of_lt_of_le (by norm_num) (gap hp)

theorem germ (z : Center) {p : Grid} (hp : |p.2| ≤ 19/20) :
    chartVal z =ᶠ[𝓝 p] (latitudeAxis z).symm ∘ base := by
  have lt : |p.2| < 1 := by linarith only [hp]
  filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds lt)] with q hq
  have small : |q.2| < 1 := hq
  have clamp := latClamp_eq (h:=q.2) (abs_le.mp small.le)
  have e : latitudeAxis z (chartVal z q) = base q := by
    change (act (latitudeAxis z) (latitude z q.2 q.1)).val = _
    rw [latitude_coordinates,base,coord,latRadius,clamp]
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using congrArg (latitudeAxis z).symm e

theorem two {p : Grid} (hp : |p.2| ≤ 19/20) : ContDiffAt ℝ 2 base p := by
  have h : ContDiffAt ℝ 2 (fun q : Grid => √(1-q.2^2)) p :=
    (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt (positive hp).ne'
  exact ((contDiffAt_snd.smul contDiffAt_const).add
    ((h.mul contDiffAt_fst.cos).smul contDiffAt_const)).add
    ((h.mul contDiffAt_fst.sin).smul contDiffAt_const)

end ChartAux

open ChartAux

theorem chartVal_two (z : Center) {p : Grid} (hp : |p.2| ≤ 19/20) :
    ContDiffAt ℝ 2 (chartVal z) p :=
  ((latitudeAxis z).symm.contDiff.contDiffAt.comp p (two hp)).congr_of_eventuallyEq (germ z hp)

namespace ChartAux

theorem directional {p : Grid} (hp : |p.2| ≤ 19/20) (w : Grid) :
    fderiv ℝ base p w =
      w.2 • axis 0 +
      ((-(p.2*w.2) / √(1-p.2^2))*cos p.1 + √(1-p.2^2)*(-sin p.1*w.1)) • axis 1 +
      ((-(p.2*w.2) / √(1-p.2^2))*sin p.1 + √(1-p.2^2)*(cos p.1*w.1)) • axis 2 := by
  let X (s : ℝ) := p.1+s*w.1
  let Y (s : ℝ) := p.2+s*w.2
  have hx : HasDerivAt X w.1 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const w.1).const_add p.1)
  have hy : HasDerivAt Y w.2 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const w.2).const_add p.2)
  have e : (X 0,Y 0) = p := by simp [X,Y]
  have ne : (1-Y 0^2) ≠ 0 := by simpa [Y] using (positive hp).ne'
  have d := ((hy.pow 2).const_sub (1:ℝ)).sqrt ne
  have spec := (((two hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hx.prodMk hy) e.symm).unique (((hy.smul_const (axis 0)).add
      ((d.mul hx.cos).smul_const (axis 1))).add ((d.mul hx.sin).smul_const (axis 2)))
  rw [spec]
  simp only [Pi.pow_apply,X,Y,zero_mul,add_zero]
  congr 3 <;> ring

theorem metric {p : Grid} (hp : |p.2| ≤ 19/20) (w : Grid) :
    ‖fderiv ℝ base p w‖^2 = (1-p.2^2)*w.1^2 + w.2^2/(1-p.2^2) := by
  let r := √(1-p.2^2)
  let d := -(p.2*w.2) / r
  rw [directional hp w,coord,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  change ‖w.2‖^2 + ‖d*cos p.1 + r*(-sin p.1*w.1)‖^2 +
    ‖d*sin p.1 + r*(cos p.1*w.1)‖^2 = _
  simp only [Real.norm_eq_abs,sq_abs]
  trans w.2^2 + d^2 + r^2*w.1^2
  · linear_combination (d^2 + r^2*w.1^2) * sin_sq_add_cos_sq p.1
  · have h := positive hp
    dsimp [d,r]
    rw [div_pow,sq_sqrt h.le]
    field_simp
    ring
end ChartAux

theorem chartVal_deriv (z : Center) {p : Grid} (hp : |p.2| ≤ 19/20) (w : Grid) :
    ‖fderiv ℝ (chartVal z) p w‖^2 = (1-p.2^2)*w.1^2 + w.2^2/(1-p.2^2) := by
  rw [(germ z hp).fderiv_eq, fderiv_comp p (latitudeAxis z).symm.differentiableAt
    ((two hp).differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply,
    (latitudeAxis z).symm.fderiv]
  change ‖(latitudeAxis z).symm _‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, ChartAux.metric hp]

theorem chartVal_bound (z : Center) {p : Grid} (hp : |p.2| ≤ 19/20) :
    ‖fderiv ℝ (chartVal z) p‖ ≤ 10 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [chartVal_deriv z hp]
  have fst : w.1^2 ≤ ‖w‖^2 := by
    rw [Prod.norm_def]
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg w.1) (le_max_left ‖w.1‖ ‖w.2‖) 2
  have snd : w.2^2 ≤ ‖w‖^2 := by
    rw [Prod.norm_def]
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg w.2) (le_max_right ‖w.1‖ ‖w.2‖) 2
  have hi : w.2^2/(1-p.2^2) ≤ 20*‖w‖^2 := by
    rw [div_le_iff₀ (positive hp)]
    linarith only [snd,mul_le_mul_of_nonneg_right (gap hp) (sq_nonneg ‖w‖)]
  linarith only [fst,hi,sq_nonneg ‖w‖,mul_nonneg (sq_nonneg p.2) (sq_nonneg w.1)]

namespace ChartAux

theorem hessian : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Grid, |p.2| ≤ 19/20 →
    ‖iteratedFDeriv ℝ 2 base p‖ ≤ C := by
  have co : ContinuousOn (iteratedFDeriv ℝ 2 base)
      (Icc 0 (2*π) ×ˢ Icc (-(19/20:ℝ)) (19/20)) := by
    intro p hp
    have h : |p.2| ≤ 19/20 := abs_le.mpr hp.2
    exact ((two h).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨C,hi⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn co
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos p.1 0
  rw [zsmul_eq_mul,zero_add] at hn
  let a : Grid := ((n:ℝ)*(2*π),0)
  have mem : p-a ∈ Icc 0 (2*π) ×ˢ Icc (-(19/20:ℝ)) (19/20) := by
    refine ⟨⟨hn.1,hn.2.le⟩,?_⟩
    change p.2 - 0 ∈ Icc (-(19/20:ℝ)) (19/20)
    rw [sub_zero]
    exact abs_le.mp hp
  have h : (fun q => base (q-a)) = base := by
    funext q
    simp only [base,a,Prod.snd_sub,Prod.fst_sub,sub_zero,
      cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]
  have b := hi (p-a) mem
  rw [←iteratedFDeriv_comp_sub, h] at b
  exact b.trans (le_max_left _ _)

end ChartAux

def chartHessian : ℝ := ChartAux.hessian.choose

theorem chartHessian_nonneg : 0 ≤ chartHessian :=
  ChartAux.hessian.choose_spec.1

theorem chartVal_hessian (z : Center) {p : Grid} (hp : |p.2| ≤ 19/20) :
    ‖fderiv ℝ (fderiv ℝ (chartVal z)) p‖ ≤ chartHessian := by
  rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
    ((germ z hp).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact ChartAux.hessian.choose_spec.2 p hp

end Thomson.Competitor.Cylinder
