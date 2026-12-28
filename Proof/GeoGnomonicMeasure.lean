module

public import GeoGnomonicInverse
public import GeoBallDomination
public import GeoGreenReference

@[expose] public section

/-!
# Area comparison in the gnomonic chart

The area factors needed below are one-sided bounds. Comparing small
balls in both directions suffices, without invoking any differentiable
change-of-variables result on a surface.
-/
noncomputable section
namespace Thomson.DyadicGeo.Gnomonic
open Set DiskMoment Spherical MeasureTheory Metric
open scoped ENNReal
attribute [local instance] Spherical.sphMeas Spherical.sphBor

private theorem plane_ball (x : Plane) {r : ℝ} (hr : 0 < r) :
    volume (closedBall x r) = ENNReal.ofReal (4*r^2) := by
  obtain ⟨x,y⟩ := x
  change (volume.prod volume) (closedBall (x,y) r) = _
  rw [← closedBall_prod_same,Measure.prod_prod,Real.volume_closedBall,Real.volume_closedBall,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem round_ball (p : Center) {r : ℝ} (hr : 0 < r) (top : r ≤ 1) :
    RoundCenter.round (closedBall p r) = ENNReal.ofReal (r^2/4) := by
  have eq : closedBall p r = disk p (r/8) := by
    ext q
    rw [mem_closedBall,dist_comm,disk_mem _ _ (by positivity),mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
    rfl
  rw [eq,← ofReal_measureReal (measure_ne_top RoundCenter.round _),disk_mass p (by positivity) (by linarith)]
  congr 1
  ring

variable {o : Center} (F : Gnomonic o) {R : ℝ}

theorem sky_measure (hr : 0 < R) (top : R ≤ 1) :
    (volume.restrict (Green.interior R)).map F.sky ≤ (576:ℝ≥0∞) • RoundCenter.round := by
  let : CompactSpace Center := compact_sphere
  let := Green.interior_finite hr
  let : IsFiniteMeasure ((576:ℝ≥0∞) • RoundCenter.round) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; finiteness⟩
  apply domination_of_ball_mass
  intro δ hδ
  let r := min δ 1
  have rp : 0 < r := lt_min hδ zero_lt_one
  refine ⟨r,ENNReal.ofReal (144*r^2),min_le_left _ _,(ENNReal.ofReal_pos.mpr
    (by positivity)).ne',ENNReal.ofReal_ne_top,?_,?_⟩
  · intro p
    rw [Measure.smul_apply,smul_eq_mul,round_ball p rp (min_le_right _ _),
      ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  intro p
  rw [Measure.map_apply F.sky_cont.measurable measurableSet_closedBall,
    Measure.restrict_apply (F.sky_cont.measurable measurableSet_closedBall)]
  let U := F.sky ⁻¹' closedBall p r ∩ Green.interior R
  by_cases ne : U.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have bound (y : Plane) (hy : y ∈ Green.interior R) : DiskMoment.sq y ≤ 1 := by
      have b := pow_le_pow_left₀ hr.le top 2
      exact (show DiskMoment.sq y < R^2 from hy).le.trans (b.trans_eq (one_pow _))
    have sub : U ⊆ closedBall x (6*r) := by
      intro y hy
      apply mem_closedBall.mpr
      apply (F.sky_lower (bound y hy.2) (bound x hx.2)).trans
      have dy : dist (F.sky y) p ≤ r := hy.1
      have dx : dist (F.sky x) p ≤ r := hx.1
      rw [dist_comm] at dx
      linarith only [dy,dx,dist_triangle (F.sky y) p (F.sky x)]
    refine (measure_mono sub).trans ?_
    rw [plane_ball _ (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  change volume U ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,measure_empty]
  exact zero_le

theorem down_measure (hr : 0 < R) (top : R ≤ 1) :
    (RoundCenter.round.restrict (closedBall o (R/2))).map F.down ≤ volume.restrict (Green.interior R) := by
  let μ := (RoundCenter.round.restrict (closedBall o (R/2))).map F.down
  have le : μ ≤ volume := by
    apply domination_of_ball_mass
    intro δ hδ
    let r := min δ (1/2)
    have rp : 0 < r := lt_min hδ (by norm_num)
    refine ⟨r,ENNReal.ofReal (4*r^2),min_le_left _ _,(ENNReal.ofReal_pos.mpr
      (by positivity)).ne',ENNReal.ofReal_ne_top,fun x => plane_ball x rp,?_⟩
    intro x
    have sub : F.down ⁻¹' closedBall x r ∩ closedBall o (R/2) ⊆ closedBall (F.sky x) (2*r) := by
      intro p hp
      apply mem_closedBall.mpr
      have a := F.sky_lipschitz.dist_le_mul (F.down p) x
      rw [(F.cap_inverse hr top hp.2).1,NNReal.coe_ofNat] at a
      exact a.trans (mul_le_mul_of_nonneg_left hp.1 (by norm_num))
    unfold μ
    rw [Measure.map_apply F.down_measurable measurableSet_closedBall,
      Measure.restrict_apply (F.down_measurable measurableSet_closedBall)]
    refine (measure_mono sub).trans ?_
    rw [round_ball _ (by positivity) (by linarith only [show r ≤ 1/2 from min_le_right _ _])]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg r])
  have support : ∀ᵐ x ∂μ, x ∈ Green.interior R := by
    apply (ae_map_iff F.down_measurable.aemeasurable (Green.measurable_interior _)).mpr
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    exact (F.cap_inverse hr top hp).2
  exact (Measure.restrict_eq_self_of_ae_mem support).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) le)

end Thomson.DyadicGeo.Gnomonic
