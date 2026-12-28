module

public import DyadicGeoLocal

@[expose] public section

/-!
# Averaging the facet strain at each dyadic scale
The field used for projected triangles has the global strain bound, and
averaging its square in a disk of chord radius 4r is controlled by the same
concrete field that occurs in the shell and bulk estimates.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} {r t : ℝ}

def strain (x : Ground n) (t : ℝ) (z : Center) :=
  tolerance x t z + (h n)^2

theorem strain_nonneg (x : Ground n) (t : ℝ) (z : Center) : 0 ≤ strain x t z :=
  add_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

theorem strain_sup (x : Ground n) (ht : 0 ≤ t) (z : Center) :
    strain x t z ≤ t+(h n)^2 := add_le_add_left (tol_le x ht z) _

theorem strain_point (x : Ground n) (t : ℝ) (z : Center) :
    (strain x t z)^2 ≤ 2*((h n)^4 + localSq x t (h n) z) := by
  unfold strain
  linarith only [tol_sq x t z,sq_nonneg (tolerance x t z-(h n)^2)]

theorem strain_int (x : Ground n) (t : ℝ) :
    Integrable (fun z => (strain x t z)^2) round := by
  have hl := local_int x t (h n)
  have hb := ((integrable_const ((h n)^4)).add hl).const_mul (2:ℝ)
  refine hb.mono' ?_ ?_
  · have ha := Real.continuous_sqrt.comp_aestronglyMeasurable hl.aestronglyMeasurable
    exact (ha.add aestronglyMeasurable_const).pow 2
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact strain_point x t z

/-- A global square-integral bound for the actual local strain in projected_edges. -/
theorem strain_global (x : Ground n) (t : ℝ) (hn : 0 < n) (hs : h n ≤ 1/8) :
    (∫ z, (strain x t z)^2 ∂round) ≤
      2*(h n)^4 + 32*(h n)^2*C (errors n x) t := by
  have bd (z : Center) : (strain x t z)^2 ≤ 2*((h n)^4+raw x t (h n) z) :=
    (strain_point x t z).trans (by gcongr; exact min_le_right _ _)
  have est := integral_mono (strain_int x t)
    (((integrable_const ((h n)^4)).add (raw_int x t (h n))).const_mul 2) bd
  simp only [Pi.add_apply] at est
  rw [integral_const_mul,integral_add (integrable_const _) (raw_int _ _ _),integral_const,
    probReal_univ,one_smul,raw_mass _ _ (h_pos hn) hs] at est
  linarith only [est]

private theorem bead_ave (x : Ground n) (t : ℝ) (hn : 0 < n)
    (hr : 2*h n ≤ r) (hs : r ≤ 1/8) (z : Center) (i : Fin n) :
    (∫ v in disk z (r/2), bead x t (h n) i v ∂round) ≤
      16*(h n)^2 * bead x t r i z := by
  have hp := h_pos hn
  have rp : 0 < r := by linarith
  by_cases inside : z ∈ disk (site x i) r
  · have nn (v : Center) : 0 ≤ bead x t (h n) i v :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hi : Integrable (bead x t (h n) i) round :=
      (integrable_const _).indicator (disk_meas _ _)
    refine (setIntegral_le_integral hi (Filter.Eventually.of_forall nn)).trans ?_
    unfold bead
    rw [integral_indicator_const _ (disk_meas _ _), disk_mass _ hp.le (by linarith),
      smul_eq_mul,indicator_of_mem inside]
  · have hz : ∀ v ∈ disk z (r/2), bead x t (h n) i v = 0 := by
      intro v hv
      apply indicator_of_notMem
      intro hv'
      apply inside
      have h₁ := (disk_mem _ _ hp.le).mp hv'
      have h₂ := (disk_mem _ _ (show 0 ≤ r/2 by positivity)).mp hv
      rw [dist_comm] at h₂
      apply (disk_mem _ _ rp.le).mpr
      exact (dist_triangle _ v.val _).trans ((add_le_add h₁ h₂).trans (by linarith))
    rw [setIntegral_eq_zero_of_forall_eq_zero hz,bead,indicator_of_notMem inside,mul_zero]

theorem local_disk (x : Ground n) (t : ℝ) (hn : 0 < n)
    (hr : 2*h n ≤ r) (hs : r ≤ 1/8) (z : Center) :
    (∫ v in disk z (r/2), localSq x t (h n) v ∂round) ≤
      16*r^2 * localSq x t r z := by
  let μ := round.restrict (disk z (r/2))
  have hp := h_pos hn
  have rp : 0 < r := by linarith
  change _ ≤ 16*r^2 * min _ _
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 16*r^2)]
  apply le_min
  · have cmp := integral_mono (local_int x t (h n)).integrableOn
      (integrable_const (μ := μ) (t^2))
      (show localSq x t (h n) ≤ fun _ => t^2 from fun _ => min_le_left _ _)
    rw [setIntegral_const, disk_mass _ (by positivity) (by linarith),smul_eq_mul] at cmp
    linarith only [cmp,mul_nonneg (sq_nonneg r) (sq_nonneg t)]
  · have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (bead x t (h n) i) μ :=
      (integrable_const _).indicator (disk_meas _ _)
    have cmp := integral_mono (local_int x t (h n)).integrableOn
      (show Integrable (raw x t (h n)) μ from (raw_int _ _ _).integrableOn)
      (show localSq x t (h n) ≤ raw x t (h n) from fun _ => min_le_right _ _)
    apply cmp.trans
    unfold raw
    rw [integral_const_mul,div_self hp.ne',one_pow,one_mul,integral_finsetSum _ hi]
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      bead_ave x t hn hr hs z i))
    rw [← Finset.mul_sum]
    apply le_of_eq
    field_simp

/-- A disk-average estimate in the format used by the smoothing argument.
The disk includes every geodesic ball of radius at most 4r. -/
theorem strain_disk (x : Ground n) (t : ℝ) (hn : 0 < n)
    (hr : 2*h n ≤ r) (hs : r ≤ 1/8) (z : Center) :
    (∫ v in disk z (r/2), (strain x t v)^2 ∂round) ≤
      32*r^2 * aver x t r z := by
  have hp := h_pos hn
  have rp : 0 < r := by linarith
  have est := integral_mono (strain_int x t).integrableOn
    (((integrable_const (μ := round.restrict (disk z (r/2))) ((h n)^4)).add
      (local_int x t (h n)).integrableOn).const_mul 2) (strain_point x t)
  simp only [Pi.add_apply] at est
  rw [integral_const_mul,integral_add (integrable_const _) (local_int _ _ _).integrableOn,
    setIntegral_const,disk_mass _ (by positivity) (by linarith),smul_eq_mul] at est
  unfold aver
  linarith only [est,local_disk x t hn hr hs z,show 0 ≤ r^6 by positivity,
    show 0 ≤ r^2*(h n)^4 by positivity]

end Thomson.DyadicGeo
