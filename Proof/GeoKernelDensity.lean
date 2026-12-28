module

public import GeoKernelCaps

@[expose] public section

/-! # Recover the existing dyadic density with the required powers -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Metric Real Spherical RoundCenter Filter FineStar Topology RadialStars
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} {g : Ground n} {t r a B : ℝ}

theorem aver_floor (g : Ground n) (t a : ℝ) (p : Center) :
    a^2 ≤ √(aver g t a p) := by
  refine (le_sqrt (sq_nonneg _) (aver_nonneg g t a p)).mpr ?_
  have hx : 0 ≤ localSq g t a p := le_min (sq_nonneg _) (raw_nonneg _ _ _ _)
  unfold aver
  linarith only [hx, show 0 ≤ (h n)^4 by positivity]

theorem disk_strain_l1 (g : Ground n) (hn : 0 < n) (ht : 0 ≤ t) (p : Center)
    (low : 2*h n ≤ a) (top : a ≤ 1/8) :
    (∫ q in disk p (a/2), strain g t q ∂round) ≤ 18*a^2*√(aver g t a p) := by
  have ap : 0 < a := by linarith only [low,h_pos hn]
  let b := √(aver g t a p)
  have bp : 0 < b := lt_of_lt_of_le (sq_pos_of_pos ap) (aver_floor g t a p)
  have be : b^2 = aver g t a p := sq_sqrt (aver_nonneg _ _ _ _)
  have hi := (strain_int g t).integrableOn (s := disk p (a/2))
  have ck := integrable_const (μ := round.restrict (disk p (a/2))) (b^2)
  have j := integral_mono
    (((strain_integrable g ht).integrableOn (s := disk p (a/2))).const_mul (2*b))
    (hi.add ck) (by
      intro q
      simp only [Pi.add_apply]
      linarith only [sq_nonneg (strain g t q-b)])
  simp only [Pi.add_apply] at j
  rw [integral_const_mul,integral_add hi ck,setIntegral_const,smul_eq_mul,
    disk_mass _ (by positivity) (by linarith only [top])] at j
  have bd := strain_disk g t hn low top p
  rw [← be] at bd
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  change _ ≤ 2*b*(18*a^2*b)
  linarith only [j,bd]


theorem diskError_density (g : Ground n) (hn : 0 < n) (ht : 0 ≤ t) (p : Center)
    (low : 2*h n ≤ a) (top : a ≤ 1/8)
    (hr : 0 < r) (le : r ≤ a) (ratio : a ≤ B*r) :
    diskError g t p r ≤ (1+18*B^2)*√(aver g t a p) := by
  have ap : 0 < a := hr.trans_le le
  have sub : closedBall p (4*r) ⊆ disk p (a/2) := by
    intro q hq
    rw [disk_mem p q (by positivity)]
    rw [mem_closedBall,dist_comm] at hq
    change dist p.val q.val ≤ _ at hq
    linarith only [hq,le]
  have b := (integral_mono_measure (Measure.restrict_mono sub (le_refl round))
    (ae_of_all _ (strain_nonneg g t)) (strain_integrable g ht).integrableOn).trans
    (disk_strain_l1 g hn ht p low top)
  have t₁ := (pow_le_pow_left₀ hr.le le 2).trans (aver_floor g t a p)
  have t₂ := pow_le_pow_left₀ ap.le ratio 2
  rw [add_mul,one_mul]
  refine add_le_add t₁ ((div_le_iff₀ (sq_pos_of_pos hr)).mpr (b.trans ?_))
  linarith only [mul_le_mul_of_nonneg_right t₂ (sqrt_nonneg (aver g t a p))]

theorem CleanAtlas.at_scale {C : ℝ} (A : CleanAtlas g t C) (hc : 0 < C) (hn : 0 < n)
    (ht : 0 ≤ t) (d : CleanCap g t) (p : Center) (low : 2*h n ≤ a) (top : a ≤ 1/8)
    (hr : 0 < r) (le : r ≤ a) (ratio : a ≤ B*r) (fit : d.fits p (4*r)) :
    LocalMetric (SourceKernel.smoothed (A.source d) r) p r
      (C*(1+18*B^2)*√(aver g t a p)) := by
  obtain ⟨germ,b⟩ := A.control d p hr (by linarith only [le,top]) fit
  refine ⟨germ,?_⟩
  intro u v w hu hv hw nu nv nw
  rw [mul_assoc]
  exact (b u v w hu hv hw nu nv nw).trans (mul_le_mul_of_nonneg_left
    (diskError_density g hn ht p low top hr le ratio) hc.le)
end Thomson.DyadicGeo

