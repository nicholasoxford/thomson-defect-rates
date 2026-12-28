module

public import CapCost
public import StrainGround
public import StrainHex

@[expose] public section

/-!
Round-area estimates for the inner shells and for the bulk in the shrinking
tolerance argument. The local field below uses all sites with their clipped
six-distance errors. Thus neither bounded overlap of marks nor a triangulation
is required in the area integrals.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} {r t : ℝ}

def disk (p : Center) (r : ℝ) := closedCap p.val (1 - (8*r)^2/2)

theorem disk_meas (p : Center) (r : ℝ) : MeasurableSet (disk p r) :=
  closedCap_measurable _ _

theorem disk_mem (p z : Center) (hr : 0 ≤ r) :
    z ∈ disk p r ↔ dist p.val z.val ≤ 8*r := by
  change 1 - (8*r)^2/2 ≤ inner ℝ p.val z.val ↔ _
  rw [← sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 8*r), CapLip.dist_sq]
  constructor <;> intro h <;> linarith

theorem disk_mass (p : Center) (hr : 0 ≤ r) (hr' : r ≤ 1/8) :
    round.real (disk p r) = 16*r^2 := by
  unfold disk
  rw [closed_mass p.property (by nlinarith) (by nlinarith [sq_nonneg (8*r)])]
  ring

def band (x : Ground n) (t r : ℝ) : Set Center :=
  ⋃ i ∈ marked x.val t, disk (site x i) r

theorem band_meas (x : Ground n) (t r : ℝ) : MeasurableSet (band x t r) :=
  (marked x.val t).measurableSet_biUnion fun _ _ => disk_meas _ _

theorem band_mass (x : Ground n) (ht : 0 ≤ t) (ht' : t < 1/100000)
    (hr : 0 ≤ r) (hr' : r ≤ 1/8) :
    round.real (band x t r) ≤ 112 * (D (errors n x) t : ℝ) * r^2 := by
  have c : ((marked x.val t).card : ℝ) ≤ 7 * (D (errors n x) t : ℝ) := by
    change _ ≤ 7 * (D (cappedErrors n x) t : ℝ)
    rw [radial_eq_tail x ht ht']
    exact_mod_cast marked_card (x := x.val) x.property.1.2 (by linarith : t ≤ 1/1000)
  refine (measureReal_biUnion_finset_le (μ := round) (marked x.val t)
    (fun i => disk (site x i) r)).trans ?_
  simp_rw [disk_mass _ hr hr', Finset.sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg r)]

def bead (x : Ground n) (t r : ℝ) (i : Fin n) (z : Center) :=
  (disk (site x i) r).indicator (fun _ => (min (errors n x i) t)^2) z

def raw (x : Ground n) (t r : ℝ) (z : Center) :=
  (h n/r)^2 * ∑ i, bead x t r i z

def localSq (x : Ground n) (t r : ℝ) (z : Center) :=
  min (t^2) (raw x t r z)

theorem raw_nonneg (x : Ground n) (t r : ℝ) (z : Center) : 0 ≤ raw x t r z :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    indicator_nonneg (fun _ _ => sq_nonneg _) _)

theorem raw_int (x : Ground n) (t r : ℝ) : Integrable (raw x t r) round :=
  (integrable_finsetSum Finset.univ (fun i _ =>
    (integrable_const ((min (errors n x i) t)^2)).indicator
      (disk_meas (site x i) r))).const_mul _

theorem local_int (x : Ground n) (t r : ℝ) : Integrable (localSq x t r) round :=
  (integrable_const (t^2)).inf (raw_int x t r)

theorem raw_mass (x : Ground n) (t : ℝ) (hr : 0 < r) (hr' : r ≤ 1/8) :
    (∫ z, raw x t r z ∂round) = 16*(h n)^2*C (errors n x) t := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (bead x t r i) round :=
    (integrable_const _).indicator (disk_meas _ _)
  have he (i : Fin n) : (∫ z, bead x t r i z ∂round) =
      16*r^2*(min (errors n x i) t)^2 := by
    unfold bead
    rw [integral_indicator_const _ (disk_meas _ _), disk_mass _ hr.le hr', smul_eq_mul]
  unfold raw C
  rw [integral_const_mul, integral_finsetSum _ hi]
  simp_rw [he]
  rw [← Finset.mul_sum]
  field_simp

def aver (x : Ground n) (t r : ℝ) (z : Center) :=
  r^4+(h n)^4+localSq x t r z

theorem aver_int (x : Ground n) (t r : ℝ) : Integrable (aver x t r) round :=
  (integrable_const _).add (local_int x t r)

theorem aver_nonneg (x : Ground n) (t r : ℝ) (z : Center) : 0 ≤ aver x t r z :=
  add_nonneg (by positivity) (le_min (sq_nonneg _) (raw_nonneg _ _ _ _))

def innerSize (x : Ground n) (t r : ℝ) :=
  √(∫ z in band x t r, aver x t r z ∂round)

def bulkSize (x : Ground n) (t r : ℝ) :=
  √(∫ z, aver x t r z ∂round)

/-- Inner shell estimate at every radius. We have enlarged the annulus to
the full union of caps, retaining the quadratic area gain in its radius. -/
theorem inner_bound (x : Ground n) (ht : 0 ≤ t) (ht' : t < 1/100000)
    (hr : 0 ≤ r) (hr' : r ≤ 1/8) :
    innerSize x t r ≤ 11*((t+(h n)^2)*√(D (errors n x) t : ℝ)*r + r^2) := by
  let K : ℝ := D (errors n x) t
  have kp : 0 ≤ K := by unfold K; positivity
  have ma := band_mass x ht ht' hr hr'
  have one : round.real (band x t r) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := round) (subset_univ (band x t r)))
  have integ : (∫ z in band x t r, aver x t r z ∂round) ≤
      round.real (band x t r) * (r^4+((h n)^4+t^2)) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact integral_mono (aver_int _ _ _).integrableOn (integrable_const _) (fun z => by
      change r^4+_+min _ _ ≤ _
      linarith only [min_le_left (t^2) (raw x t r z)])
  let y := (t+(h n)^2)*√K*r
  have yp : 0 ≤ y := by unfold y; positivity
  have ys : ((h n)^4 + t^2)*K*r^2 ≤ y^2 := by
    unfold y
    rw [mul_pow, mul_pow, Real.sq_sqrt kp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg ht (sq_nonneg (h n))]) kp) (sq_nonneg r)
  unfold innerSize
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ (11*(y+r^2))^2
  linarith only [integ, mul_le_mul_of_nonneg_right one (show 0 ≤ r^4 by positivity),
    mul_le_mul_of_nonneg_right ma (show 0 ≤ (h n)^4+t^2 by positivity), ys, sq_nonneg y,
    show 0 ≤ r^4 by positivity, mul_nonneg yp (sq_nonneg r)]

/-- Bulk estimate. The factor r⁻² in the local mean is exactly cancelled
by the area of each cap. -/
theorem bulk_bound (x : Ground n) (t : ℝ) (hr : 0 < r) (hr' : r ≤ 1/8) :
    bulkSize x t r ≤ 11*((h n)^2+h n*√(C (errors n x) t)+r^2) := by
  let y := h n*√(C (errors n x) t)
  have sp : 0 ≤ C (errors n x) t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ h n := by unfold h; positivity
  have yp : 0 ≤ y := by unfold y; positivity
  have ys : y^2 = (h n)^2*C (errors n x) t := by
    unfold y
    rw [mul_pow, Real.sq_sqrt sp]
  have le := integral_mono (local_int x t r) (raw_int x t r)
    (show localSq x t r ≤ raw x t r from fun z => min_le_right _ _)
  rw [raw_mass _ _ hr hr'] at le
  unfold bulkSize aver
  rw [integral_add (integrable_const _) (local_int _ _ _), integral_const, probReal_univ,
    one_smul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ (11*((h n)^2 + y + r^2))^2
  linarith only [le,ys,sq_nonneg y,show 0 ≤ (h n)^4 by positivity,
    show 0 ≤ r^4 by positivity,mul_nonneg yp (sq_nonneg r),
    mul_nonneg yp (sq_nonneg (h n)),mul_nonneg (sq_nonneg (h n)) (sq_nonneg r)]

end Thomson.DyadicGeo
