module

public import CapLip
public import RadialStars
public import HeightLaw

@[expose] public section

/-! Uniformly many caps miss all the marked neighborhoods. -/
noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter Filter Topology
attribute [local instance] sphMeas sphBor

open RadialStars

def window (α w : ℝ) (p : Center) :=
  zone p.val (max (-1) (cos α - 2*α*w)) (min 1 (cos α + 2*α*w))

theorem window_meas (α w : ℝ) (p : Center) : MeasurableSet (window α w p) :=
  isClosed_Icc.measurableSet.preimage (height_cont p).measurable

theorem window_bound {w α : ℝ} (ha : 0 ≤ α) (hw : 0 ≤ w) (p : Center) :
    round.real (window α w p) ≤ 2 * α * w := by
  have hn : 0 ≤ 2*α*w := by positivity
  have hc : max (-1) (cos α - 2*α*w) ≤ cos α :=
    max_le (neg_one_le_cos _) (by linarith)
  have hd : cos α ≤ min 1 (cos α + 2*α*w) :=
    le_min (cos_le_one _) (by linarith)
  rw [window, law p.val p.property _ _ (le_max_left _ _) (hc.trans hd) (min_le_left _ _)]
  linarith [le_max_right (-1:ℝ) (cos α - 2*α*w), min_le_right (1:ℝ) (cos α + 2*α*w)]

theorem swap (α : ℝ) (x z : Center) : x ∈ CapLip.cap α z ↔ z ∈ CapLip.cap α x := by
  rw [CapLip.mem_cap_iff, CapLip.mem_cap_iff, dist_comm]

theorem window_clear {w α : ℝ} (hw : 0 ≤ w) (wa : w ≤ α)
    {p z x : Center} (clear : z ∉ window α w p) (near : dist p.val x.val ≤ w) :
    x ∈ CapLip.cap α z ↔ p ∈ CapLip.cap α z := by
  have ha := hw.trans wa
  have h := height_bounds p z
  have bad (lo : cos α - 2*α*w ≤ height p z) (hi : height p z ≤ cos α + 2*α*w) :
      False := clear ⟨max_le h.1 lo, le_min h.2 hi⟩
  rw [swap α x, swap α p]
  constructor
  · intro inside
    by_contra outside
    have d := (CapLip.mem_cap_iff _ _ _).mp inside
    have e := (dist_triangle p.val x.val z.val).trans (add_le_add near d)
    have eq := pow_le_pow_left₀ dist_nonneg e 2
    have c : height p z ≤ cos α := le_of_not_ge outside
    apply bad _ (c.trans (le_add_of_nonneg_right (by positivity)))
    unfold height
    nlinarith only [eq, CapLip.dist_sq p z, CapLip.radius_sq α,
      mul_le_mul_of_nonneg_left (CapLip.radius_le ha) hw, mul_le_mul_of_nonneg_left wa hw,
      mul_nonneg ha hw]
  · intro inside
    by_contra outside
    have c : cos α ≤ height p z := inside
    apply bad ((sub_le_self _ (by positivity)).trans c)
    unfold height
    exact (CapLip.height_bound inside outside).trans
      (add_le_add_right (mul_le_mul (show CapLip.radius α ≤ 2*α by linarith [CapLip.radius_le ha]) near dist_nonneg (by positivity)) _)


variable {ι : Type} {s : Finset ι} {p : ι → Center} {w α : ℝ}

def safe (s : Finset ι) (p : ι → Center) (α w : ℝ) :=
  allowed s (fun i => window α w (p i))

theorem safe_meas : MeasurableSet (safe s p α w) :=
  (s.measurableSet_biUnion (fun i _ => window_meas α w (p i))).compl

theorem safe_clear {z : Center} (hz : z ∈ safe s p α w) {i : ι} (hi : i ∈ s) :
    z ∉ window α w (p i) := fun hw => hz (mem_iUnion₂.mpr ⟨i,hi,hw⟩)

theorem safe_mass (ha : 0 ≤ α) (hw : 0 ≤ w)
    (small : (s.card : ℝ) * (2 * α * w) ≤ 1/2) :
    1/2 ≤ round.real (safe s p α w) := by
  have hm := s.measurableSet_biUnion (fun i _ => window_meas α w (p i))
  have hu : round.real (⋃ i ∈ s, window α w (p i)) ≤ 1/2 := by
    apply (measureReal_biUnion_finset_le s (fun i => window α w (p i))).trans
    apply (Finset.sum_le_sum (fun i _ => window_bound ha hw (p i))).trans
    simpa using small
  rw [safe, allowed, probReal_compl_eq_one_sub hm]
  linarith

def testRadius (M H : ℝ) := 1 / (28*M*H)
def site {n : ℕ} (x : Ground n) (i : Fin n) : Center := ⟨x.val i, x.property.1.2 i⟩

theorem radius_range {M H : ℝ} (hm : 1 ≤ M) (hh : 1 ≤ H) :
    0 < testRadius M H ∧ testRadius M H ≤ 1/10 := by
  have h : 10 ≤ 28*M*H := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hh)]
  unfold testRadius
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) h⟩

theorem small_windows {M H : ℝ} (hm : 1 ≤ M) (hh : 1 ≤ H)
    {n : ℕ} (x : Ground n) {η : ℝ} (tol : η ≤ 1/1000)
    (few : (R n x η : ℝ) / √(n:ℝ) ≤ M) :
    ((marked x.val η).card : ℝ) * (2 * testRadius M H * (H * h n)) ≤ 1/2 := by
  have hc : (marked x.val η).card ≤ 7 * R n x η := marked_card x.property.1.2 tol
  have hm' : 0 < M := by linarith
  have hh' : 0 < H := by linarith
  have hb : 0 ≤ h n := by unfold h; positivity
  have hr := (radius_range hm hh).1
  calc
    _ ≤ 7 * (R n x η : ℝ) * (2 * testRadius M H * (H * h n)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = ((R n x η : ℝ) / √(n:ℝ)) / (2*M) := by
      unfold testRadius h
      rw [div_eq_mul_inv (R n x η : ℝ)]
      field_simp
      ring
    _ ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)

end Thomson.Spherical
