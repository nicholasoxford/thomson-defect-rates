module

public import CapLip

@[expose] public section

/-! # Discrete charges and a normalized spherical density -/

noncomputable section
namespace Thomson
open Real MeasureTheory RoundCenter
open scoped ENNReal

local instance chargeCenterMeas : MeasurableSpace Center := borel Center
local instance chargeCenterBorel : BorelSpace Center := ⟨rfl⟩

namespace Charge

/-- A uniform density of mass π/3 in a closed chord ball of radius w.
Only positive small radii are used for normalization. -/
def kernel (p : Center) (w : ℝ) (x : Center) : ℝ :=
  (closedCap p.val (1 - w^2 / 2)).indicator (fun _ => 4 * π / (3 * w^2)) x

theorem kernel_measurable (p : Center) (w : ℝ) : Measurable (kernel p w) :=
  measurable_const.indicator (closedCap_measurable _ _)

theorem kernel_integrable (p : Center) (w : ℝ) : Integrable (kernel p w) round :=
  (integrable_const _).indicator (closedCap_measurable _ _)

theorem kernel_nonneg (p : Center) (w : ℝ) (x : Center) : 0 ≤ kernel p w x := by
  unfold kernel
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem kernel_int (p : Center) {w : ℝ} (hw : 0 < w) (hs : w ≤ 1) :
    (∫ x, kernel p w x ∂round) = π / 3 := by
  have ht : -1 ≤ 1 - w^2 / 2 := by nlinarith
  have ht' : 1 - w^2 / 2 ≤ 1 := by nlinarith [sq_nonneg w]
  unfold kernel
  rw [integral_indicator_const _ (closedCap_measurable _ _), closed_mass p.property ht ht',
    smul_eq_mul]
  field_simp
  ring

theorem kernel_far {p x : Center} {w : ℝ} (hw : 0 < w) (h : w < dist p.val x.val) :
    kernel p w x = 0 := by
  have sq := (sq_lt_sq₀ hw.le dist_nonneg).mpr h
  have outside : x ∉ closedCap p.val (1 - w^2 / 2) := by
    intro inside
    change 1 - w^2 / 2 ≤ inner ℝ p.val x.val at inside
    linarith only [inside, sq, CapLip.dist_sq p x]
  exact Set.indicator_of_notMem outside _

variable {ι : Type}

/-- With normalized area as reference, the round curvature has density 4π.
Each integer charge k contributes a subtracted density of mass kπ/3. -/
def density (s : Finset ι) (p : ι → Center) (k : ι → ℤ) (w : ℝ) (x : Center) : ℝ :=
  4 * π - ∑ i ∈ s, (k i : ℝ) * kernel (p i) w x

theorem density_measurable (s : Finset ι) (p : ι → Center) (k : ι → ℤ) (w : ℝ) :
    Measurable (density s p k w) := by
  unfold density
  exact measurable_const.sub (s.measurable_fun_sum
    (fun i _ => measurable_const.mul (kernel_measurable (p i) w)))

theorem density_integrable (s : Finset ι) (p : ι → Center) (k : ι → ℤ) (w : ℝ) :
    Integrable (density s p k w) round := by
  unfold density
  exact (integrable_const _).sub (integrable_finsetSum s
    (fun i _ => (kernel_integrable (p i) w).const_mul _))

theorem density_far (s : Finset ι) (p : ι → Center) (k : ι → ℤ)
    {w : ℝ} (hw : 0 < w) {x : Center} (far : ∀ i ∈ s, w < dist (p i).val x.val) :
    density s p k w x = 4 * π := by
  unfold density
  rw [Finset.sum_eq_zero (fun i hi => by rw [kernel_far hw (far i hi), mul_zero]), sub_zero]

theorem density_int (s : Finset ι) (p : ι → Center) (k : ι → ℤ)
    {w : ℝ} (hw : 0 < w) (hs : w ≤ 1) :
    (∫ x, density s p k w x ∂round) = 4 * π - ((∑ i ∈ s, k i : ℤ) : ℝ) * (π/3) := by
  have terms : ∀ i ∈ s, Integrable (fun x => (k i : ℝ) * kernel (p i) w x) round :=
    fun i _ => (kernel_integrable (p i) w).const_mul _
  unfold density
  rw [integral_sub (integrable_const _) (integrable_finsetSum s terms),
    integral_finsetSum s terms, integral_const, probReal_univ, one_smul,
    Int.cast_sum, Finset.sum_mul]
  simp_rw [integral_const_mul, kernel_int _ hw hs]

theorem density_zero (s : Finset ι) (p : ι → Center) (k : ι → ℤ)
    {w : ℝ} (hw : 0 < w) (hs : w ≤ 1) (total : ∑ i ∈ s, k i = 12) :
    (∫ x, density s p k w x ∂round) = 0 := by
  rw [density_int s p k hw hs, total]
  norm_num
  ring

/-- Charge is a signed integer. Vertices of degree above six contribute
negative values, with no truncated subtraction. -/
def charge (d : ι → ℕ) (i : ι) : ℤ := 6 - (d i : ℤ)

section Counts

variable [Fintype ι]

/-- Only the two incidence identities and Euler characteristic are needed. -/
theorem euler_total (d : ι → ℕ) {edges faces : ℕ}
    (handshake : ∑ i, d i = 2 * edges) (sides : 3 * faces = 2 * edges)
    (euler : Fintype.card ι + faces = edges + 2) :
    ∑ i, charge d i = 12 := by
  unfold charge
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.cast_sum, handshake]
  omega

/-- Extra marked six-valent vertices are harmless. -/
theorem marked_total (s : Finset ι) (d : ι → ℕ)
    (regular : ∀ i, i ∉ s → d i = 6) (total : ∑ i, charge d i = 12) :
    ∑ i ∈ s, charge d i = 12 := by
  refine (Finset.sum_subset (Finset.subset_univ s) ?_).trans total
  intro i _ outside
  simp [charge, regular i outside]

end Counts

section Incidence

variable {E F : Type} [Fintype ι] [Fintype E] [Fintype F]
    [DecidableEq ι]

/-- Number of larger cells containing a given smaller cell. -/
def valence (A : E → Finset ι) (i : ι) : ℕ :=
  (Finset.univ.filter (fun e => i ∈ A e)).card

/-- Count incidence pairs in both orders. -/
theorem count_valence (A : E → Finset ι) (r : ℕ) (size : ∀ e, (A e).card = r) :
    ∑ i, valence A i = r * Fintype.card E := by
  have eq (i : ι) : valence A i = ∑ e, if i ∈ A e then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [eq]
  rw [Finset.sum_comm, mul_comm, ← Finset.card_univ]
  apply Finset.sum_const_nat
  intro e _
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact size e

/-- Cell incidences for a closed triangular mesh of Euler characteristic
two. These data specify the counting properties only. -/
structure Surface (V E F : Type) [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] where
  ends : E → Finset V
  boundary : F → Finset E
  twoEnds : ∀ e, (ends e).card = 2
  threeSides : ∀ f, (boundary f).card = 3
  closed : ∀ e, valence boundary e = 2
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 2

namespace Surface

variable [DecidableEq E] (T : Surface ι E F)

def degree (i : ι) : ℕ := valence T.ends i

theorem handshake : ∑ i, T.degree i = 2 * Fintype.card E :=
  count_valence T.ends 2 T.twoEnds

omit [DecidableEq ι] in
theorem face_edge (T : Surface ι E F) : 3 * Fintype.card F = 2 * Fintype.card E := by
  classical
  have count := count_valence T.boundary 3 T.threeSides
  rw [← count, mul_comm, ← Finset.card_univ]
  exact Finset.sum_const_nat (fun e _ => T.closed e)

theorem total : ∑ i, charge T.degree i = 12 :=
  euler_total T.degree T.handshake T.face_edge T.euler

theorem on_marks (s : Finset ι) (regular : ∀ i, i ∉ s → T.degree i = 6) :
    ∑ i ∈ s, charge T.degree i = 12 :=
  marked_total s T.degree regular T.total

theorem nonempty (s : Finset ι) (regular : ∀ i, i ∉ s → T.degree i = 6) :
    s.Nonempty := by
  have count := T.on_marks s regular
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at count
  omega

theorem zero_mean (s : Finset ι) (p : ι → Center)
    (regular : ∀ i, i ∉ s → T.degree i = 6) {w : ℝ} (hw : 0 < w) (hs : w ≤ 1) :
    (∫ x, density s p (charge T.degree) w x ∂round) = 0 :=
  density_zero s p _ hw hs (T.on_marks s regular)

end Surface
end Incidence

/-! ## Error from spreading a point charge over its chord ball -/

variable {f : Center → ℝ}

private theorem weighted_integrable (p : Center) (w : ℝ) (hf : Integrable f round) :
    Integrable (fun x => f x * kernel p w x) round := by
  have eq : (fun x => f x * kernel p w x) =
      (closedCap p.val (1 - w^2 / 2)).indicator (fun x => f x * (4 * π / (3 * w^2))) := by
    funext x
    exact (Set.indicator_mul_right _ f (fun _ => 4 * π / (3 * w^2))).symm
  rw [eq]
  exact (hf.mul_const _).indicator (closedCap_measurable _ _)

theorem kernel_error (p : Center) {w : ℝ} (hw : 0 < w) (hs : w ≤ 1)
    (hf : Integrable f round) {L : ℝ} (hl : 0 ≤ L)
    (lip : ∀ x y, |f x - f y| ≤ L * dist x.val y.val) :
    |(∫ x, f x * kernel p w x ∂round) - f p * (π/3)| ≤ L * w * (π/3) := by
  have ik := kernel_integrable p w
  have i₁ := weighted_integrable p w hf
  have i₂ := ik.const_mul (f p)
  rw [← kernel_int p hw hs, ← integral_const_mul, ← integral_sub i₁ i₂,
    ← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono (i₁.sub i₂).abs (ik.const_mul _)
  intro x
  change |f x * kernel p w x - f p * kernel p w x| ≤ _
  rw [← sub_mul, abs_mul, abs_of_nonneg (kernel_nonneg p w x)]
  rcases le_or_gt (dist p.val x.val) w with near | far
  · rw [dist_comm] at near
    exact mul_le_mul_of_nonneg_right ((lip x p).trans
      (mul_le_mul_of_nonneg_left near hl)) (kernel_nonneg p w x)
  · simp [kernel_far hw far]

theorem density_pair (s : Finset ι) (p : ι → Center) (k : ι → ℤ)
    (w : ℝ) (hf : Integrable f round) :
    (∫ x, f x * density s p k w x ∂round) =
      (∫ x, f x ∂round) * (4*π) -
        ∑ i ∈ s, (k i : ℝ) * (∫ x, f x * kernel (p i) w x ∂round) := by
  have terms : ∀ i ∈ s, Integrable
      (fun x => (k i : ℝ) * (f x * kernel (p i) w x)) round :=
    fun i _ => (weighted_integrable (p i) w hf).const_mul _
  unfold density
  simp_rw [mul_sub, Finset.mul_sum, mul_left_comm (f _) (Int.cast _)]
  rw [integral_sub (hf.mul_const _) (integrable_finsetSum s terms),
    integral_mul_const, integral_finsetSum s terms]
  simp_rw [integral_const_mul]

/-- The smoothing error is explicit even when charge balls overlap. -/
theorem density_error (s : Finset ι) (p : ι → Center) (k : ι → ℤ)
    {w : ℝ} (hw : 0 < w) (hs : w ≤ 1) (hf : Integrable f round)
    {L : ℝ} (hl : 0 ≤ L) (lip : ∀ x y, |f x - f y| ≤ L * dist x.val y.val) :
    |(∫ x, f x * density s p k w x ∂round) -
      ((∫ x, f x ∂round) * (4*π) - ∑ i ∈ s, (k i : ℝ) * (f (p i) * (π/3)))| ≤
      (∑ i ∈ s, |(k i : ℝ)|) * (L * w * (π/3)) := by
  rw [density_pair s p k w hf, sub_sub_sub_cancel_left, abs_sub_comm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (kernel_error _ hw hs hf hl lip) (abs_nonneg _)

end Charge
end Thomson
