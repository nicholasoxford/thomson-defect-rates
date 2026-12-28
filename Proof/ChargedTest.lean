module

public import CleanWindows
public import Charge

@[expose] public section

/-! A cap test for arbitrary integral charges on marked sites. -/
noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter Filter Topology
attribute [local instance] sphMeas sphBor

open Charge RadialStars
variable {ι : Type} {s : Finset ι} {p : ι → Center} {w α : ℝ}

theorem average_kernel {z q : Center} (hw : 0 < w) (wa : w ≤ α) (hs : α ≤ 1/10)
    (clear : z ∉ window α w q) :
    CapLip.average α (kernel q w) z =
      (CapLip.cap α z).indicator (fun _ => π/3) q := by
  unfold CapLip.average
  rw [← integral_indicator (CapLip.cap_measurable α z)]
  by_cases h : q ∈ CapLip.cap α z
  · rw [indicator_of_mem h, ← kernel_int q hw (by linarith)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases near : dist q.val x.val ≤ w
    · exact indicator_of_mem ((window_clear hw.le wa clear near).mpr h) _
    · have e := kernel_far hw (lt_of_not_ge near)
      by_cases hx : x ∈ CapLip.cap α z
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx, e]
  · rw [indicator_of_notMem h, ← integral_zero Center ℝ (μ := round)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ CapLip.cap α z
    · rw [indicator_of_mem hx]
      exact kernel_far hw (lt_of_not_ge (fun he => h ((window_clear hw.le wa clear he).mp hx)))
    exact indicator_of_notMem hx _

theorem density_period (k : ι → ℤ) {z : Center}
    (hw : 0 < w) (wa : w ≤ α) (hs : α ≤ 1/10) (hz : z ∈ safe s p α w) :
    ∃ m : ℤ, CapLip.average α (density s p k w) z = (m : ℝ) * (π/3) - 2*π*cos α := by
  classical
  let B := CapLip.cap α z
  let u (i : ι) : ℤ := if p i ∈ B then k i else 0
  have hi (i : ι) (_ : i ∈ s) :
      Integrable (fun x => (k i : ℝ) * kernel (p i) w x) (round.restrict B) :=
    ((kernel_integrable _ _).const_mul _).integrableOn
  have he (i : ι) (mem : i ∈ s) :
      (∫ x in B, (k i : ℝ) * kernel (p i) w x ∂round) = (u i : ℝ) * (π/3) := by
    rw [integral_const_mul]
    change (k i : ℝ) * CapLip.average α (kernel (p i) w) z = _
    rw [average_kernel hw wa hs (safe_clear hz mem)]
    by_cases inside : p i ∈ B
    · rw [indicator_of_mem inside]
      simp [u, inside]
    · rw [indicator_of_notMem inside]
      simp [u, inside]
  refine ⟨6 - ∑ i ∈ s, u i, ?_⟩
  unfold CapLip.average density
  rw [integral_sub (integrable_const _) (integrable_finsetSum s hi),
    integral_finsetSum s hi, setIntegral_const, smul_eq_mul, CapLip.cap_mass,
    Finset.sum_congr rfl he, ← Finset.sum_mul, Int.cast_sub, Int.cast_sum]
  push_cast
  ring


/-- A signed cap test detects every choice of integer charges on a small set. -/
theorem charge_test (k : ι → ℤ) (hw : 0 < w) (wa : w ≤ α) (hs : α ≤ 1/10)
    (small : (s.card : ℝ) * (2 * α * w) ≤ 1/2) :
    ∃ b : Center → ℝ, Measurable b ∧ (∀ z, |b z| ≤ 1) ∧
      LipschitzWith ⟨α, hw.le.trans wa⟩ (CapLip.average α b) ∧
      α^2/2 ≤ ∫ x, CapLip.average α b x * density s p k w x ∂round := by
  obtain ⟨b,hb,bd,hl,lo⟩ := CapLip.quantized_test (hw.le.trans wa) hs
    (density_measurable s p k w) (density_integrable s p k w) (safe_meas (s := s) (p := p) (w := w) (α := α))
    (fun _ hz => (density_period k hw wa hs hz).imp fun _ eq => congrArg abs eq)
  refine ⟨b,hb,bd,hl, le_trans ?_ lo⟩
  have h := safe_mass (p := p) (hw.le.trans wa) hw.le small
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg α)]

/-- No energy bound, harmonic family, or hull structure enters this lower bound. -/
theorem marked_test {M H : ℝ} (hm : 1 ≤ M) (hh : 1 ≤ H)
    {n : ℕ} (hn : 0 < n) (x : Ground n) {η : ℝ} (tol : η ≤ 1/1000)
    (few : (R n x η : ℝ) / √(n:ℝ) ≤ M)
    (thin : H * h n ≤ testRadius M H) (k : Fin n → ℤ) :
    ∃ b : Center → ℝ, Measurable b ∧ (∀ z, |b z| ≤ 1) ∧
      LipschitzWith ⟨testRadius M H, (radius_range hm hh).1.le⟩ (CapLip.average (testRadius M H) b) ∧
      (testRadius M H)^2/2 ≤ ∫ z, CapLip.average (testRadius M H) b z *
        density (marked x.val η) (site x) k (H*h n) z ∂round :=
  charge_test k (mul_pos (by linarith) (h_pos hn)) thin (radius_range hm hh).2
    (small_windows hm hh x tol few)

end Thomson.Spherical
