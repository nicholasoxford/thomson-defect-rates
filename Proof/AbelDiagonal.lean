module

public import AbelSmall

@[expose] public section

/-!
# Diagonal control from the Abel lower bound
The cubic arc correction gives a vanishing error in the reciprocal
distance. Continuity on the full height interval then gives the
diagonal bound, with the compact subtraction retained explicitly.
-/
noncomputable section
namespace Thomson.Email
open Real Filter Topology

theorem reciprocal_arc {d : ℝ} (hd : 0 < d) (top : d ≤ 2) :
    d⁻¹ - (2*arcsin (d/2))⁻¹ ≤ d/3 := by
  let a := 2*arcsin (d/2)
  obtain ⟨lo,hi⟩ : d ≤ a ∧ a ≤ d+d^3/3 := arc_cubic_scalar hd top
  have hp := hd.trans_le lo
  change d⁻¹ - a⁻¹ ≤ d/3
  rw [show d⁻¹ - a⁻¹ = (a-d)/(d*a) by field_simp,div_le_iff₀ (mul_pos hd hp)]
  linarith only [hi,mul_le_mul_of_nonneg_left lo (sq_nonneg d)]

theorem diagonal_from_abel {C : ℝ} (P : Deficit C) {n : ℕ} (hn : 0 < n)
    {W f : ℝ → ℝ} (cont : ContinuousOn f (Set.Icc (-1) 1))
    (chord : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/h n)/h n)
    (bd : ∀ t : ℝ, 0 < t → t ≤ 6.3 →
      W t ≥ P.Φ (2*Real.arcsin (h n*t/2)/h n) -
        (if 2*Real.arcsin (h n*t/2)/h n ≤ Real.sqrt 2 then
          (1/1000000)*(h n)^2 else 0)) :
    f 1 ≤ (C/2+(1/1000000)*(h n)^2)/h n := by
  have hp := h_pos hn
  have tend : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have top := tend.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2))
  have near := tend.eventually (ge_mem_nhds (by positivity : 0 < 6.3*h n))
  have height : Tendsto (fun d : ℝ => 1-d^2/2) (𝓝[>] 0) (𝓝[Set.Icc (-1) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ((tend.pow 2).div_const 2))
    · filter_upwards [self_mem_nhdsWithin,top] with d hd du
      change 0 < d at hd
      change d ≤ 2 at du
      exact ⟨by nlinarith,by nlinarith [sq_nonneg d]⟩
  let b := (C/2+(1/1000000)*(h n)^2)/h n
  have right : Tendsto (fun d : ℝ => d/3+b) (𝓝[>] 0) (𝓝 b) := by
    simpa using (tend.div_const 3).add_const b
  have left := (cont 1 (show (1:ℝ) ∈ Set.Icc (-1) 1 by norm_num)).tendsto.comp height
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [self_mem_nhdsWithin,top,near] with d hd du dn
  change 0 < d at hd
  change d ≤ 2 at du
  change d ≤ 6.3*h n at dn
  let a := 2*arcsin (d/2)
  have ha : 0 < a := hd.trans_le (arc_cubic_scalar hd du).1
  have bound := bd (d/h n) (div_pos hd hp) ((div_le_iff₀ hp).mpr dn)
  rw [mul_div_cancel₀ _ hp.ne'] at bound
  let ε := (1/1000000)*(h n)^2
  have corr : (if a/h n ≤ √2 then ε else 0) ≤ ε := by
    split
    · exact le_rfl
    · unfold ε; positivity
  have lower : 1/(a/h n) - (C/2+ε) ≤ W (d/h n) := by
    change P.Φ (a/h n) - (if a/h n ≤ √2 then ε else 0) ≤ W (d/h n) at bound
    linarith only [bound,corr,P.pole _ (div_pos ha hp)]
  have hq := div_le_div_of_nonneg_right lower hp.le
  rw [sub_div,show 1/(a/h n)/h n = a⁻¹ by field_simp] at hq
  change f (1-d^2/2) ≤ d/3+b
  rw [chord d hd du]
  have rem : d⁻¹ - a⁻¹ ≤ d/3 := reciprocal_arc hd du
  change a⁻¹-b ≤ W (d/h n)/h n at hq
  linarith only [hq,rem]

end Thomson.Email
