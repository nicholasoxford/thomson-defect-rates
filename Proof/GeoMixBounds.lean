module

public import GeoMixProduct

@[expose] public section

/-! # Common support and uniform bounds for the two mixed tests -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {d : Point → ℝ} {z : ℝ} {i k j : ℕ} {p : Center} {Y : Development}

variable {m : Bool}

theorem tests_off (hz : 0 < z) (hi : Active m z j (d p.val) i)
    (w v : Point) {q : Center} (h : testWidth z i < dist p.val q.val) :
    testOne d z j p v q = 0 ∧ testTwo d z j p w v q = 0 := by
  have aux (k) (hk : k ∈ indices true z j (d p.val)) :=
    SourceKernel.support (width_pos hz k) w v (lt_of_le_of_lt (width_bounds_any hz hi hk).2 h)
  constructor
  · refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨b,a,_⟩ := aux k hk
    simp only [kernelOne,a,b,mul_zero,add_zero]
  · refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨b,a,c⟩ := aux k hk
    have e := (SourceKernel.support (width_pos hz k) v w
      (lt_of_le_of_lt (width_bounds_any hz hi hk).2 h)).2.1
    simp only [kernelTwo,a,b,c,e,mul_zero,add_zero]

theorem sum_bound {C : ℝ} (hc : 0 < C) (hz : 0 < z) (hi : Active m z j (d p.val) i)
    {f : ℕ → ℝ} {l : ℕ} (hl : l ≤ 4)
    (h : ∀ k ∈ indices true z j (d p.val), |f k| ≤ C/(width z k)^l) :
    |∑ k ∈ indices true z j (d p.val), f k| ≤ (512*C)/(testWidth z i)^l := by
  let s := indices true z j (d p.val)
  let R := testWidth z i
  have hr : 0 < R := testWidth_pos hz i
  have q : (s.card : ℝ) ≤ 2 := by exact_mod_cast indices_card true hz j (d p.val)
  have b (k : ℕ) (hk : k ∈ s) : |f k| ≤ C/(R/4)^l :=
    (h k hk).trans (div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (width_bounds_any hz hi hk).1 l))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum b).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ C/(R/4)^l)).trans ?_
  change _ ≤ (512*C)/R^l
  rw [div_pow,div_div_eq_mul_div]
  have u : (4:ℝ)^l ≤ 256 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hl).trans_eq (by norm_num)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left u hc.le])
    (by positivity)

theorem test_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
      ∀ {j : ℕ}, radius z j ≤ 1 → ∀ {p : Center} {m : Bool} {i : ℕ},
      Active m z j (d p.val) i → ∀ (w v : Point), ‖w‖ ≤ 1 → ‖v‖ ≤ 1 →
      ⟪p.val,w⟫ = 0 → ⟪p.val,v⟫ = 0 → ∀ q : Center,
      |testOne d z j p v q| ≤ C/(testWidth z i)^3 ∧
      |testTwo d z j p w v q| ≤ C/(testWidth z i)^4 := by
  obtain ⟨C,hc,b⟩ := single_bounds
  refine ⟨512*C,by positivity,?_⟩
  intro d hd z hz j ht p m i hi w v nw nv hw hv q
  have a (k) (hk : k ∈ indices true z j (d p.val)) :=
    b hd hz ht (mem_indices.mp hk).1 p w v nw nv hw hv q
  exact ⟨sum_bound hc hz hi (by decide : 3 ≤ 4) (fun k hk => (a k hk).1),
    sum_bound hc hz hi (le_refl 4) (fun k hk => (a k hk).2)⟩

end Thomson.DyadicGeo.ShellMix

