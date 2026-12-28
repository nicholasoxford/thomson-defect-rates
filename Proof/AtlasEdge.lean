module

public import AtlasEdgePot
public import AtlasWindow

@[expose] public section

/-! Boundary rows require separation only in a fixed ball. No planar
labels or extrapolated maps are used on the other side of a cut. -/
noncomputable section
namespace Thomson.Competitor
open Real Planar MeasureTheory Filter
attribute [local instance] sphereMeas sphereBorel

variable {n k : ℕ} {D S L b ρ T J : ℝ} {q : Cells n k D S} {i j : Fin k}

def Guard (q : Cells n k D S) (i : Fin k) (L ρ : ℝ) : Prop :=
  ∀ j, i ≠ j → spacing q i j < 4*L → ρ ≤ spacing q i j

theorem Param.close_entry (a : Param q L) (hp : 0 < ρ) (sep : Guard q i L ρ)
    (near : spacing q i j < 4*L) : entry q i j ≤ ρ⁻¹ + 2*scale := by
  let μ := fun l => (area n).restrict (q.cell l)
  have prob (l : Fin k) : IsProbabilityMeasure (μ l) :=
    ⟨by simp [μ,q.mass]⟩
  let := prob i
  let := prob j
  have cap := unit_pairing (μ := μ i) (ν := μ j) q.size Measure.restrict_le_self
  have pt : K (q.sites i) (q.sites j) / radius n ≤ ρ⁻¹ := by
    by_cases eq : i = j
    · subst j
      simp only [K,dist_self,inv_zero,zero_div]
      positivity
    rw [a.center i,a.center j,K,div_eq_mul_inv,← mul_inv,mul_comm]
    exact inv_anti₀ hp (sep j eq near)
  rw [entry,debit,add_div]
  apply add_le_add _ cap
  apply le_trans _ pt
  exact div_le_div_of_nonneg_right
    (le_trans (sub_le_self _ (pot_nonneg _ _)) (sub_le_self _ (pot_nonneg _ _)))
      (radius_pos q.size).le

def rimCost (D L b ρ : ℝ) :=
  π*(4*L+D)^2 * (ρ⁻¹ + 2*scale) * b^2 + outsideCost D b (remoteFactor L)

theorem Param.edge (a : Param q L) (hL : 2 ≤ L) (hp : 0 < ρ)
    (shallow : depth q i ≤ b) (sep : Guard q i L ρ) :
    row n q.sites q.cell i ≤ rimCost D L b ρ / depth q i ^ 2 := by
  have hd : 0 < depth q i := zero_lt_one.trans_le (q.thick i)
  have hb := hd.trans_le shallow
  let s := Finset.univ.filter fun j => spacing q i j < 4*L
  have count : (s.card : ℝ) ≤ π*(4*L+D)^2 := q.packing (q.centers i)
    (by linarith : 0 ≤ 4*L) (fun j hj => (Finset.mem_filter.mp hj).2.le)
  have c : 0 ≤ ρ⁻¹ + 2*scale := by have := scale_pos; positivity
  have near : (∑ j ∈ s, entry q i j) ≤ π*(4*L+D)^2 * (ρ⁻¹ + 2*scale) := by
    refine le_trans (b := ∑ _j ∈ s, (ρ⁻¹+2*scale))
      (Finset.sum_le_sum fun j hj => a.close_entry hp sep (Finset.mem_filter.mp hj).2) ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right count c
  have far : (∑ j ∈ sᶜ, entry q i j) ≤ outsideCost D b (remoteFactor L) / depth q i ^ 2 := by
    apply a.remote (by linarith) hb
    intro j hj
    have h : 4*L ≤ spacing q i j := by
      simpa [s] using hj
    exact max_le h (((div_le_one hb).mpr shallow).trans (by linarith))
  have repr : row n q.sites q.cell i = ∑ j, entry q i j := by
    unfold row entry
    rw [Finset.sum_div]
  rw [repr,← Finset.sum_add_sum_compl s (entry q i),rimCost,add_div]
  refine add_le_add (near.trans ?_) far
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le shallow 2)
    (mul_nonneg (by positivity) c)

def rimAllowance (D L b ρ T J : ℝ) := max (rowConstant (Window.total D L J) T)
  (rimCost D L b ρ + |scale*Triangle.constant| * b^2)

def Interior (a : Param q L) (b ρ T J : ℝ) : Prop :=
  ∀ i, (depth q i ≤ b ∧ Guard q i L ρ) ∨ Nonempty (Window a i T J)

theorem Interior.compared {a : Param q L} (h : Interior a b ρ T J) (hL : 2 ≤ L)
    (hp : 0 < ρ) (hJ : 0 < J) : Compared concrete q (rimAllowance D L b ρ T J) 0 := by
  intro i
  have z : Strain.zero.norm2 = 0 := by norm_num [Strain.zero,Strain.norm2]
  refine ⟨Strain.zero, by norm_num [Strain.det,Strain.zero],
    z.le.trans concrete.positive.le, by simp [z],?_⟩
  have eq : Planar.J concrete.μ (√(2/√3)) Strain.zero = -scale*Triangle.constant :=
    concrete.base.tsum_eq
  rw [eq,neg_mul]
  change _ ≤ _ + _ / depth q i ^ 2
  rcases h i with ⟨shallow,sep⟩ | win
  · have hd : 0 < depth q i := zero_lt_one.trans_le (q.thick i)
    have slack : scale*Triangle.constant ≤ |scale*Triangle.constant| * b^2 / depth q i^2 := by
      apply (le_abs_self _).trans
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le shallow 2) (abs_nonneg _)
    refine le_trans (a.edge hL hp shallow sep) (le_trans ?_
      (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))))
    rw [add_div]
    linarith only [slack]
  · rw [← neg_mul]
    exact ((Window.matchRow hL hJ win.some).estimate (Window.total_nn _ _ _)).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))

end Thomson.Competitor

