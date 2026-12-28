module

public import GoelLink
public import GoelRates

@[expose] public section

/-! Restrictions on every witness for Goel's definition. -/

noncomputable section
namespace Thomson.Trade
open Filter Topology Real

def Witness (X : ∀ n, SCPointSet n) (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n)) : Prop :=
  Tendsto ε atTop (𝓝 0) ∧
  Tendsto (fun n => ((E n).card : ℝ) / (n:ℝ)) atTop (𝓝 0) ∧
  ∀ n i, i ∉ E n → both SCdist (X n).val (ε n) i

theorem witness_iff (X : ∀ n, SCPointSet n) :
    SphericalCrystallization.IsAsymptoticallyHexagonalOn
      (SphericalCrystallization.unitSphere 2) publishedSpacing X ↔
      ∃ ε E, Witness X ε E :=
  Iff.rfl

variable {X : ∀ n, SCPointSet n} {ε : ℕ → ℝ} {E : ∀ n, Finset (Fin n)}

def floorConstant : ℝ := (8 * π / √3)/20000000

theorem floor_pos : 0 < floorConstant := by unfold floorConstant; positivity

theorem Witness.product (w : Witness X ε E) :
    ∀ᶠ n in atTop, floorConstant ≤ ((E n).card : ℝ) * ε n := by
  filter_upwards [w.1.eventually (ge_mem_nhds (show (0:ℝ) < 1/100000 by norm_num)),
    w.2.1.eventually (ge_mem_nhds (show (0:ℝ) < 1/20000000 by norm_num)),
    Flux.small_eventually, eventually_gt_atTop 0] with n ep low small hn
  have unit (i) : ‖(X n).val i‖ = 1 := by
    simpa [SphericalCrystallization.unitSphere, Metric.mem_sphere] using ((X n).property.1 i)
  let t := max (ε n) 0
  have ht : 0 ≤ t := le_max_right _ _
  have sub : exceptions (Radial (X n).val t) ≤ (E n).card :=
    exempt_iff.mpr ⟨E n, le_rfl, fun i hi =>
      (w.2.2 n i hi).radial ht (le_max_left _ _)⟩
  have base := Flux.radial_cost unit ht (max_le ep (by norm_num)) small
  have up := base.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sub) (by norm_num))
    (add_nonneg ht (sq_nonneg _)))
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have low' := (div_le_iff₀ np).mp low
  have val : floorConstant ≤ ((E n).card:ℝ) * t := by
    unfold floorConstant
    linarith only [up,Flux.normalization hn,
      mul_le_mul_of_nonneg_right low' (sq_nonneg (spacing n))]
  rcases le_total 0 (ε n) with pos|neg
  · simpa only [t,max_eq_left pos] using val
  · rw [show t = 0 from max_eq_right neg, mul_zero] at val
    exact (floor_pos.not_ge val).elim


theorem Witness.tolerance (w : Witness X ε E) :
    Tendsto (fun n : ℕ => (n:ℝ) * ε n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  have bound : Tendsto (fun n => ((E n).card : ℝ) / (n:ℝ) * M) atTop (𝓝 0) := by
    simpa using w.2.1.mul_const M
  filter_upwards [w.product, bound.eventually (gt_mem_nhds floor_pos),
    eventually_gt_atTop 0] with n prod sm hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have sm' : ((E n).card : ℝ) / (n:ℝ) * M < ((E n).card:ℝ) * ε n := sm.trans_le prod
  by_contra! bad
  exact sm'.not_ge (calc
    _ = ((E n).card:ℝ)/(n:ℝ) * ((n:ℝ) * ε n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left bad.le (by positivity))

theorem Witness.exceptions (w : Witness X ε E) :
    Tendsto (fun n => ((E n).card:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  have bound : Tendsto (fun n => M * ε n) atTop (𝓝 0) := by
    simpa using w.1.const_mul M
  filter_upwards [w.product, bound.eventually (gt_mem_nhds floor_pos)] with n prod sm
  have nonneg : 0 ≤ ε n := by
    by_contra! neg
    exact (floor_pos.trans_le prod).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le)
  by_contra! bad
  exact (sm.trans_le prod).not_ge (mul_le_mul_of_nonneg_right bad.le nonneg)

theorem cost_from_goel (goel : GoelSphere) (x : ∀ n, Ground n) :
    Tendsto (fun n => cost n (x n) / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨ε,E,a,b,c⟩ := from_sphere goel x
  exact sublinear x ε E c a b

theorem Witness.tight (w : Witness X ε E)
    (fast : Tendsto (fun n : ℕ => √(n:ℝ) * ε n) atTop (𝓝 0)) :
    Tendsto (fun n => ((E n).card:ℝ) / √(n:ℝ)) atTop atTop := by
  refine Flux.exempt_grows (g := SCdist) fast (fun n => (X n).val) ?_ E
    (Eventually.of_forall w.2.2)
  intro n i
  simpa [SphericalCrystallization.unitSphere, Metric.mem_sphere] using ((X n).property.1 i)



/-- Conditional link to the actual exceptional sets used in Corollary 1.2. -/
theorem witness_growth {C₀ : ℝ} (g : Geometry) (a : BudgetBound C₀)
    (x : ∀ n, Ground n) (w : Witness (fun n => asGoel (x n)) ε E) :
    Tendsto (fun n => ((E n).card:ℝ) / √(n:ℝ)) atTop atTop := by
  obtain ⟨η, hη, le⟩ := larger_tolerance w.1
  have I := g.counts a
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨c,τ,hc,ht,test⟩ := I.obstruction (max 1 M) (le_max_left _ _)
  let b (k : ℕ) := 1 / ((k:ℝ)+1)
  have lim : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim2 : Tendsto (fun k => (b k)^2*C₀) atTop (𝓝 0) := by
    simpa using (lim.pow 2).mul_const C₀
  obtain ⟨k,sk,ck⟩ := ((lim.eventually (gt_mem_nhds (lt_min ht I.cap_pos))).and
    (lim2.eventually (gt_mem_nhds hc))).exists
  have hp : 0 < b k := by unfold b; positivity
  have small := sk.le.trans (min_le_right _ _)
  filter_upwards [test (b k) hp (sk.le.trans (min_le_left _ _)), I.budget, I.scale,
      hη.2.eventually (ge_mem_nhds hp)] with n obst budget pos lo
  have sub : R n (x n) (b k) ≤ (E n).card :=
    radial_exempt hp.le ((le n).trans lo) (g := SCdist) (x := x n) (w.2.2 n)
  have strict := StrainCounts.radial_lower pos hp small (budget (x n)) ck (obst (x n))
  have dt : StrainCounts.D (errors n (x n)) (b k) ≤ (E n).card :=
    (radial_eq_tail (x n) hp.le (show b k < 1/100000 by unfold cap at small; linarith)).le.trans sub
  have bnd := (div_lt_iff₀ pos).mp strict
  rw [div_eq_mul_inv]
  exact (le_max_right 1 M).trans (bnd.le.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr dt) pos.le))

end Thomson.Trade
