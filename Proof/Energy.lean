module

public import Shell

@[expose] public section

/-! Positive kernel step on page 16. Feature index ℓ denotes degree ℓ+1. -/
noncomputable section
namespace Thomson.Kernel
open Real
variable {n : ℕ}

abbrev Features (n : ℕ) :=
  (ℓ : ℕ) → Fin n → EuclideanSpace ℝ (Fin (2*ℓ + 3))

def residual (x : Config n) (W : ℝ → ℝ) (i j : Fin n) :=
  if i = j then 0 else W (dist (x i) (x j) / h n)

def tailValue (x : Config n) (W : ℝ → ℝ) (b₀ diag : ℝ) (i j : Fin n) :=
  h n * ((dist (x i) (x j))⁻¹ + (if i = j then diag else 0) - b₀) - residual x W i j

def remainder (x : Config n) (C : ℝ) :=
  energy x - (n : ℝ)^2 + C * n * √(n : ℝ)

def A (x : Config n) (C : ℝ) := 1 + h n * remainder x C

def mode (v : Features n) (ℓ : ℕ) := ‖∑ i, v ℓ i‖ ^ 2


/-- Hypotheses on the transferred kernel, pointwise for each pair. -/
structure Expansion (x : Config n) (W : ℝ → ℝ) (C c : ℝ) (L : ℕ) where
  v : Features n
  b : ℕ → ℝ
  b₀ : ℝ
  diag : ℝ
  positive : 0 < c
  wpos : ∀ r : ℝ, 0 < r → 0 ≤ W r
  bpos : ∀ ℓ, 0 ≤ b ℓ
  retained : ∀ ℓ < L, c ≤ b ℓ
  constant : (n : ℝ)^2 - C * n * √(n : ℝ) - (1/1000000) / h n ≤
    b₀ * (n : ℝ)^2 - diag * n
  expansion : ∀ i j, HasSum
    (fun ℓ => h n * b ℓ * inner ℝ (v ℓ i) (v ℓ j))
    (tailValue x W b₀ diag i j)

variable {x : Config n} {W : ℝ → ℝ} {C c : ℝ} {L : ℕ}

theorem Expansion.modes (e : Expansion x W C c L) :
    HasSum (fun ℓ => h n * e.b ℓ * mode e.v ℓ)
      (∑ i, ∑ j, tailValue x W e.b₀ e.diag i j) := by
  have all : HasSum
      (fun ℓ => ∑ i, ∑ j, h n * e.b ℓ * inner ℝ (e.v ℓ i) (e.v ℓ j))
      (∑ i, ∑ j, tailValue x W e.b₀ e.diag i j) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => e.expansion i j))
  simpa only [← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq, mode] using all

theorem total_tail (W : ℝ → ℝ) (x : Config n) (b d : ℝ) :
    (∑ i, ∑ j, tailValue x W b d i j) =
      h n * (energy x - (b * (n : ℝ)^2 - d * n)) - ∑ i, ∑ j, residual x W i j := by
  simp [tailValue, energy, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq]
  ring_nf
  simp


/-- The pair-plus-feature estimate B2 with the unspent diagonal allowance. -/
theorem Expansion.budget (e : Expansion x W C c L) (hn : 0 < n) :
    (∑ i, ∑ j, residual x W i j) + h n*c * ∑ ℓ ∈ Finset.range L, mode e.v ℓ ≤
      A x C - (1 - 1/1000000) := by
  have ht := h_pos hn
  have total := sum_le_hasSum (Finset.range L) (fun i _ =>
    mul_nonneg (mul_nonneg ht.le (e.bpos i)) (sq_nonneg _)) e.modes
  have retain : h n*c * ∑ ℓ ∈ Finset.range L, mode e.v ℓ ≤
      ∑ ℓ ∈ Finset.range L, h n*e.b ℓ * mode e.v ℓ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ℓ hl =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (e.retained ℓ (Finset.mem_range.mp hl)) ht.le) (sq_nonneg _)
  rw [total_tail] at total
  have bound := mul_le_mul_of_nonneg_left e.constant ht.le
  have cancel := mul_div_cancel₀ (1/1000000 : ℝ) ht.ne'
  unfold A remainder
  linarith only [retain.trans total, bound, cancel]


theorem Expansion.nonneg (e : Expansion x W C c L) (hx : Feasible x)
    (i j : Fin n) : 0 ≤ residual x W i j := by
  unfold residual
  split
  · exact le_rfl
  · next neq => exact e.wpos _ (div_pos (dist_pos.mpr (hx.1.ne neq)) (h_pos i.pos))

theorem Expansion.pairBudget (e : Expansion x W C c L) (hn : 0 < n) :
    (∑ i, ∑ j, residual x W i j) ≤ A x C - (1 - 1/1000000) := by
  have hm : 0 ≤ ∑ ℓ ∈ Finset.range L, mode e.v ℓ :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (h_pos hn).le e.positive.le)
    hm)).trans (e.budget hn)

theorem Expansion.A_lower (e : Expansion x W C c L) (hx : Feasible x) (hn : 0 < n) :
    1 - 1 / 1000000 ≤ A x C := by
  have h0 : 0 ≤ ∑ i, ∑ j, residual x W i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => e.nonneg hx i j))
  exact sub_nonneg.mp (h0.trans (e.pairBudget hn))


def short (x : Config n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ dist (x p.1) (x p.2) < 3*h n)

/-- Both orders are retained to avoid any choice of orientation. -/
theorem Expansion.shortBudget (e : Expansion x W C c L) (hx : Feasible x) (hn : 0 < n)
    {q : ℝ} (margin : ∀ t : ℝ, 0 < t → t < 3 → q ≤ W t) :
    ((short x).card : ℝ) * q ≤ A x C := by
  let cost (p : Fin n × Fin n) := residual x W p.1 p.2
  calc
    _ = ∑ _ ∈ short x, q := by simp
    _ ≤ ∑ p ∈ short x, cost p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_, diff, near⟩ := Finset.mem_filter.mp hp
      simp only [cost, residual, ite_eq_right diff]
      exact margin _ (div_pos (dist_pos.mpr (hx.1.ne diff)) (h_pos hn))
        ((div_lt_iff₀ (h_pos hn)).mpr near)
    _ ≤ ∑ p, cost p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => e.nonneg hx _ _)
    _ = ∑ i, ∑ j, residual x W i j := by rw [Fintype.sum_prod_type]
    _ ≤ A x C := (e.pairBudget hn).trans (sub_le_self _ (by norm_num))


/-- Transfer a competitor upper bound to every minimizer. -/
theorem comparison (x : Ground n) {y : Config n} (hy : Feasible y)
    {G : ℝ} (comp : remainder y C ≤ G * n) (hn : 0 < n) :
    A x.val C ≤ (G+1)*√(n : ℝ) := by
  have hi : remainder x.val C ≤ G * n := by
    unfold remainder at comp ⊢
    linarith only [comp, x.property.2 y hy]
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have root : (1 : ℝ) ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt one
  have iden : h n * (G*n) = G * √(n : ℝ) := by
    unfold h
    have pos : 0 < √(n : ℝ) := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity), mul_comm]
  unfold A
  linarith only [mul_le_mul_of_nonneg_left hi (h_pos hn).le, iden, root]

end Thomson.Kernel
