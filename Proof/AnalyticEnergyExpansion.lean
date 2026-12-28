module

public import AnalyticEnergy
public import Energy

@[expose] public section

/-!
# From integral coefficient inequalities to the finite spherical energy estimate

A real orthonormal family satisfying the addition formula supplies the
unit vectors of the required dimensions. The series convergence in the
energy argument follows from continuity and nonnegative integral
coefficients, independently of a convergence assumption on that family.
-/
noncomputable section
namespace Thomson.AnalyticEnergy
open MeasureTheory Real Set Legendre RoundCenter Spherical
attribute [local instance] sphMeas sphBor

variable {ι : Type} [DecidableEq ι] (M : Modes ι)

/-- The addition and orthogonality identities force the level sizes. -/
theorem cardinality (j : ℕ) : (M.level j).card = 2*j+1 := by
  have hi (i : ι) : Integrable (fun x => M.Y i x * M.Y i x) round :=
    integrable ((M.cont i).mul (M.cont i))
  have he := integral_finsetSum (M.level j) (fun i _ => hi i)
  simp only [M.addition, height_self, L_one, mul_one, integral_const, probReal_univ,
    one_smul, M.orth, ite_true, Finset.sum_const, nsmul_eq_mul] at he
  exact_mod_cast he.symm

def index (ℓ : ℕ) : (M.level (ℓ+1)) ≃ Fin (2*ℓ+3) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cardinality]; omega)

def vector (ℓ : ℕ) (x : Center) : EuclideanSpace ℝ (Fin (2*ℓ+3)) :=
  WithLp.toLp 2 (fun i => M.Y ((index M ℓ).symm i) x / √(2*((ℓ+1:ℕ):ℝ)+1))

theorem vector_dot (ℓ : ℕ) (x y : Center) :
    inner ℝ (vector M ℓ x) (vector M ℓ y) = L (ℓ+1) (height x y) := by
  have hp : 0 < 2*((ℓ+1:ℕ):ℝ)+1 := by positivity
  have he := (index M ℓ).symm.sum_comp
    (fun i => M.Y i x * M.Y i y)
  simp only [vector, PiLp.inner_apply, Real.inner_apply,
    div_mul_div_comm, Real.mul_self_sqrt hp.le, ← Finset.sum_div]
  rw [he, Finset.sum_coe_sort (M.level (ℓ+1)) (fun i => M.Y i x * M.Y i y), M.addition]
  exact mul_div_cancel_left₀ _ hp.ne'

theorem vector_norm (ℓ : ℕ) (x : Center) : ‖vector M ℓ x‖ = 1 := by
  have he := vector_dot M ℓ x x
  rw [real_inner_self_eq_norm_sq, height_self, L_one] at he
  nlinarith [norm_nonneg (vector M ℓ x)]

variable {n : ℕ} {C c : ℝ} {x : Config n} {W f : ℝ → ℝ} {m : ℕ} {z : Center}

/-- The coefficient and diagonal estimates enter at their original scales.
The factor of a half in each is needed to get C as the energy coefficient. -/
theorem constant_bound (hn : 0 < n) {b d : ℝ} (hb : 1 - h n * C / 2 ≤ b)
    (hd : d ≤ (C / 2 + (1/1000000) * (h n)^2) / h n) :
    (n:ℝ)^2 - C * n * √(n:ℝ) - (1/1000000) / h n ≤ b * (n:ℝ)^2 - d * n := by
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)))
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have eq := Real.sq_sqrt (Nat.cast_nonneg n)
  unfold h
  apply le_of_eq
  field_simp
  grind

/-- The chord profile is evaluated only in its physical range.
The removable value at d = 0 is the diagonal of the continuous profile. -/
def transferExpansion (hx : Feasible x) (hn : 0 < n)
    (hf : ContinuousOn f (Icc (-1) 1))
    (hw : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1 - d^2/2) = d⁻¹ - W (d / h n) / h n)
    (wp : ∀ r : ℝ, 0 < r → 0 ≤ W r)
    (hp : ∀ j, 0 ≤ coeff z f j)
    (cp : 0 < c) (ret : ∀ j : ℕ, 0 < j → j ≤ m → c ≤ coeff z f j)
    (hb : 1 - h n * C / 2 ≤ coeff z f 0)
    (hd : f 1 ≤ (C / 2 + (1/1000000) * (h n)^2) / h n) :
    Kernel.Expansion x W C c m where
  v := fun ℓ i => vector M ℓ ⟨x i, hx.2 i⟩
  b := fun ℓ => coeff z f (ℓ+1)
  b₀ := coeff z f 0
  diag := f 1
  positive := cp
  wpos := wp
  bpos := fun ℓ => hp (ℓ+1)
  retained := fun ℓ hl => ret (ℓ+1) (by omega) hl
  constant := constant_bound hn hb hd
  expansion := by
    intro i j
    let p : Center := ⟨x i, hx.2 i⟩
    let q : Center := ⟨x j, hx.2 j⟩
    have series := reconstruction M hf hp (fun _ => rfl) (height_bounds p q)
    have shifted := ((hasSum_nat_add_iff' 1).mpr series).mul_left (h n)
    simp only [Finset.sum_range_one, L, mul_one, ← mul_assoc] at shifted
    simp only [vector_dot]
    have eq : Kernel.tailValue x W (coeff z f 0) (f 1) i j =
        h n * (f (height p q) - coeff z f 0) := by
      by_cases e : i = j
      · subst j
        simp [p,q,Kernel.tailValue,Kernel.residual,height_self]
      · have dist2 : dist (x i) (x j)^2 = 1^2 - 2*inner ℝ (x i) (x j) + 1^2 := by
          rw [dist_eq_norm, norm_sub_sq_real, hx.2 i, hx.2 j]
        have ht : height p q = 1 - dist (x i) (x j)^2/2 := by
          change inner ℝ (x i) (x j) = _
          linarith only [dist2]
        have du := dist_le_norm_add_norm (x i) (x j)
        rw [hx.2 i, hx.2 j] at du
        have hpos := h_pos hn
        rw [ht, hw _ (dist_pos.mpr (hx.1.ne e)) (by linarith only [du])]
        simp only [Kernel.tailValue,Kernel.residual,ite_eq_right e]
        field_simp
        ring
    rw [eq]
    exact shifted

end Thomson.AnalyticEnergy
