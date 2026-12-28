module

public import AnalyticEnergyExpansion
public import CircleArea

@[expose] public section

/-!
# From the positive kernel estimate to the measure of uncovered points

We use unnormalized sums, so the function whose second moment is
computed here equals n times the centered polynomial probe on p. 17.
-/
noncomputable section
namespace Thomson.AnalyticEnergy
open MeasureTheory Real Set Legendre RoundCenter Spherical
attribute [local instance] sphMeas sphBor

variable {ι : Type} [DecidableEq ι] (M : Modes ι)

def wave (j : ℕ) (p y : Center) := (2*(j:ℝ)+3) * L (j+1) (height p y)

theorem wave_eq (j : ℕ) (p y : Center) :
    wave j p y = ∑ i ∈ M.level (j+1), M.Y i p * M.Y i y := by
  rw [M.addition, wave, Nat.cast_succ]
  ring

theorem wave_cont (j : ℕ) (p : Center) : Continuous (wave j p) :=
  continuous_const.mul ((continuous_L _).comp (height_cont p))

include M in
theorem wave_orth (j k : ℕ) (p q : Center) :
    (∫ y, wave j p y * wave k q y ∂round) = if j = k then wave j p q else 0 := by
  have hi (i : ι) : Integrable (fun y => M.Y i y * wave k q y) round :=
    integrable ((M.cont i).mul (wave_cont k q))
  have hj (i : ι) (h : i ∈ M.level (j+1)) :
      (∫ y, M.Y i y * wave k q y ∂round) = if j = k then M.Y i q else 0 := by
    have eq := M.combination_mode (M.level (k+1)) (fun i => M.Y i q) i
    simp only [Modes.combination, M.mem, (M.mem i _).mp h, Nat.add_right_cancel_iff] at eq
    simp_rw [mul_comm (M.Y i _),wave_eq M k q]
    exact eq
  have eq := M.integral_combination (M.level (j+1)) (fun i => M.Y i p) (wave k q) hi
  simp only [Modes.combination, ← wave_eq M] at eq
  rw [eq]
  simp_rw [wave_eq M j p q]
  by_cases h : j = k
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hj i hi, ite_eq_left h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [hj i hi, ite_eq_right h, mul_zero]

variable {n m : ℕ} {x : Config n} {W : ℝ → ℝ} {T c b : ℝ} {q : ℕ → ℝ} {Q : ℝ → ℝ}

def signal (p : Fin n → Center) (q : ℕ → ℝ) (j : ℕ) (y : Center) :=
  q j * ∑ i, wave j (p i) y

theorem signal_cont (p : Fin n → Center) (q : ℕ → ℝ) (j : ℕ) :
    Continuous (signal p q j) :=
  continuous_const.mul (continuous_finsetSum _ (fun i _ => wave_cont j (p i)))

include M in
theorem signal_orth (p : Fin n → Center) (q : ℕ → ℝ) (j k : ℕ) :
    (∫ y, signal p q j y * signal p q k y ∂round) =
      if j = k then (q j)^2 * ∑ i, ∑ l, wave j (p i) (p l) else 0 := by
  have hi (i l : Fin n) : Integrable (fun y => wave j (p i) y * wave k (p l) y) round :=
    integrable ((wave_cont j (p i)).mul (wave_cont k (p l)))
  simp only [signal, mul_mul_mul_comm (q j) _ (q k)]
  rw [integral_const_mul]
  conv_lhs => simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [integral_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun l _ => hi i l))]
  simp_rw [integral_finsetSum Finset.univ (fun l _ => hi _ l),wave_orth M]
  by_cases h : j = k
  · subst k
    simp [sq]
  · simp [h]

def centered (p : Fin n → Center) (q : ℕ → ℝ) (m : ℕ) (y : Center) :=
  ∑ j ∈ Finset.range m, signal p q j y

theorem centered_cont (p : Fin n → Center) (q : ℕ → ℝ) (m : ℕ) :
    Continuous (centered p q m) :=
  continuous_finsetSum _ (fun j _ => signal_cont p q j)

include M in
theorem variance (p : Fin n → Center) (q : ℕ → ℝ) (m : ℕ) :
    (∫ y, (centered p q m y)^2 ∂round) =
      ∑ j ∈ Finset.range m, (q j)^2 * ∑ i, ∑ l, wave j (p i) (p l) := by
  have hi (j k : ℕ) : Integrable (fun y => signal p q j y * signal p q k y) round :=
    integrable ((signal_cont p q j).mul (signal_cont p q k))
  conv_lhs => simp only [centered, sq, Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [integral_finsetSum _ (fun k _ => hi j k)]
  simp only [signal_orth M,Finset.sum_ite_eq, hj, ite_true]

theorem hole_variance (hx : Feasible x) (hn : 0 < n) (mean : 1/100 ≤ b)
    (poly : ∀ t ∈ Icc (-1:ℝ) 1, Q t = b + ∑ j ∈ Finset.range m,
      ((2*(j:ℝ)+3)*q j) * L (j+1) t)
    (sign : ∀ t ∈ Icc (-1:ℝ) 1, (305/100*h n)^2 < 2-2*t → Q t ≤ 0) :
    round.real (CircleSix.holes x) * ((n:ℝ)/100)^2 ≤
      ∫ y, (centered (fun i => ⟨x i,hx.2 i⟩) q m y)^2 ∂round := by
  let p : Fin n → Center := fun i => ⟨x i,hx.2 i⟩
  have test (y : Center) (hy : y ∈ CircleSix.holes x) : centered p q m y ≤ -((n:ℝ)/100) := by
    have neg (i : Fin n) : ∑ j ∈ Finset.range m, q j * wave j (p i) y ≤ -(1/100 : ℝ) := by
      have cond : (305/100*h n)^2 < 2-2 * height (p i) y := by
        rw [height, ← CapLip.dist_sq]
        exact (sq_lt_sq₀ (by have := h_pos hn; positivity) dist_nonneg).mpr (hy i)
      have hi := sign _ (height_bounds (p i) y) cond
      rw [poly _ (height_bounds (p i) y)] at hi
      simp_rw [wave, ← mul_assoc, mul_comm (q _)] 
      linarith only [hi,mean]
    unfold centered signal
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun i _ => neg i)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have lower : Integrable ((CircleSix.holes x).indicator (fun _ => ((n:ℝ)/100)^2)) round :=
    (integrable_const _).indicator (CircleSix.holes_measurable _)
  have upper : Integrable (fun y => (centered p q m y)^2) round :=
    integrable ((centered_cont p q m).pow 2)
  have cmp := integral_mono lower upper (by
    intro y
    by_cases hy : y ∈ CircleSix.holes x
    · rw [indicator_of_mem hy]
      have k := test y hy
      nlinarith only [k,Nat.cast_nonneg (α := ℝ) n]
    · rw [indicator_of_notMem hy]
      exact sq_nonneg _)
  rw [integral_indicator_const _ (CircleSix.holes_measurable x),smul_eq_mul] at cmp
  exact cmp

include M in
theorem holes_bound (hx : Feasible x) (hn : 0 < n) (e : Kernel.Expansion x W T c m)
    (align : ∀ (j : ℕ) (i k : Fin n),
      inner ℝ (e.v j i) (e.v j k) = L (j+1) (inner ℝ (x i) (x k)))
    (size : (m:ℝ) ≤ 2 / h n) (mean : 1/100 ≤ b) (bd : ∀ j < m, |q j| ≤ 3)
    (poly : ∀ t ∈ Icc (-1:ℝ) 1, Q t = b + ∑ j ∈ Finset.range m,
      ((2*(j:ℝ)+3)*q j) * L (j+1) t)
    (sign : ∀ t ∈ Icc (-1:ℝ) 1, (305/100*h n)^2 < 2-2*t → Q t ≤ 0) :
    (n:ℝ)*round.real (CircleSix.holes x) ≤ 450000 / c * Kernel.A x T := by
  let p : Fin n → Center := fun i => ⟨x i,hx.2 i⟩
  have hp := h_pos hn
  have hle : h n ≤ 1 := by
    have u : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [Trade.scale_eq hn, mul_le_mul_of_nonneg_left u (sq_nonneg (h n)),hp]
  have factor (j : ℕ) (hj : j < m) : h n * (q j)^2 * (2*(j:ℝ)+3) ≤ 45 := by
    have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
    have cutoff := mul_le_mul_of_nonneg_right hj' hp.le
    have lim : h n * (2*(j:ℝ)+3) ≤ 5 := by
      linarith only [hle,cutoff,(le_div_iff₀ hp).mp size]
    have qs : (q j)^2 ≤ 9 := by nlinarith [abs_le.mp (bd j hj)]
    rw [mul_right_comm]
    exact (mul_le_mul lim qs (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have tail (j : ℕ) :
      ∑ i, ∑ k, wave j (p i) (p k) = (2*(j:ℝ)+3) * Kernel.mode e.v j := by
    rw [Kernel.mode, ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, align, wave, height, Finset.mul_sum, p]
  have cmp : h n * (round.real (CircleSix.holes x) * ((n:ℝ)/100)^2) ≤
      45 * ∑ j ∈ Finset.range m, Kernel.mode e.v j := by
    refine (mul_le_mul_of_nonneg_left (hole_variance hx hn mean poly sign) hp.le).trans ?_
    rw [variance M p, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [tail, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor j (Finset.mem_range.mp hj)) (sq_nonneg _)
  have paid : h n*c * ∑ j ∈ Finset.range m, Kernel.mode e.v j ≤ Kernel.A x T := by
    have nonneg : 0 ≤ ∑ i, ∑ k, Kernel.residual x W i k :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => e.nonneg hx i k
    linarith only [e.budget hn,nonneg]
  rw [div_mul_eq_mul_div, le_div_iff₀ e.positive]
  have scale := Trade.scale_eq hn
  calc
    _ = (h n * (round.real (CircleSix.holes x) * ((n:ℝ)/100)^2)) * (10000*h n*c) := by
      linear_combination -(n:ℝ) * round.real (CircleSix.holes x) * c * scale
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right cmp
        (by have := e.positive; positivity : 0 ≤ 10000*h n*c),paid]

end Thomson.AnalyticEnergy
