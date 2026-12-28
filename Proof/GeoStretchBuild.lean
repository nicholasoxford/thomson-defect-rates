module

public import GeoSpinBounds

@[expose] public section

/-!
# Assembling the shell tensors

The unscaled sum and its row divergence determine one global smooth velocity.
Each shell uses the same velocity. The smallness condition is required only
on the sum, and the velocity bound is required only on nonzero shells.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellField
open StrainProduct Real Spherical Spherical.Zonal RoundCenter

def base (V : ℕ → AngularTensor) (j : ℕ) (p : Center) (a : Fin 3 × Fin 3) :=
  ∑ i ∈ Finset.range (j+1), V i a p

def row (W : AngularTensor) (p : Center) (a : Fin 3) := ∑ b, rotD b (W (a,b)) p

def divergence (V : ℕ → AngularTensor) (j : ℕ) (p : Center) (a : Fin 3) :=
  ∑ i ∈ Finset.range (j+1), row (V i) p a

def build (V : ℕ → AngularTensor) (j : ℕ) : Stretch where
  matrix i a p := -(4*π) * V i a p
  velocity _ a p := recoverSpin (base V j p) (divergence V j p) a

structure Regular (V : ℕ → AngularTensor) (j : ℕ) : Prop where
  mat : ∀ i ≤ j, ∀ a, SpinC1 (V i a)
  deriv : ∀ i ≤ j, ∀ a b, SpinC1 (rotD b (V i (a,b)))
  small : ∀ p a, |base V j p a| ≤ 1/10

private theorem scaleC1 (c : ℝ) {u : Center → ℝ} (d : SpinC1 u) :
    SpinC1 (fun p => c * u p) :=
  SpinC1.of_derivative (continuous_const.mul d.cont) (fun a p => c * rotD a u p)
    (fun a => continuous_const.mul (d.cont_rotD a)) (fun a p => (d.deriv a p).const_mul c)

variable {V : ℕ → AngularTensor} {j : ℕ}

theorem Regular.deriv_eq (d : Regular V j) {i : ℕ} (hi : i ≤ j) (a b : Fin 3) :
    rotD b ((build V j).matrix i (a,b)) = fun p => -(4*π) * rotD b (V i (a,b)) p :=
  funext fun p => (((d.mat i hi (a,b)).deriv b p).const_mul (-(4*π))).deriv

theorem Regular.smooth (d : Regular V j) : (build V j).Smooth j := by
  have ha (a) : SpinC1 (fun p => base V j p a) :=
    SpinC1.sum (F := fun i => V i a) (fun i hi =>
      d.mat i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a)
  have hv (a) : SpinC1 (fun p => divergence V j p a) := by
    refine SpinC1.sum (F := fun i p => row (V i) p a) (fun i hi => ?_)
    exact SpinC1.sum (F := fun b => rotD b (V i (a,b))) fun b _ =>
      d.deriv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a b
  refine ⟨fun i hi a => scaleC1 _ (d.mat i hi a),?_,fun _ _ a =>
    recoverSpin_smooth ha hv d.small a⟩
  intro i hi a b
  rw [d.deriv_eq hi]
  exact scaleC1 _ (d.deriv i hi a b)

theorem Regular.fits (d : Regular V j) {p : Center} {f : Axes} {u : PolarJet}
    (h : base V j p = u.tensor f)
    (hd : ∀ a b, ∑ i ∈ Finset.range (j+1), rotD b (V i (a,b)) p = u.change f a b) :
    (build V j).Fits j p f u := by
  refine ⟨?_,?_,?_⟩
  · intro a
    simp only [build,← Finset.mul_sum]
    exact congrArg (fun s => -(4*π)*s) (congrFun h a)
  · intro a b
    rw [← hd,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [d.deriv_eq (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  · have eq : divergence V j p = fun a => ∑ b, u.change f a b := by
      funext a
      unfold divergence row
      rw [Finset.sum_comm]
      simp only [hd]
    intro i _ _
    change recoverSpin (base V j p) (divergence V j p) = _
    rw [h,eq,u.recovery]

theorem Regular.line (d : Regular V j) {i : ℕ} (hi : i ≤ j) (a : Fin 3) (p : Center) :
    ((build V j).fields j).line i a p = 4*π * row (V i) p a := by
  unfold LocalFields.line driver negDiv Stretch.fields row
  simp only [d.deriv_eq hi,Finset.sum_neg_distrib,← Finset.mul_sum,add_zero,neg_mul,neg_neg]

private theorem components {ι : Type} [Fintype ι] (W : ι → Center → ℝ)
    (card : Fintype.card ι ≤ 9) {p : Center} {r D s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (bound : ∀ a, r * |W a p| ≤ D * √s) :
    componentSq W p ≤ 9*D^2*s/r^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hr),componentSq,Finset.sum_mul]
  calc
    _ ≤ ∑ _ : ι, D^2*s := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) (bound a) 2
      rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt hs,mul_comm] at h
      exact h
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc 9]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

def boundConstant (K : ℝ) := 9*((4*π+4)*K)^2

theorem constant_one {K : ℝ} (hk : 1 ≤ K) : 1 ≤ boundConstant K := by
  have aux : 1 ≤ (4*π+4)*K :=
    one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_pos]) hk
  have h : 1 ≤ ((4*π+4)*K)^2 := one_le_pow₀ aux
  unfold boundConstant
  linarith only [h]

variable {n : ℕ} {g : Ground n} {t z K : ℝ}

structure Sizes (V : ℕ → AngularTensor) (g : Ground n) (t z : ℝ) (j : ℕ) (K : ℝ) : Prop where
  value : ∀ i ≤ j, ∀ p a, |V i a p| ≤ K * √(density g t z j i p)
  gradient : ∀ i ≤ j, ∀ p a,
    radius z i * |row (V i) p a| ≤ K * √(density g t z j i p)
  total : ∀ i ≤ j, ∀ p, (∃ a, V i a p ≠ 0) → ∀ a,
    radius z i * |divergence V j p a| ≤ K * √(density g t z j i p)

theorem Regular.bounds (d : Regular V j) (hz : 0 < z) (hk : 0 ≤ K)
    (b : Sizes V g t z j K) : (build V j).Bounds g t z j (boundConstant K) := by
  have aux (s : ℝ) : 4*π*(K*√s) ≤ (4*π+4)*K*√s := by
    rw [mul_assoc (4*π+4)]
    exact mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
  refine ⟨d.smooth,?_,?_,?_⟩
  · intro i hi p
    suffices componentSq ((build V j).matrix i) p ≤
        boundConstant K * density g t z j i p / (1:ℝ)^2 by simpa using this
    refine components _ (by simp) one_pos (Stretch.density_nn _ _ _ _ _ _) fun a => ?_
    simp only [build,one_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 4*π)]
    exact (mul_le_mul_of_nonneg_left (b.value i hi p a) (by positivity)).trans (aux _)
  · intro i hi p
    refine components _ (by simp) (by unfold radius; positivity)
      (Stretch.density_nn _ _ _ _ _ _) fun a => ?_
    rw [d.line hi,abs_mul,abs_of_pos (by positivity : 0 < 4*π),mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (b.gradient i hi p a) (by positivity)).trans (aux _)
  · intro i hi p ne
    have act : ∃ a, V i a p ≠ 0 := by
      by_contra! h
      apply ne
      funext a
      simp only [Stretch.atPoint,build,h,mul_zero,Pi.zero_apply]
    have hr : 0 < radius z i := by unfold radius; positivity
    refine components _ (by simp) hr (Stretch.density_nn _ _ _ _ _ _) fun a => ?_
    apply (recoverSpin_bound hr.le (d.small p) (b.total i hi p act) a).trans
    rw [mul_assoc (4*π+4)]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_pos]) (by positivity)

end Thomson.DyadicGeo.ShellField
