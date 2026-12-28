module

public import Hexagon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! A real-variable proof of divergence. This version needs only one fixed
dyadic multiplier for each putative upper bound on the normalized count.
It avoids rounding the shell estimate to integer exponents. -/
noncomputable section
namespace Thomson

open Filter Topology Real

theorem sqrt_infty : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem h_zero : Tendsto h atTop (𝓝 0) := sqrt_infty.inv_tendsto_atTop

theorem h_pos {n : ℕ} (hn : 0 < n) : 0 < h n := by unfold h; positivity

def excess (r t : ℝ) := max 1 (r*t)

def shellError (r t η w : ℝ) :=
  min (√t) (η + t^2) / √w + w * √w + (η + t^2) * √(r*w)

def dilation (H : ℝ) (j : ℕ) := H * 2^(j+1)

/-- The analytic input to the lower bound. The radial count R is the number
of actual failures, and h = N^(-1/2). c includes the constant from α.
A fixed multiplier is allowed to have its own starting size N. -/
def ShellEstimate : Prop :=
  ∃ c H δ : ℝ, 0 < c ∧ 0 < H ∧ 0 < δ ∧
    ∀ j : ℕ, ∀ᶠ n in atTop, ∀ (x : Ground n) (η : ℝ), 0 < η → η ≤ δ →
      let r : ℝ := R n x η
      let d := excess r (h n)
      d * h n ≤ δ →
      c ≤ d * √d * shellError r (h n) η (dilation H j * h n)

/-- A majorant independent of the configuration in the putative bounded regime. -/
def majorant (M L t η : ℝ) :=
  M * √M * (1 / √L + (L*t) * √(L*t) + (η + t^2) * √(M*L))

theorem shell_majorant {r t η M L : ℝ} (ht : 0 < t)
    (he : 0 < η) (hL : 0 < L) (hd : excess r t ≤ M) :
    excess r t * √(excess r t) * shellError r t η (L*t) ≤ majorant M L t η := by
  have hM := (le_max_left 1 (r*t)).trans hd
  have hD : 0 < excess r t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : min (√t) (η + t^2) / √(L*t) ≤ 1 / √L := by
    rw [Real.sqrt_mul hL.le, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul, mul_comm (√L)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
  have h2 : r * (L*t) ≤ M * L := by
    rw [mul_comm L, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right 1 (r*t)).trans hd) hL.le
  have nonneg : 0 ≤ shellError r t η (L*t) := by
    unfold shellError
    positivity
  unfold majorant
  apply mul_le_mul _ _ nonneg (by positivity)
  · exact mul_le_mul hd (Real.sqrt_le_sqrt hd) (by positivity) (by linarith)
  · exact add_le_add (add_le_add h1 (le_refl _)) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt h2) (by positivity))


theorem majorant_limit (M L : ℝ) {η : ℕ → ℝ} {a : ℝ}
    (he : Tendsto η atTop (𝓝 a)) :
    Tendsto (fun n => majorant M L (h n) (η n)) atTop (𝓝 (majorant M L 0 a)) := by
  have hcont : Continuous (fun z : ℝ × ℝ => majorant M L z.1 z.2) := by
    unfold majorant
    fun_prop
  exact (hcont.tendsto (0, a)).comp (h_zero.prodMk_nhds he)

theorem choose_dilation {c H : ℝ} (hc : 0 < c) (hH : 0 < H) (M : ℝ) :
    ∃ j, majorant M (dilation H j) 0 0 < c := by
  have grow : Tendsto (dilation H) atTop atTop := by
    have grow2 := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    exact (grow2.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hH
  have lim := ((Real.tendsto_sqrt_atTop.comp grow).const_div_atTop 1).const_mul (M * √M)
  have hlim : Tendsto (fun j => majorant M (dilation H j) 0 0) atTop (𝓝 0) := by
    simpa [majorant, Function.comp_def] using lim
  exact (hlim.eventually (gt_mem_nhds hc)).exists

/-- Fixed positive tolerance with an arbitrarily large eventual lower constant.
This statement has no dependence on any choice of a sequence of minimizers. -/
def Lower : Prop :=
  ∀ A : ℝ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n in atTop, ∀ x : Ground n, A < (K n x η : ℝ) * h n


theorem ShellEstimate.lower (hs : ShellEstimate) : Lower := by
  obtain ⟨c, H, δ, hc, hH, hδ, shell⟩ := hs
  intro A
  let M := max 1 A
  obtain ⟨j, small⟩ := choose_dilation hc hH M
  let L := dilation H j
  have hL : 0 < L := by unfold L dilation; positivity
  have cont : Continuous (fun η => majorant M L 0 η) := by unfold majorant; fun_prop
  have smallTol : ∀ᶠ k in atTop, majorant M L 0 (h k) < c :=
    ((cont.tendsto 0).comp h_zero).eventually (gt_mem_nhds small)
  obtain ⟨k, hsmall, hkδ, hk⟩ :=
    (smallTol.and ((h_zero.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))).exists
  refine ⟨h k, h_pos hk, ?_⟩
  have smallN : ∀ᶠ n in atTop, majorant M L (h n) (h k) < c :=
    (majorant_limit M L (η := fun _ => h k) tendsto_const_nhds).eventually (gt_mem_nhds hsmall)
  have smallD : ∀ᶠ n in atTop, M * h n < δ :=
    (h_zero.const_mul M).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [shell j, smallD, smallN, eventually_gt_atTop 0] with n estimate dBound upper hn
  intro x
  by_contra! bounded
  have hd : excess (R n x (h k) : ℝ) (h n) ≤ M := by
    have hR : (R n x (h k) : ℝ) ≤ (K n x (h k) : ℝ) :=
      Nat.cast_le.mpr (radial_le_hex x (h_pos hk).le)
    exact max_le_max le_rfl ((mul_le_mul_of_nonneg_right hR (h_pos hn).le).trans bounded)
  have lower := estimate x (h k) (h_pos hk) hkδ.le
    ((mul_le_mul_of_nonneg_right hd (h_pos hn).le).trans dBound.le)
  exact not_lt_of_ge (lower.trans (shell_majorant (h_pos hn) (h_pos hk) hL hd)) upper

end Thomson
