module

public import HeightLaw
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter Filter Topology
attribute [local instance] sphMeas sphBor

open Polynomial

variable {f : Center → ℝ} {z : Center}

theorem moments_power (hf : Continuous f)
    (hz : ∀ n : ℕ, (∫ x, L n (height z x) * f x ∂round) = 0)
    (k n : ℕ) : (∫ x, L n (height z x) * (height z x)^k * f x ∂round) = 0 := by
  induction k generalizing n with
  | zero => simpa using hz n
  | succ k ih =>
    have hu (j : ℕ) : Continuous (fun x => L j (height z x) * (height z x)^k * f x) :=
      (((continuous_L _).comp (height_cont z)).mul ((height_cont z).pow k)).mul hf
    cases n with
    | zero =>
      simpa only [L, pow_succ', one_mul] using ih 1
    | succ n =>
      let a := ((n:ℝ)+2)/(2*n+3)
      let b := ((n:ℝ)+1)/(2*n+3)
      have e (x : Center) :
          L (n+1) (height z x) * height z x ^ (k+1) * f x =
          a * (L (n+2) (height z x) * height z x^k * f x) +
          b * (L n (height z x) * height z x^k * f x) := by
        rw [pow_succ', ← mul_assoc, mul_comm (L _ _) (height z x), mul_L]
        unfold a b
        ring
      simp_rw [e]
      erw [integral_add (integrable ((continuous_const (y := a)).mul (hu (n+2))))
        (integrable ((continuous_const (y := b)).mul (hu n))), integral_const_mul, integral_const_mul,
        ih, ih, mul_zero, mul_zero, add_zero]

theorem moments_poly (hf : Continuous f)
    (hz : ∀ n : ℕ, (∫ x, L n (height z x) * f x ∂round) = 0)
    (p : ℝ[X]) : (∫ x, p.eval (height z x) * f x ∂round) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    simp_rw [eval_add, add_mul]
    erw [integral_add (integrable ((p.continuous.comp (height_cont z)).mul hf))
      (integrable ((q.continuous.comp (height_cont z)).mul hf)), u, v, add_zero]
  | monomial n a =>
    simp_rw [eval_monomial, mul_assoc]
    rw [integral_const_mul]
    have h := moments_power hf hz n 0
    simp only [L, one_mul] at h
    rw [h, mul_zero]


def ramp (c : ℝ) (n : ℕ) (t : ℝ) := min 1 (max 0 (1 + n * (t - c)))

theorem ramp_limit (c t : ℝ) :
    Tendsto (fun n : ℕ => ramp c n t) atTop (𝓝 (if c ≤ t then 1 else 0)) := by
  split_ifs with h
  · have e (n : ℕ) : ramp c n t = 1 := by
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h)
      exact min_eq_left ((le_add_of_nonneg_right hh).trans (le_max_right _ _))
    simp_rw [e]
    exact tendsto_const_nhds
  · have ht : 0 < c-t := sub_pos.mpr (lt_of_not_ge h)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/(c-t)))] with n hn
    have h' : 1 + (n:ℝ)*(t-c) ≤ 0 := by linarith [(div_le_iff₀ ht).mp hn]
    simp [ramp, max_eq_left h']

theorem approx_slice (c : ℝ) :
    ∃ p : ℕ → ℝ[X], (∀ n : ℕ, ∀ t ∈ Icc (-1:ℝ) 1, |(p n).eval t| ≤ 2) ∧
    ∀ t ∈ Icc (-1:ℝ) 1, Tendsto (fun n => (p n).eval t) atTop
      (𝓝 (if c ≤ t then 1 else 0)) := by
  have cont (n : ℕ) : Continuous (ramp c n) := by unfold ramp; fun_prop
  choose p hp using fun n : ℕ => exists_polynomial_near_of_continuousOn
    (-1) 1 (ramp c n) (cont n).continuousOn (1/((n:ℝ)+1)) (by positivity)
  refine ⟨p, ?_, ?_⟩
  · intro n t ht
    have hr : ramp c n t ≤ 1 := min_le_left _ _
    have hl : 0 ≤ ramp c n t := le_min zero_le_one (le_max_left _ _)
    have hu : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    obtain ⟨lo,hi⟩ := abs_lt.mp (hp n t ht)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t ht
    have he : Tendsto (fun n => (p n).eval t - ramp c n t) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [dist_zero_right, Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hp n t ht).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using he.add (ramp_limit c t)


theorem moments_slice (hf : Continuous f)
    (hz : ∀ n : ℕ, (∫ x, L n (height z x) * f x ∂round) = 0)
    (c : ℝ) : (∫ x in slice z c, f x ∂round) = 0 := by
  obtain ⟨p,hp,hl⟩ := approx_slice c
  let g (n : ℕ) (x : Center) := (p n).eval (height z x) * f x
  have hg (n : ℕ) : Continuous (g n) := ((p n).continuous.comp (height_cont z)).mul hf
  have hb : Integrable (fun x => 2 * |f x|) round := integrable (continuous_const.mul hf.abs)
  have lim : Tendsto (fun n => ∫ x, g n x ∂round) atTop
      (𝓝 (∫ x, (slice z c).indicator f x ∂round)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 2 * |f x|)
      (fun n => (hg n).aestronglyMeasurable) hb
    · intro n
      filter_upwards with x
      unfold g
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hp n _ (height_bounds z x)) (abs_nonneg _)
    · filter_upwards with x
      have h := (hl _ (height_bounds z x)).mul_const (f x)
      by_cases hh : c ≤ height z x
      · rw [indicator_of_mem (show x ∈ slice z c from hh)]
        simpa [hh,g] using h
      · rw [indicator_of_notMem (show x ∉ slice z c from hh)]
        simpa [hh,g] using h
  rw [integral_indicator (slice_meas z c)] at lim
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (moments_poly hf hz (p n)).symm))

end Thomson.Spherical
