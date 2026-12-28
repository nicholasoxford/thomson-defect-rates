module

public import Cutoff
public import CompactSpatial
public import AbelDiagonal

@[expose] public section

/-! The degree-seven cutoff and a rotationally averaged compact correction.
The Fourier decay of the discarded tail remains a separate input. -/
noncomputable section
namespace Thomson.Email
open Set Filter Topology Real AnalyticEnergy

def fee (n : ℕ) := (1/1000000:ℝ)*(h n)^2
def compact (Φ : ℝ → ℝ) (n : ℕ) (r : ℝ) :=
  Φ r - tail Φ n r - fee n * Qspace r

theorem fee_nonneg (n : ℕ) : 0 ≤ fee n := by unfold fee; positivity

theorem fee_zero : Tendsto fee atTop (𝓝 0) := by
  unfold fee; simpa using (h_zero.pow 2).const_mul ((1:ℝ)/1000000)

theorem sqrt_large : ∀ᶠ n : ℕ in atTop, 6.4 ≤ √(n:ℝ) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (6.4:ℝ))

variable {C : ℝ} {Φ : ℝ → ℝ} {n : ℕ}

theorem compact_near (large : 6.4 ≤ √(n:ℝ)) (r : ℝ) (near : r ≤ 6.4) :
    Φ r - (if r ≤ √2 then fee n else 0) ≤ compact Φ n r := by
  rw [compact, tail_off (near.trans large),sub_zero]
  apply sub_le_sub_left
  split
  · exact mul_le_of_le_one_right (fee_nonneg _) (Qspace_range _).2
  · next off => rw [Qspace_off (lt_of_not_ge off),mul_zero]

theorem compact_off (large : 6.4 ≤ √(n:ℝ)) {r : ℝ} (far : √(n:ℝ)+1 ≤ r) :
    compact Φ n r = 0 := by
  have root : √(2:ℝ) ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [compact,tail_eq far,Qspace_off (by linarith only [large,far,root] : √2 < r)]
  ring


theorem compact_nn (P : Deficit C) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 0 < r → 0 ≤ compact P.Φ n r := by
  have hp := P.pos
  filter_upwards [sqrt_large,fee_zero.eventually (ge_mem_nhds
      (by positivity : (0:ℝ) < P.β/2))] with n large tiny
  intro r hr
  by_cases near : r ≤ 6.4
  · exact (mul_nonneg (by positivity : 0 ≤ P.β/2) (sq_nonneg _)).trans
      ((P.after_correction hr near tiny).trans (compact_near large r near))
  · have root : √(2:ℝ) ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    rw [compact,Qspace_off (by linarith only [near,root] : √2 < r),mul_zero,sub_zero]
    exact sub_nonneg.mpr (tail_le n (P.nonneg r hr))

def TailDecay (Φ : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s →
    |hankel (tail Φ n) s| * (1+s^2)^2 ≤ B * (h n)^3

theorem TailDecay.small (decay : TailDecay Φ) :
    ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s →
      |hankel (tail Φ n) s| ≤ fee n * (1/(60*(1+s^2)^2)) := by
  obtain ⟨B,_,bound⟩ := decay
  have small : Tendsto (fun n => B * h n) atTop (𝓝 0) := by simpa using h_zero.const_mul B
  filter_upwards [bound,small.eventually (ge_mem_nhds (by norm_num :
    (0:ℝ) < 1/60000000))] with n bd ss
  intro s hs
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),fee]
  linarith only [bd s hs,mul_le_mul_of_nonneg_right ss (sq_nonneg (h n))]
end Thomson.Email
