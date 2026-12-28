module

public import HankelPlane

@[expose] public section

/-! The compact cutoff on the spatial side of the planar transfer.
The removed tail is a bounded multiple of a mass-integrable profile. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter

def ramp (t : ℝ) :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 35*t^4-84*t^5+70*t^6-20*t^7

def tail (Φ : ℝ → ℝ) (n : ℕ) (r : ℝ) := ramp (r-√(n:ℝ)) * Φ r

theorem ramp_zero {t : ℝ} (le : t ≤ 0) : ramp t = 0 := by
  rw [ramp,ite_eq_left le]

theorem ramp_one {t : ℝ} (le : 1 ≤ t) : ramp t = 1 := by
  rw [ramp,ite_eq_right (by linarith : ¬ t ≤ 0),ite_eq_left le]

theorem ramp_range (t : ℝ) : ramp t ∈ Icc (0:ℝ) 1 := by
  rcases le_or_gt t 0 with lo | lo
  · rw [ramp_zero lo]
    exact ⟨le_rfl,zero_le_one⟩
  rcases le_or_gt 1 t with hi | hi
  · rw [ramp_one hi]
    exact ⟨zero_le_one,le_rfl⟩
  rw [ramp,ite_eq_right lo.not_ge,ite_eq_right hi.not_ge]
  have d : 0 < 1-t := sub_pos.mpr hi
  constructor
  · rw [show 35*t^4-84*t^5+70*t^6-20*t^7 =
      t^4*(1+4*(1-t)+10*(1-t)^2+20*(1-t)^3) by ring]
    positivity
  · rw [← sub_nonneg, show 1-(35*t^4-84*t^5+70*t^6-20*t^7) =
      (1-t)^4*(1+4*t+10*t^2+20*t^3) by ring]
    positivity

theorem ramp_cont : Continuous ramp := by
  let u (t : ℝ) := max 0 (min t 1)
  have cu : Continuous u := continuous_const.max (continuous_id'.min continuous_const)
  have eq : ramp = fun t => 35*(u t)^4-84*(u t)^5+70*(u t)^6-20*(u t)^7 := by
    funext t
    rcases le_or_gt t 0 with lo | lo
    · have e : u t = 0 := max_eq_left ((min_le_left _ _).trans lo)
      rw [ramp_zero lo,e]
      norm_num
    rcases le_or_gt 1 t with hi | hi
    · have e : u t = 1 := by simp only [u,min_eq_right hi,max_eq_right zero_le_one]
      rw [ramp_one hi,e]
      norm_num
    have e : u t = t := by simp only [u,min_eq_left hi.le,max_eq_right lo.le]
    rw [ramp,ite_eq_right lo.not_ge,ite_eq_right hi.not_ge,e]
  rw [eq]
  fun_prop

variable {Φ : ℝ → ℝ}

theorem tail_mass (hf : massFinite Φ) (n : ℕ) : massFinite (tail Φ n) := by
  have e : (fun r => r*tail Φ n r) =
      fun r => ramp (r-√(n:ℝ)) * (r*Φ r) := by
    funext r
    rw [tail,mul_left_comm]
  rw [massFinite,e]
  refine Integrable.bdd_mul (c := 1) hf
    (ramp_cont.comp (continuous_id'.sub continuous_const)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro r
  change ‖ramp (r-√(n:ℝ))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (ramp_range _).1]
  exact (ramp_range _).2

theorem tail_off {n : ℕ} {r : ℝ} (le : r ≤ √(n:ℝ)) : tail Φ n r = 0 := by
  rw [tail,ramp_zero (sub_nonpos.mpr le),zero_mul]

theorem tail_le (n : ℕ) {r : ℝ} (nn : 0 ≤ Φ r) : tail Φ n r ≤ Φ r :=
  mul_le_of_le_one_left nn (ramp_range _).2

theorem tail_eq {n : ℕ} {r : ℝ} (le : √(n:ℝ)+1 ≤ r) : tail Φ n r = Φ r := by
  rw [tail,ramp_one (by linarith : 1 ≤ r - √(n:ℝ)),one_mul]

end Thomson.Email
