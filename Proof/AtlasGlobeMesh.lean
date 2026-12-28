module

public import AtlasWireDepth
public import AtlasCutUnion

@[expose] public section

/-!
# A uniform mesh for all sufficiently large populations

A fixed initial spacing divides both 8 and 3/2. Inside each root the
level is chosen by powers of sixteen so that h ≤ s⁴ < 16h. The initial
spacing and all cost constants are independent of the population.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe
open Real CommonSide

def spacing (m : ℕ) := 1/(2*((m:ℝ)+1))

theorem spacing_pos (m : ℕ) : 0 < spacing m := by unfold spacing; positivity

theorem spacing_small (m : ℕ) : spacing m ≤ 1/2 := by
  unfold spacing
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) m])

structure Fixed (m : ℕ) : Prop where
  tiny : spacing m ≤ 1/2000000
  step : edgeFactor*(spacing m)^2 ≤ 1/16

theorem fixed_exists : ∃ m : ℕ, Fixed m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1000000 (4*edgeFactor))
  obtain ⟨big,budget⟩ := max_lt_iff.mp hm
  refine ⟨m,?_,?_⟩
  · unfold spacing
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [big])
  · rw [spacing,div_pow,one_pow,←mul_div_assoc]
    rw [div_le_iff₀ (by positivity)]
    linarith only [big,budget,sq_nonneg (m:ℝ)]

structure Mesh (m n : ℕ) where
  fixed : Fixed m
  size : 0 < n
  level : ℕ
  fine : 1/radius n ≤ (spacing m/2^level)^4
  coarse : (spacing m/2^level)^4 < 16*(1/radius n)
  small : 2000*(1+Chord.size)^2*(1/radius n) ≤ 1

variable {m n : ℕ}

theorem Fixed.mesh_exists (h : Fixed m) (hn : 0 < n)
    (hr : max (1/(spacing m)^4) (2000*(1+Chord.size)^2) ≤ radius n) :
    Nonempty (Mesh m n) := by
  have pos := spacing_pos m
  have r := radius_pos hn
  obtain ⟨low,high⟩ := max_le_iff.mp hr
  have lower : 1 ≤ (spacing m)^4*radius n := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp low
  obtain ⟨l,a,b⟩ := exists_nat_pow_near lower (by norm_num : (1:ℝ) < 16)
  have pow : ((2:ℝ)^l)^4 = 16^l := by
    rw [←pow_mul,mul_comm l,pow_mul,show (2:ℝ)^4 = 16 by norm_num]
  refine ⟨⟨h,hn,l,?_,?_,?_⟩⟩
  · rw [div_pow,pow,div_le_div_iff₀ r (by positivity),one_mul]
    exact a
  · rw [pow_succ (16:ℝ) l] at b
    rw [div_pow,pow,←mul_div_assoc,div_lt_div_iff₀ (by positivity) r]
    linarith only [b]
  · rw [←mul_div_assoc,mul_one,div_le_iff₀ r,one_mul]
    exact high

theorem Fixed.eventually_mesh (h : Fixed m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nonempty (Mesh m n) := by
  let B := max (1/(spacing m)^4) (2000*(1+Chord.size)^2)
  obtain ⟨N,hN⟩ := exists_nat_gt ((B*scale)^2)
  refine ⟨N+1,fun n hn => h.mesh_exists (by omega) ?_⟩
  have le : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  rw [radius,le_div_iff₀ scale_pos]
  exact le_sqrt_of_sq_le (hN.le.trans le)

theorem eventually_mesh :
    ∃ m N : ℕ, ∀ n : ℕ, N ≤ n → Nonempty (Mesh m n) :=
  fixed_exists.elim fun m h => ⟨m,h.eventually_mesh⟩

namespace Mesh

variable (g : Mesh m n)

def h (_g : Mesh m n) := 1/radius n
def s := spacing m/2^g.level

theorem scale : g.h*radius n = 1 := one_div_mul_cancel (radius_pos g.size).ne'

theorem pos : 0 < g.h := div_pos zero_lt_one (radius_pos g.size)
theorem side : 0 < g.s := div_pos (spacing_pos m) (by positivity)

theorem tiny : g.s ≤ 1/2000000 :=
  (div_le_self (spacing_pos m).le (one_le_pow₀ (by norm_num))).trans g.fixed.tiny

theorem bulk : g.s^2 ≤ 4*√g.h := by
  apply (sq_le_sq₀ (sq_nonneg _) (by positivity : 0 ≤ 4*√g.h)).mp
  rw [mul_pow,sq_sqrt g.pos.le,←pow_mul]
  exact (show g.s^4 < 16*g.h from g.coarse).le.trans_eq (by norm_num)

def levelAt (a : DyadicSquare) (reg : a.Regular) (width : a.side = spacing m) :
    DyadicLevel :=
  ⟨a,reg,g.level,g.s,by rw [width]; rfl,g.tiny,g.h,g.pos,g.fine,g.small,
    by rw [width]; exact g.fixed.step⟩

end Mesh
end Thomson.Competitor.Cylinder.Globe
