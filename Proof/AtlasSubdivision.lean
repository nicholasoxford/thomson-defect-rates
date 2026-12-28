module

public import AtlasDyadicChain
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! # Uniform subdivision with a bounded number of period changes -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

structure Subdivision (s w : ℝ) where
  count : ℕ
  len : ℝ
  pos : 0 < count
  bot : w ≤ len
  top : len ≤ 2*w
  fit : count*len = s

namespace Subdivision
variable {s w : ℝ}

def byFloor (hw : 0 < w) (le : w ≤ s) : Subdivision s w := by
  let m := ⌊s/w⌋₊
  have pos : 0 < m := Nat.floor_pos.mpr ((one_le_div hw).mpr le)
  have pm : (1:ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt pos
  have mp : 0 < (m:ℝ) := by positivity
  refine ⟨m,s/m,pos,?_,?_,mul_div_cancel₀ s mp.ne'⟩
  · rw [le_div_iff₀ mp,mul_comm]
    exact (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (hw.le.trans le) hw.le))
  · have upper : s/w < (m:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_le_iff₀ mp]
    linarith only [(div_lt_iff₀ hw).mp upper,mul_le_mul_of_nonneg_right pm hw.le]

variable (d : Subdivision s w)

def atIndex (i : ℕ) := min i (d.count-1)
def start (i : ℕ) := (d.atIndex i:ℝ)*d.len
def finish (i : ℕ) := d.start i + d.len

theorem valid (i : ℕ) : d.atIndex i < d.count :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt d.pos (by decide))

theorem formula {i : ℕ} (hi : i < d.count) : d.start i = (i:ℝ)*d.len := by
  unfold start atIndex
  rw [min_eq_left (Nat.le_sub_one_of_lt hi)]

theorem initial : d.start 0 = 0 := by rw [d.formula d.pos]; simp

theorem consecutive {i : ℕ} (hi : i+1 < d.count) : d.finish i = d.start (i+1) := by
  rw [finish,d.formula (Nat.lt_of_succ_lt hi),d.formula hi,Nat.cast_add,Nat.cast_one]
  ring

theorem final : d.finish (d.count-1) = s := by
  rw [finish, d.formula (Nat.sub_lt d.pos (by decide)), Nat.cast_sub (Nat.succ_le_of_lt d.pos),
    Nat.cast_one,sub_mul,one_mul,sub_add_cancel,d.fit]

theorem bounds (hw : 0 < w) (i : ℕ) :
    0 ≤ d.start i ∧ d.start i ≤ d.finish i ∧ d.finish i ≤ s := by
  have dp := hw.trans_le d.bot
  refine ⟨mul_nonneg (by positivity) dp.le,le_add_of_nonneg_right dp.le,?_⟩
  have a : (d.atIndex i:ℝ)+1 ≤ d.count := by exact_mod_cast Nat.succ_le_of_lt (d.valid i)
  rw [finish,start]
  apply le_trans _ d.fit.le
  linarith only [mul_le_mul_of_nonneg_right a dp.le]

theorem count_bound (hw : 0 < w) : (d.count:ℝ) ≤ s/w :=
  (le_div_iff₀ hw).mpr ((mul_le_mul_of_nonneg_left d.bot (Nat.cast_nonneg _)).trans_eq d.fit)

end Subdivision
end Thomson.Competitor.Cylinder

