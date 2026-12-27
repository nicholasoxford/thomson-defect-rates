module

public import SphericalCrystallization.External.Triangular.Signs.Signs10
public import SphericalCrystallization.External.Triangular.Signs.Signs11
public import SphericalCrystallization.External.Triangular.Signs.DeletedAccuracy

/-!
# Quantitative margins for the transformed triangular interpolant

Use the numerical polynomial certificates before the upstream comparison
discards their slack. The deleted second quotient has the same lower
bound after subtracting the certified error, even on an interval that
contains an interpolation node.
-/
@[expose] public section

namespace OAI.AtomicTriangular.Construction
open Set OAI.AtomicTriangular.FiniteCertificate

private theorem margin_on_cell {z s m τ C k : ℝ} (hz : 0 < z) (hzB : z ≤ Z)
    (n : Fin 7) (side : Fin 2) (ht : τ ∈ Icc 0 1)
    (node : (nearNode n : ℝ) = m) (point : m + nearDisplacement n side * τ = s)
    (bound : C < ordinarySignValue 1 n side (actualParameter z) τ)
    (slack : k + nearError n side ≤ C) :
    k * (s-m)^2 ≤ actualJ 1 z hz hzB s := by
  have hn : 0 < nearNode n ∧ nearNode n % 36 ∈ residues :=
    finiteNode_node ⟨n.val,by omega⟩
  have jets : actualJ 1 z hz hzB (nearNode n) = 0 ∧
      deriv (actualJ 1 z hz hzB) (nearNode n) = 0 :=
    (actual_interpolation hz hzB ⟨nearNode n,hn⟩).2.2
  rw [node] at jets
  by_cases eq : s = m
  · rw [eq,sub_self,jets.1]
    simp
  have poly : C < finiteTaylor 1 (nearNode n) (nearDisplacement n side) (actualParameter z) τ :=
    bound
  have acc := (abs_lt.mp (deleted_accuracy 1 hz hzB n side ht)).1
  rw [node,point,deletedSecond_of_jets jets.1 jets.2 eq] at acc
  apply (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr eq))).mp
  linarith only [acc,poly,slack]

/-- The three radius intervals in the normalized squared coordinate.
The construction numbers the transformed member of the pair by 1. -/
theorem interpolation_margins {z s : ℝ} (hz : 0 < z) (hzB : z ≤ Z) (hs : 0 ≤ s) :
    (s ≤ 1 → 0.032*(s-1)^2 ≤ actualJ 1 z hz hzB s) ∧
    (1 ≤ s → s ≤ 2 → 0.007*(s-1)^2 ≤ actualJ 1 z hz hzB s) ∧
    (2 ≤ s → s ≤ 3 → 0.00024*(s-3)^2 ≤ actualJ 1 z hz hzB s) := by
  have mem := actualParameter_mem hz hzB
  have one : (nearNode 0 : ℝ) = 1 := by
    rw [show nearNode 0 = (1:ℤ) from rfl,Int.cast_one]
  have three : (nearNode 1 : ℝ) = 3 := by
    rw [show nearNode 1 = (3:ℤ) from rfl]
    norm_num
  refine ⟨?_,?_,?_⟩
  · intro hi
    have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    refine margin_on_cell (C := 174000/1000000) hz hzB 0 0 ht one ?_
      (ordinary_sign_1_0_0 _ mem ht) (by norm_num [nearError])
    rw [nearDisplacement,show nearDisplacementNum 0 0 = (-2:ℤ) from rfl]
    push_cast
    ring
  · intro lo hi
    have ht : s-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    refine margin_on_cell (C := 11000/1000000) hz hzB 0 1 ht one ?_
      (ordinary_sign_1_0_1 _ mem ht) (by norm_num [nearError])
    rw [nearDisplacement,show nearDisplacementNum 0 1 = (2:ℤ) from rfl]
    push_cast
    ring
  · intro lo hi
    have ht : 3-s ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    refine margin_on_cell (C := 970/1000000) hz hzB 1 0 ht three ?_
      (ordinary_sign_1_1_0 _ mem ht) (by norm_num [nearError])
    rw [nearDisplacement,show nearDisplacementNum 1 0 = (-2:ℤ) from rfl]
    push_cast
    ring

end OAI.AtomicTriangular.Construction
