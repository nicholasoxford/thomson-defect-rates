module

public import Flux
public import Corner

@[expose] public section

/-! Chord-angle currents around a six-cycle. -/
noncomputable section
namespace Thomson.Flux
open Real RadialStars FineStar Corner
variable {n : ℕ} {x : Config n} {η : ℝ} {i j : Fin n}
variable {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

def diff (p q z : Point) := flat q p z - flat p q z

def edge (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) (a : Fin 6) :=
  diff (x i) (x (y a)) (x (y (a+1))) + diff (x i) (x (y a)) (x (y (a-1)))

theorem paired {v : Fin 6 → Fin n} {a b : Fin 6}
    (ea : y a = j) (eb : v b = i)
    (pairs : (y (a+1) = v (b+1) ∧ y (a-1) = v (b-1)) ∨
      (y (a+1) = v (b-1) ∧ y (a-1) = v (b+1))) :
    edge x i y a + edge x j v b = 0 := by
  unfold edge diff
  rw [ea,eb]
  rcases pairs with ⟨hp,hm⟩|⟨hp,hm⟩ <;> rw [hp,hm] <;> ring

theorem prev (a : Fin 6) : a - 1 + 1 = a := by revert a; decide

theorem edge_upper (c : Cycle x η i y φ) (tol : η ≤ 1/100000)
    (small : spacing n ≤ 1/100) (a : Fin 6) :
    edge x i y a ≤ 40000*(η+spacing n^2) := by
  obtain ⟨u,v,_⟩ := Corner.close c tol small a
  obtain ⟨w,_,r⟩ := Corner.close c tol small (a-1)
  rw [prev] at w r
  rw [flat_comm (x (y a)) (x (y (a+1))) (x i)] at v
  rw [flat_comm (x i) (x (y (a-1))) (x (y a))] at w
  unfold edge diff
  linarith only [(abs_le.mp v).2,(abs_le.mp u).1,(abs_le.mp r).2,(abs_le.mp w).1]

theorem rotate_sum (t : Fin 6 → ℝ) : ∑ a, t (a+1) = ∑ a, t a := by
  exact Equiv.sum_comp (Equiv.addRight (1:Fin 6)) t

theorem edge_sum (c : Cycle x η i y φ) (tol : η ≤ 1/100000) :
    ∑ a, edge x i y a = ∑ a, (π - 3 * flat (x i) (x (y a)) (x (y (a+1)))) := by
  unfold edge
  rw [Finset.sum_add_distrib, ← rotate_sum (fun a =>
    diff (x i) (x (y a)) (x (y (a-1)))), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [show a + 1 - 1 = a by revert a; decide]
  have ne : x i ≠ x (y a) :=
    dist_pos.mp ((mul_pos (show 0 < 1 - η by linarith)
      (Marking.positive_spacing i)).trans_le (c.star.pass.1 _ (c.star.other a)))
  have eq := flat_sum (x i) (x (y a)) (x (y (a+1))) ne
  unfold diff
  rw [flat_comm (x (y a)) (x i), flat_comm (x i) (x (y (a+1)))]
  linarith only [eq]


theorem edge_lower (c : Cycle x η i y φ) (unit : ∀ j, ‖x j‖ = 1)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100) :
    18 * spacing n^2/100 ≤ ∑ a, edge x i y a := by
  rw [edge_sum c tol, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  norm_num
  linarith only [Corner.star_gap c unit tol small]

end Thomson.Flux
