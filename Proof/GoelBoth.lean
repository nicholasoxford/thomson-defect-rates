module

public import GoelLink
public import Arc

@[expose] public section

/-! # One witness for the simultaneous intrinsic and chord tests

Only the upper estimate is local. The lower estimate rules out extra
points in the closed ball, including sites near an antipode.
-/
noncomputable section
namespace Thomson.Trade

theorem both_from_hex {g : ExtendedDistance} {n : ℕ} {x : Config n} {η δ : ℝ} {i : Fin n}
    (lower : ∀ p q : Point, ‖p‖ = 1 → ‖q‖ = 1 → ENNReal.ofReal (dist p q) ≤ g p q)
    (upper : ∀ p q : Point, ‖p‖ = 1 → ‖q‖ = 1 → dist p q ≤ 1/2 →
      g p q ≤ ENNReal.ofReal (dist p q + dist p q ^ 3))
    (good : Hexagon x η i) (unit : ∀ j, ‖x j‖ = 1)
    (small : spacing n ≤ 1/100) (_positive : 0 < η)
    (expand : η + 8*spacing n^2 ≤ δ) (cap : δ ≤ 1/10) :
    both g x δ i := by
  obtain ⟨y,inj,_,ball,lengths⟩ := good
  have hs := spacing_nonneg n
  have he : η ≤ δ := by linarith only [expand,sq_nonneg (spacing n)]
  have tol := mul_le_mul_of_nonneg_right he hs
  have lim := mul_le_mul_of_nonneg_right cap hs
  refine ⟨y,inj,fun k => ((ball _).mpr ⟨k,rfl⟩).1,?_⟩
  intro ρ hρ
  rw [spacing_eq]
  have bounds (a b : Fin n) :
      ENNReal.ofReal (dist (x a) (x b)) ≤ ρ (x a) (x b) ∧
      (dist (x a) (x b) ≤ 1/2 → ρ (x a) (x b) ≤
        ENNReal.ofReal (dist (x a) (x b) + dist (x a) (x b)^3)) := by
    rcases Set.mem_insert_iff.mp hρ with rfl | h
    · exact ⟨lower _ _ (unit a) (unit b),upper _ _ (unit a) (unit b)⟩
    · rw [Set.mem_singleton_iff] at h
      rw [h,chord_eq]
      exact ⟨le_rfl,fun _ => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))⟩
  have band (a b : Fin n) (near : |dist (x a) (x b) - spacing n| ≤ η * spacing n) :
      ρ (x a) (x b) ∈ Set.Icc (ENNReal.ofReal ((1-δ)*spacing n))
        (ENNReal.ofReal ((1+δ)*spacing n)) := by
    obtain ⟨left,right⟩ := abs_le.mp near
    have close : dist (x a) (x b) ≤ 2 * spacing n := by
      linarith only [right,tol,lim,hs]
    have cub := pow_le_pow_left₀ dist_nonneg close 3
    refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) (bounds a b).1,
      ((bounds a b).2 (by linarith only [close,small])).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · linarith only [left,tol]
    · linarith only [right,cub,mul_le_mul_of_nonneg_right expand hs]
  refine ⟨?_,fun k => band _ _ (lengths k).1,fun k => band _ _ (lengths k).2⟩
  intro j
  constructor
  · intro inside
    by_cases eq : j = i
    · exact .inl eq
    have chord := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((bounds i j).1.trans inside)
    obtain ⟨k,hk⟩ := (ball j).mp ⟨eq,chord⟩
    exact .inr ⟨k,hk.symm⟩
  · rintro (rfl | ⟨k,rfl⟩)
    · have self := (bounds j j).2 (by rw [dist_self]; norm_num)
      refine self.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [dist_self]
      linarith only [hs]
    · exact (band _ _ (lengths k).1).2.trans
        (ENNReal.ofReal_le_ofReal (by linarith only [lim]))

end Thomson.Trade
