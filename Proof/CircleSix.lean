module

public import RadialStars

@[expose] public section

/-!
# Counting sites from a covered ring

A lifted angular test forces at least six different labels on a circle.
Only the directed steps shorter than twice arccos(3/5) need an estimate.
-/
noncomputable section
namespace Thomson.CircleSix
open Real

def Lift (θ t : ℝ) : Prop := ∃ m : ℤ, t = θ - m * (2*π)

theorem Lift.diff {a b s t : ℝ} (p : Lift a s) (q : Lift b t) :
    cos (t-s) = cos (b-a) := by
  obtain ⟨m, rfl⟩ := p
  obtain ⟨k, rfl⟩ := q
  rw [show b - ↑k * (2*π) - (a - ↑m * (2*π)) =
    (b-a) - ↑(k-m) * (2*π) by push_cast; ring, cos_sub_int_mul_two_pi]

theorem Lift.ordered {a s t : ℝ} (p : Lift a s) (q : Lift a t)
    (lt : s < t) (small : t-s < 2*π) : False := by
  have same := p.diff q
  rw [sub_self, cos_zero] at same
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos] : -(2*π) < t-s) small).mp same
  linarith

def α := arccos (3/5)

theorem ca : cos α = 3/5 := cos_arccos (by norm_num) (by norm_num)

theorem half : 2*α ≤ π := by
  have h : α ≤ π/2 := by
    by_contra! e
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/2)
      (show α ≤ π from arccos_le_pi _) e
    rw [cos_pi_div_two] at this
    linarith [ca]
  linarith

theorem unwrap {a u : ℝ} (hit : 3/5 < cos (a-u)) :
    ∃ t, Lift a t ∧ u-α < t ∧ t < u+α := by
  let m : ℤ := ⌊(a-u+π)/(2*π)⌋
  have l := (le_div_iff₀ two_pi_pos).mp
    (show (m:ℝ) ≤ (a-u+π)/(2*π) from Int.floor_le _)
  have r := (div_lt_iff₀ two_pi_pos).mp
    (show (a-u+π)/(2*π) < (m:ℝ)+1 from Int.lt_floor_add_one _)
  let v := a - m * (2*π) - u
  have bd : |v| ≤ π := by rw [abs_le]; unfold v; constructor <;> linarith
  have tv : |v| < α := by
    by_contra! hh
    have cc := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ α from arccos_nonneg _) bd hh
    rw [cos_abs, ca, show v = a-u - m*(2*π) by unfold v; ring,
      cos_sub_int_mul_two_pi] at cc
    exact not_le.mpr hit cc
  exact ⟨_, ⟨m, rfl⟩, by unfold v at tv; linarith [(abs_lt.mp tv).1],
    by unfold v at tv; linarith [(abs_lt.mp tv).2]⟩

theorem step_bound {t : ℝ} (short : t < 2*α) (cosine : 2/5 ≤ cos t) :
    t ≤ 3*π/8 := by
  have c : cos (3*π/8) < 2/5 := by
    have hh := cos_two_mul (3*π/8)
    rw [show 2*(3*π/8) = π-π/4 by ring, cos_pi_sub, cos_pi_div_four] at hh
    have rt : 7/5 ≤ √2 := by
      nlinarith [sqrt_nonneg 2, sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    nlinarith
  by_contra! hh
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ 3*π/8)
    (short.le.trans half) hh
  linarith


variable {n : ℕ} {s : Finset (Fin n)} {θ : Fin n → ℝ}

def Covered (s : Finset (Fin n)) (θ : Fin n → ℝ) : Prop :=
  ∀ φ, ∃ j ∈ s, 3/5 < cos (θ j - φ)

def Exclusion (s : Finset (Fin n)) (θ : Fin n → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    -(7/25) ≤ cos (θ j - θ i) → 2/5 ≤ cos (θ j - θ i)

theorem step (cover : Covered s θ) (gap : Exclusion s θ)
    {i : Fin n} (hi : i ∈ s) {u : ℝ} (p : Lift (θ i) u) :
    ∃ j ∈ s, ∃ t, Lift (θ j) t ∧ u < t ∧ t ≤ u + 3*π/8 := by
  obtain ⟨j, hj, hit⟩ := cover (u+α)
  obtain ⟨t,q,l,r⟩ := unwrap hit
  have lt : u < t := by linarith
  have short : t-u < 2*α := by linarith
  have ne : i ≠ j := by
    rintro rfl
    exact p.ordered q lt (by linarith [half, pi_pos])
  have lb : -(7/25) ≤ cos (t-u) := by
    have h := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr lt.le) half short.le
    rw [cos_two_mul, ca] at h
    linarith
  have h : 2/5 ≤ cos (t-u) := by
    rw [p.diff q] at lb ⊢
    exact gap i hi j hj ne lb
  exact ⟨j,hj,t,q,lt,by linarith [step_bound short h]⟩

theorem six (cover : Covered s θ) (gap : Exclusion s θ) : 6 ≤ s.card := by
  obtain ⟨a,ha,_⟩ := cover 0
  have run (k : ℕ) (hk : k ≤ 5) :
      ∃ (T : Finset (Fin n)) (i : Fin n) (u : ℝ),
      T ⊆ s ∧ T.card = k+1 ∧ i ∈ T ∧ Lift (θ i) u ∧ u ≤ θ a + k*(3*π/8) ∧
      ∀ j ∈ T, ∃ v, Lift (θ j) v ∧ θ a ≤ v ∧ v ≤ u := by
    induction k with
    | zero =>
      have p : Lift (θ a) (θ a) := ⟨0, by simp⟩
      refine ⟨{a}, a, θ a, Finset.singleton_subset_iff.mpr ha, by simp, by simp, p,
        by simp, ?_⟩
      intro j hj
      rw [Finset.mem_singleton.mp hj]
      exact ⟨_,p,le_rfl,le_rfl⟩
    | succ k ih =>
      obtain ⟨T,i,u,sub,card,mem,p,bound,turn⟩ := ih (by omega)
      obtain ⟨j,hj,t,q,lt,r⟩ := step cover gap (sub mem) p
      have right : t ≤ θ a + ↑(k+1)*(3*π/8) := by push_cast; linarith
      have fresh : j ∉ T := by
        intro h
        obtain ⟨v,lift,lv,rv⟩ := turn j h
        have five : ((k+1:ℕ):ℝ) ≤ 5 := by exact_mod_cast hk
        exact lift.ordered q (rv.trans_lt lt)
          (by linarith only [right,lv,mul_le_mul_of_nonneg_right five pi_pos.le,pi_pos])
      refine ⟨insert j T,j,t,Finset.insert_subset hj sub, by
        rw [Finset.card_insert_of_notMem fresh,card],
        Finset.mem_insert_self _ _,q,right,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · obtain ⟨v,_,lo,hi⟩ := turn _ mem
        exact ⟨_,q,by linarith,le_rfl⟩
      · obtain ⟨v,lift,lo,hi⟩ := turn b hb
        exact ⟨v,lift,lo,hi.trans lt.le⟩
  obtain ⟨T,_,_,sub,card,_⟩ := run 5 le_rfl
  exact card.ge.trans (Finset.card_le_card sub)

end Thomson.CircleSix
