module

public import RadialStars

@[expose] public section

/-! A finite flux identity for cycles of radial stars. -/
noncomputable section
namespace Thomson.Flux
open RadialStars
variable {n : ℕ} {x : Config n} {η : ℝ}
variable {y : Fin n → Fin 6 → Fin n} {F : Fin n → Fin 6 → ℝ}
variable {i j : Fin n} {S : Finset (Fin n)}

def flow (y : Fin n → Fin 6 → Fin n) (F : Fin n → Fin 6 → ℝ)
    (i j : Fin n) : ℝ := ∑ a, if y i a = j then F i a else 0

theorem row (i : Fin n) : ∑ j, flow y F i j = ∑ a, F i a := by
  unfold flow
  rw [Finset.sum_comm]
  simp

theorem entry (inj : Function.Injective (y i)) {a : Fin 6} (edge : y i a = j) :
    flow y F i j = F i a := by
  subst j
  simp [flow,inj.eq_iff]

theorem missing (none : ¬ ∃ a, y i a = j) : flow y F i j = 0 := by
  simp [flow, not_exists.mp none]

def Partners (S : Finset (Fin n)) (y : Fin n → Fin 6 → Fin n)
    (F : Fin n → Fin 6 → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ a, y i a = j → ∃ b, y j b = i ∧ F i a + F j b = 0

theorem cancel (inj : ∀ i ∈ S, Function.Injective (y i)) (h : Partners S y F)
    (hi : i ∈ S) (hj : j ∈ S) : flow y F i j + flow y F j i = 0 := by
  by_cases hit : ∃ a, y i a = j
  · obtain ⟨a,e⟩ := hit
    obtain ⟨b,e',bal⟩ := h _ hi _ hj a e
    rw [entry (inj _ hi) e, entry (inj _ hj) e', bal]
  · have inv : ¬ ∃ b, y j b = i := by
      rintro ⟨b,hb⟩
      obtain ⟨a,e,_⟩ := h _ hj _ hi b hb
      exact hit ⟨a,e⟩
    rw [missing hit, missing inv, zero_add]

theorem interior (inj : ∀ i ∈ S, Function.Injective (y i)) (h : Partners S y F) :
    ∑ i ∈ S, ∑ j ∈ S, flow y F i j = 0 := by
  have hzero : ∑ i ∈ S, ∑ j ∈ S, (flow y F i j + flow y F j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact Finset.sum_eq_zero (fun j hj => cancel inj h hi hj)
  simp_rw [Finset.sum_add_distrib] at hzero
  rw [Finset.sum_comm (f := fun i j => flow y F j i)] at hzero
  linarith only [hzero]


theorem column {A : ℝ} (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (ha : 0 ≤ A)
    (stars : ∀ i ∈ S, Star x η i (y i)) (upper : ∀ i ∈ S, ∀ a, F i a ≤ A)
    (j : Fin n) : ∑ i ∈ S, flow y F i j ≤ 6*A := by
  let T := S.filter fun i => i ∈ centers x η j
  have he : ∑ i ∈ S, flow y F i j = ∑ i ∈ T, flow y F i j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi bad
    apply missing
    rintro ⟨a,rfl⟩
    have c := stars i hi
    have mem : i ∈ centers x η (y i a) := mem_centers.mpr
      ⟨c.pass, c.other a, by linarith only [(abs_le.mp (c.radii a)).2]⟩
    exact bad (Finset.mem_filter.mpr ⟨hi,mem⟩)
  have cap : T.card ≤ 6 :=
    (Finset.card_le_card (show T ⊆ centers x η j from
      fun _ hi => (Finset.mem_filter.mp hi).2)).trans (centers_card unit tol j)
  rw [he]
  calc
    _ ≤ ∑ _i ∈ T, A := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Finset.mem_filter.mp hi).1
      by_cases e : ∃ a, y i a = j
      · obtain ⟨a,e⟩ := e
        rw [entry (stars i h).inj e]
        exact upper i h a
      rw [missing e]
      exact ha
    _ = (T.card:ℝ)*A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) ha

theorem balance {A D : ℝ} (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (ha : 0 ≤ A)
    (stars : ∀ i ∈ S, Star x η i (y i)) (upper : ∀ i ∈ S, ∀ a, F i a ≤ A)
    (lower : ∀ i ∈ S, D ≤ ∑ a, F i a) (h : Partners S y F) :
    (n:ℝ)*D ≤ (Sᶜ.card:ℝ) * (6*A + D) := by
  have inner := interior (fun i hi => (stars i hi).inj) h
  have out : (S.card:ℝ) * D ≤ (Sᶜ.card:ℝ) * (6*A) := by
    calc
      _ = ∑ _i ∈ S, D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ∑ j, flow y F i j :=
        Finset.sum_le_sum fun i hi => (row (F := F) (y := y) i).symm ▸ lower i hi
      _ = ∑ j ∈ Sᶜ, ∑ i ∈ S, flow y F i j := by
        simp_rw [← Finset.sum_add_sum_compl S (fun j => flow y F _ j)]
        rw [Finset.sum_add_distrib, inner, zero_add, Finset.sum_comm]
      _ ≤ ∑ _j ∈ Sᶜ, 6*A := Finset.sum_le_sum fun j _ => column unit tol ha stars upper j
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have eq : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by
    exact_mod_cast (show S.card + Sᶜ.card = n by rw [Finset.card_add_card_compl, Fintype.card_fin])
  linarith only [out, congrArg (fun t => t*D) eq]

end Thomson.Flux
