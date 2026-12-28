module

public import Hexagon

@[expose] public section

/-!
# Exceptional sets and the six-neighbor size obstruction

An exemption budget is sufficient exactly when it is at least the number
of failed sites. The canonical exempt set is contained in every sufficient
set. The argument also applies to real budgets and eventual estimates.
-/
noncomputable section
namespace Thomson

variable {n : ℕ} {p : Fin n → Prop}

/-- All and only the failed sites, as a finite set. -/
def failedSites (p : Fin n → Prop) : Finset (Fin n) :=
  ((List.finRange n).filter (failure p)).toFinset

@[simp] theorem mem_failedSites {i : Fin n} : i ∈ failedSites p ↔ ¬ p i := by
  simp only [failedSites, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    failure, decide_eq_true_eq]

theorem card_failedSites (p : Fin n → Prop) : (failedSites p).card = exceptions p :=
  List.toFinset_card_of_nodup ((List.nodup_finRange n).sublist List.filter_sublist)

theorem failedSites_subset_iff {s : Finset (Fin n)} :
    failedSites p ⊆ s ↔ ∀ i, i ∉ s → p i := by
  constructor
  · intro sub i outside
    by_contra fails
    exact outside (sub (mem_failedSites.mpr fails))
  · intro pass i hi
    by_contra outside
    exact mem_failedSites.mp hi (pass i outside)

theorem exempt_iff {n : ℕ} {p : Fin n → Prop} {b : ℕ} :
    exceptions p ≤ b ↔ ∃ s : Finset (Fin n), s.card ≤ b ∧ ∀ i, i ∉ s → p i := by
  rw [← card_failedSites]
  constructor
  · exact fun h => ⟨failedSites p, h, failedSites_subset_iff.mp (Finset.Subset.refl _)⟩
  · rintro ⟨s, h, pass⟩
    exact le_trans (Finset.card_le_card (failedSites_subset_iff.mpr pass)) h

theorem exempt_real_iff {b : ℝ} :
    (exceptions p : ℝ) ≤ b ↔
      ∃ s : Finset (Fin n), (s.card : ℝ) ≤ b ∧ ∀ i, i ∉ s → p i := by
  rw [← card_failedSites]
  constructor
  · exact fun h => ⟨failedSites p, h, failedSites_subset_iff.mp (Finset.Subset.refl _)⟩
  · rintro ⟨s, h, pass⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (failedSites_subset_iff.mpr pass))) h

/-- The budget is uniform in the minimizer. The exceptional sites can
depend on both the minimizer and n. The tolerance may vary with n. -/
theorem eventually_exempt_iff (η b : ℕ → ℝ) :
    (∀ᶠ n in Filter.atTop, ∀ x : Ground n, (K n x (η n) : ℝ) ≤ b n) ↔
    (∀ᶠ n in Filter.atTop, ∀ x : Ground n, ∃ s : Finset (Fin n),
      (s.card : ℝ) ≤ b n ∧ ∀ i, i ∉ s → Hexagon x.val (η n) i) := by
  simp only [K, exempt_real_iff]

/-- Any injective selection of six sites other than the center requires
at least seven sites in the configuration. -/
theorem seven_le_of_six_others {i : Fin n} {y : Fin 6 → Fin n}
    (inj : Function.Injective y) (other : ∀ j, y j ≠ i) : 7 ≤ n := by
  have sub : Finset.univ.image y ⊆ Finset.univ.erase i := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_erase.mpr ⟨other j, Finset.mem_univ _⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h
  omega

theorem not_radial_of_small (small : n ≤ 6) (x : Config n) (η : ℝ) (i : Fin n) :
    ¬ Radial x η i := by
  rintro ⟨_, y, inj, near⟩
  have := seven_le_of_six_others inj (fun j => (near j).1)
  omega

theorem not_hexagon_of_small (small : n ≤ 6) (x : Config n) (η : ℝ) (i : Fin n) :
    ¬ Hexagon x η i := by
  rintro ⟨y, inj, _, ball, _⟩
  have := seven_le_of_six_others inj (fun j => ((ball (y j)).mpr ⟨j, rfl⟩).1)
  omega

theorem exceptions_of_all_failed (h : ∀ i, ¬ p i) : exceptions p = n := by
  unfold exceptions
  rw [List.filter_eq_self.mpr, List.length_finRange]
  intro i _
  simp [failure, h i]

theorem small_counts (small : n ≤ 6) (x : Config n) (η : ℝ) :
    exceptions (Radial x η) = n ∧ exceptions (Hexagon x η) = n :=
  ⟨exceptions_of_all_failed (not_radial_of_small small x η),
   exceptions_of_all_failed (not_hexagon_of_small small x η)⟩

end Thomson
