module

public import Coulomb

@[expose] public section

/-!
# Attainment of the Thomson minimum

Even though inversion takes zero to zero in the field of real numbers, every
off-diagonal denominator is bounded away from zero on the compact search set.
No separation assumption or candidate for the true optimizer is needed.
-/

noncomputable section
namespace Thomson

/-- A finite list of distinct points on the unit sphere, obtained by
normalizing vectors with first coordinate 1 and second coordinate i. -/
theorem feasible_exists (n : ℕ) : ∃ x : Config n, Feasible x := by
  let v : Config n := fun i =>
    WithLp.toLp 2 (fun r : Fin 3 => if r = 0 then (1 : ℝ) else (i.val : ℝ))
  have hv (i : Fin n) : ‖v i‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    have h0 := congrArg (fun p : Point => p 0) h
    simp [v] at h0
  refine ⟨fun i => ‖v i‖⁻¹ • v i, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun p : Point => p 0) hij
    have h1 := congrArg (fun p : Point => p 1) hij
    have hscale : ‖v i‖⁻¹ = ‖v j‖⁻¹ := by
      simpa [v, PiLp.smul_apply] using h0
    change ‖v i‖⁻¹ * (i.val : ℝ) = ‖v j‖⁻¹ * (j.val : ℝ) at h1
    rw [← hscale] at h1
    have hcast := mul_left_cancel₀ (inv_ne_zero (hv i)) h1
    exact Fin.ext (Nat.cast_injective hcast)
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (hv i)

variable {n : ℕ}

theorem energy_nonneg (x : Config n) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr dist_nonneg

/-- Every ordered pair contributes a nonnegative term. -/
theorem pair_le_energy (x : Config n) (i j : Fin n) :
    (dist (x i) (x j))⁻¹ ≤ energy x := by
  unfold energy
  calc
    _ ≤ ∑ l, (dist (x i) (x l))⁻¹ :=
      Finset.single_le_sum (fun _ _ => inv_nonneg.mpr dist_nonneg) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun l => ∑ r, (dist (x l) (x r))⁻¹)
      (fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr dist_nonneg) (Finset.mem_univ i)

/-- All points lie on the unit sphere and any two labels have a positive
distance floor when δ is positive. -/
def searchSet (n : ℕ) (δ : ℝ) : Set (Config n) :=
  {x | ∀ i, ‖x i‖ = 1} ∩ {x | ∀ i j, i ≠ j → δ ≤ dist (x i) (x j)}

theorem searchSet_compact (n : ℕ) (δ : ℝ) : IsCompact (searchSet n δ) := by
  have hs : IsCompact {x : Config n | ∀ i, ‖x i‖ = 1} := by
    have hc := isCompact_univ_pi (fun _ : Fin n => isCompact_sphere (0 : Point) 1)
    simpa [Set.pi, Metric.mem_sphere] using hc
  apply hs.inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))

theorem searchSet_feasible {δ : ℝ} (hδ : 0 < δ) {x : Config n}
    (hx : x ∈ searchSet n δ) : Feasible x := by
  refine ⟨?_, hx.1⟩
  intro i j hij
  by_contra hne
  have hd := hδ.trans_le (hx.2 i j hne)
  simp [hij] at hd

/-- The diagonal summands are constant. The off-diagonal summands are
continuous by the imposed distance floor. -/
theorem energy_continuousOn_searchSet (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn energy (searchSet n δ) := by
  unfold energy
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  by_cases h : i = j
  · subst j
    simp only [dist_self, inv_zero]
    exact continuousOn_const
  · apply ((continuous_apply i).dist (continuous_apply j)).continuousOn.inv₀
    intro x hx
    exact (hδ.trans_le (hx.2 i j h)).ne'

/-- An energy sublevel on the feasible domain cannot approach collisions. -/
theorem searchSet_of_energy_le {E : ℝ} (hE : 0 < E) {x : Config n}
    (hx : Feasible x) (he : energy x ≤ E) : x ∈ searchSet n E⁻¹ := by
  refine ⟨hx.2, ?_⟩
  intro i j hij
  have hd := dist_pos.mpr (hx.1.ne hij)
  have hi := (inv_le_inv₀ hd (inv_pos.mpr hE)).mp
  exact hi (by rw [inv_inv]; exact (pair_le_energy x i j).trans he)

/-- Every finite population, including the empty and singleton cases, has
a global minimizer of the ordered Coulomb energy on the unit sphere. -/
theorem ground_nonempty (n : ℕ) : Nonempty (Ground n) := by
  obtain ⟨z, hz⟩ := feasible_exists n
  let E := energy z + 1
  have hE : 0 < E := add_pos_of_nonneg_of_pos (energy_nonneg z) zero_lt_one
  have hzE : energy z ≤ E := le_add_of_nonneg_right zero_le_one
  have hz' := searchSet_of_energy_le hE hz hzE
  obtain ⟨x, hx, hmin⟩ := (searchSet_compact n E⁻¹).exists_isMinOn
    ⟨z, hz'⟩ (energy_continuousOn_searchSet n (inv_pos.mpr hE))
  refine ⟨⟨x, searchSet_feasible (inv_pos.mpr hE) hx, ?_⟩⟩
  intro y hy
  rcases le_total (energy y) E with h | h
  · exact hmin (searchSet_of_energy_le hE hy h)
  · exact (hmin hz').trans (hzE.trans h)

end Thomson
