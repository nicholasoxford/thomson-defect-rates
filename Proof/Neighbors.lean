module

public import FineStar

@[expose] public section

/-!
# Matching the two opposite vertices of a common edge

For a noncollapsed edge in three dimensions there are at most two choices
of third vertex for a strictly supporting triangle. This rank argument is
independent of any triangulation or orientation conventions. For clean
cycles, the reverse incidence follows by packing the passing centers.
-/

noncomputable section
namespace Thomson

namespace EmptyCap.StrictSupport

variable {n : ℕ} {x : Config n} {i j a b c : Fin n}

theorem flip_first (s : StrictSupport x i j a) : StrictSupport x j i a := by
  obtain ⟨ij, ia, ja, u, t, ne, pos, hi, hj, ha, below⟩ := s
  exact ⟨ij.symm, ja, ia, u, t, ne, pos, hj, hi, ha,
    fun l lj li la => below l li lj la⟩

theorem flip_last (s : StrictSupport x i j a) : StrictSupport x i a j := by
  obtain ⟨ij, ia, ja, u, t, ne, pos, hi, hj, ha, below⟩ := s
  exact ⟨ia, ij, ja.symm, u, t, ne, pos, hi, ha, hj,
    fun l li la lj => below l li lj la⟩

/-- The off-diagonal entries of a three by three system are strictly
positive and its diagonal vanishes. Its determinant is the sum of two
positive products. -/
private theorem trivial_kernel {u v w r s t a b c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (h₁ : b*u + c*v = 0) (h₂ : a*w + c*r = 0) (h₃ : a*s + b*t = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have det : 0 < w*t*v + s*u*r := by positivity
  have vanish : a * (w*t*v + s*u*r) = 0 := by
    linarith only [congrArg (fun z => z*t*v) h₂, congrArg (fun z => z*u*r) h₃,
      congrArg (fun z => z*t*r) h₁]
  have ha := (mul_eq_zero.mp vanish).resolve_right det.ne'
  rw [ha, zero_mul, zero_add] at h₂ h₃
  exact ⟨ha, (mul_eq_zero.mp h₃).resolve_right ht.ne',
    (mul_eq_zero.mp h₂).resolve_right hr.ne'⟩

/-- Three such normals, together with the edge direction d, would
produce four independent vectors in ambient dimension three. -/
private theorem no_three {d u v w p q r : Point} (hd : d ≠ 0)
    (ud : inner ℝ u d = 0) (vd : inner ℝ v d = 0) (wd : inner ℝ w d = 0)
    (up : inner ℝ u p = 0) (vp : 0 < inner ℝ v p) (wp : 0 < inner ℝ w p)
    (uq : 0 < inner ℝ u q) (vq : inner ℝ v q = 0) (wq : 0 < inner ℝ w q)
    (ur : 0 < inner ℝ u r) (vr : 0 < inner ℝ v r) (wr : inner ℝ w r = 0) :
    False := by
  have independent : LinearIndependent ℝ ![u, v, w, d] := by
    rw [Fintype.linearIndependent_iff]
    intro g sum
    rw [Fin.sum_univ_four] at sum
    change g 0 • u + g 1 • v + g 2 • w + g 3 • d = 0 at sum
    have dot (z : Point) : g 0 * inner ℝ u z + g 1 * inner ℝ v z +
        g 2 * inner ℝ w z + g 3 * inner ℝ d z = 0 := by
      have h := congrArg (fun a => inner ℝ a z) sum
      simpa only [inner_add_left, real_inner_smul_left, inner_zero_left] using h
    have edge := dot d
    simp only [ud, vd, wd, mul_zero, zero_add] at edge
    have last := (mul_eq_zero.mp edge).resolve_right (real_inner_self_pos.mpr hd).ne'
    have h₁ := dot p
    have h₂ := dot q
    have h₃ := dot r
    simp only [last, up, vq, wr, mul_zero, zero_mul, zero_add, add_zero] at h₁ h₂ h₃
    obtain ⟨a, b, c⟩ := trivial_kernel vp wp uq wq ur vr h₁ h₂ h₃
    intro k
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact last
  have bad := independent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at bad
  omega

private theorem normal (f : StrictSupport x i j a) (g : StrictSupport x i j b)
    (h : StrictSupport x i j c) (ba : b ≠ a) (ca : c ≠ a) :
    ∃ u : Point, inner ℝ u (x i - x j) = 0 ∧ inner ℝ u (x i - x a) = 0 ∧
      0 < inner ℝ u (x i - x b) ∧ 0 < inner ℝ u (x i - x c) := by
  obtain ⟨_, _, _, u, t, _, _, hi, hj, ha, below⟩ := f
  have hb := below b g.2.1.symm g.2.2.1.symm ba
  have hc := below c h.2.1.symm h.2.2.1.symm ca
  refine ⟨u, ?_⟩
  simp only [inner_sub_right, hi, hj, ha, sub_self, sub_pos, hb, hc, and_self]

theorem at_most_two (f : StrictSupport x i j a) (g : StrictSupport x i j b)
    (edge : x i ≠ x j) (ab : a ≠ b) (h : StrictSupport x i j c) :
    c = a ∨ c = b := by
  by_contra! different
  obtain ⟨u, ud, up, uq, ur⟩ := normal f g h ab.symm different.1
  obtain ⟨v, vd, vq, vp, vr⟩ := normal g f h ab different.2
  obtain ⟨w, wd, wr, wp, wq⟩ := normal h f g different.1.symm different.2.symm
  exact no_three (sub_ne_zero.mpr edge) ud vd wd up vp wp uq vq wq ur vr wr

end EmptyCap.StrictSupport

namespace FineStar.Cycle
open EmptyCap RadialStars

variable {n : ℕ} {x : Config n} {η : ℝ} {i j : Fin n}
    {y y' : Fin 6 → Fin n} {φ φ' : Fin 6 → ℝ}

private theorem sides (c : Cycle x η i y φ) (a : Fin 6) :
    StrictSupport x i (y a) (y (a+1)) ∧ StrictSupport x i (y a) (y (a-1)) ∧
    y (a+1) ≠ y (a-1) := by
  have prev := (c.caps (a-1)).flip_last
  rw [sub_add_cancel] at prev
  exact ⟨c.caps a, prev, c.star.inj.ne (by fin_cases a <;> decide)⟩

/-- Once an edge is known to occur in both cycles, its two other labels
are determined by strict support alone, without any distance estimates. -/
theorem matching_of_reverse (c : Cycle x η i y φ) (c' : Cycle x η j y' φ')
    (distinct : x i ≠ x j) {a b : Fin 6} (edge : y a = j) (reverse : y' b = i) :
    (y (a+1) = y' (b+1) ∧ y (a-1) = y' (b-1)) ∨
    (y (a+1) = y' (b-1) ∧ y (a-1) = y' (b+1)) := by
  have left := sides c a
  have right := sides c' b
  rw [edge] at left
  rw [reverse] at right
  obtain ⟨first, second, ne⟩ := left
  obtain ⟨other, last, diff⟩ := right
  have next := first.at_most_two second distinct ne other.flip_first
  have prev := first.at_most_two second distinct ne last.flip_first
  rcases next with h | h
  · exact .inl ⟨h.symm, (prev.resolve_left (fun eq => diff (h.trans eq.symm))).symm⟩
  · exact .inr ⟨(prev.resolve_right (fun eq => diff (h.trans eq.symm))).symm, h.symm⟩

/-- A passing center inside the closed radial ball has to be one of
the six chosen labels. The center need not be declared unmarked. -/
theorem includes_passing (c : Cycle x η i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/1000) (pass : Radial x η j) (other : i ≠ j)
    (near : dist (x j) (x i) ≤ (1+η)*spacing n) : ∃ b, y b = j := by
  have sub : Finset.univ.image y ⊆ centers x η i := by
    intro l hl
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
    apply mem_centers.mpr
    refine ⟨c.star.neighbors a, (c.star.other a).symm, ?_⟩
    rw [dist_comm]
    linarith only [(abs_le.mp (c.star.radii a)).2]
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ c.star.inj, Finset.card_univ, Fintype.card_fin]
    exact centers_card unit tol i)
  have mem : j ∈ centers x η i := mem_centers.mpr ⟨pass, other, near⟩
  rw [← eq] at mem
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp mem
  exact ⟨b, hb⟩

/-- In fact no independent upper bound on the spacing is needed, and
the packing estimate allows η up to 1/1000. -/
theorem matching_of_packing (c : Cycle x η i y φ) (c' : Cycle x η j y' φ')
    (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (a : Fin 6) (edge : y a = j) :
    ∃ b : Fin 6, y' b = i ∧
      ((y (a+1) = y' (b+1) ∧ y (a-1) = y' (b-1)) ∨
       (y (a+1) = y' (b-1) ∧ y (a-1) = y' (b+1))) := by
  have separate : j ≠ i := edge ▸ c.star.other a
  have distinct : x i ≠ x j := dist_pos.mp
    ((mul_pos (by linarith : 0 < 1-η) (Marking.positive_spacing i)).trans_le
      (c.star.pass.1 j separate))
  have close : dist (x i) (x j) ≤ (1+η)*spacing n := by
    rw [← edge]
    linarith only [(abs_le.mp (c.star.radii a)).2]
  obtain ⟨b, reverse⟩ := c'.includes_passing unit tol c.star.pass separate close
  exact ⟨b, reverse, c.matching_of_reverse c' distinct edge reverse⟩

theorem matching (c : Cycle x η i y φ) (c' : Cycle x η j y' φ')
    (unit : ∀ l, ‖x l‖ = 1) (_nonneg : 0 ≤ η) (tol : η ≤ 1/100000)
    (_small : spacing n ≤ 1/100) (a : Fin 6) (edge : y a = j) :
    ∃ b : Fin 6, y' b = i ∧
      ((y (a+1) = y' (b+1) ∧ y (a-1) = y' (b-1)) ∨
       (y (a+1) = y' (b-1) ∧ y (a-1) = y' (b+1))) :=
  c.matching_of_packing c' unit (by linarith) a edge

end FineStar.Cycle
end Thomson
