module

public import GeoOverlap

@[expose] public section

/-!
# Positive span of the spokes in some consecutive sector

Normalize each supporting functional to take value one at its three
vertices. On a given ray take a maximizing functional among the six.
Comparison with its successor forces the coefficient of the first spoke
to be nonnegative, and comparison with its predecessor does the same for
the second spoke. The coefficient of the central site is still unrestricted.

This argument needs no choice of planar axes or ordering of the azimuth of
the test point. It includes ties and directions along the spokes.
-/
noncomputable section
namespace Thomson.FineStar.Cycle

variable {n : ℕ} {x : Config n} {η : ℝ} {i : Fin n}
    {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ} (c : Cycle x η i y φ)

include c in
private theorem normalized (a : Fin 6) :
    ∃ u : Point, inner ℝ u (x i) = 1 ∧ inner ℝ u (x (y a)) = 1 ∧
      inner ℝ u (x (y (a+1))) = 1 ∧
      ∀ b, b ≠ a → b ≠ a+1 → inner ℝ u (x (y b)) < 1 := by
  obtain ⟨_,_,_,u,t,_,ht,hi,hj,hk,strict⟩ := c.caps a
  refine ⟨t⁻¹ • u, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left,hi,inv_mul_cancel₀ ht.ne']
  · rw [real_inner_smul_left,hj,inv_mul_cancel₀ ht.ne']
  · rw [real_inner_smul_left,hk,inv_mul_cancel₀ ht.ne']
  intro b ne ne'
  rw [real_inner_smul_left, inv_mul_lt_iff₀ ht, mul_one]
  exact strict (y b) (c.star.other b) (c.star.inj.ne ne) (c.star.inj.ne ne')

private theorem dot3 {p v w z : Point} {A B C : ℝ}
    (e : p = A • v + B • w + C • z) (u : Point) :
    inner ℝ u p = A * inner ℝ u v + B * inner ℝ u w + C * inner ℝ u z := by
  rw [e, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]

private theorem sector {v w z u u' u'' : Point}
    (hv : inner ℝ u v = 1) (hw : inner ℝ u w = 1) (hz : inner ℝ u z = 1)
    (hv' : inner ℝ u' v = 1) (hw' : inner ℝ u' w < 1) (hz' : inner ℝ u' z = 1)
    (hv'' : inner ℝ u'' v = 1) (hw'' : inner ℝ u'' w = 1) (hz'' : inner ℝ u'' z < 1)
    (p : Point) (right : inner ℝ u' p ≤ inner ℝ u p)
    (left : inner ℝ u'' p ≤ inner ℝ u p) :
    ∃ A B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ p = A • v + B • w + C • z := by
  have compare {q : Point} {A B C : ℝ} (e : q = A • v + B • w + C • z) :
      inner ℝ u q = A+B+C ∧
      inner ℝ u q - inner ℝ u' q = B*(1 - inner ℝ u' w) ∧
      inner ℝ u q - inner ℝ u'' q = C*(1 - inner ℝ u'' z) := by
    rw [dot3 e u, dot3 e u', dot3 e u'', hv, hw, hz, hv', hz', hv'', hw'']
    constructor
    · ring
    constructor <;> ring
  have indep : LinearIndependent ℝ ![v,w,z] := by
    rw [Fintype.linearIndependent_iff]
    intro f he
    rw [Fin.sum_univ_three] at he
    change f 0 • v + f 1 • w + f 2 • z = 0 at he
    obtain ⟨sum,b,d⟩ := compare he.symm
    simp only [inner_zero_right,sub_zero] at sum b d
    have hb := (mul_eq_zero.mp b.symm).resolve_right (sub_pos.mpr hw').ne'
    have hd := (mul_eq_zero.mp d.symm).resolve_right (sub_pos.mpr hz'').ne'
    intro j
    fin_cases j
    · change f 0 = 0
      linarith only [sum,hb,hd]
    · exact hb
    · exact hd
  have full := indep.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have mem : p ∈ Submodule.span ℝ (Set.range ![v,w,z]) := by rw [full]; trivial
  obtain ⟨f,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  rw [Fin.sum_univ_three] at e
  change f 0 • v + f 1 • w + f 2 • z = p at e
  obtain ⟨_,b,d⟩ := compare e.symm
  refine ⟨f 0,f 1,f 2,?_,?_,e.symm⟩
  · exact nonneg_of_mul_nonneg_left (b ▸ sub_nonneg.mpr right) (sub_pos.mpr hw')
  · exact nonneg_of_mul_nonneg_left (d ▸ sub_nonneg.mpr left) (sub_pos.mpr hz'')

include c in
theorem sector_cover (p : Point) :
    ∃ (a : Fin 6) (A B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧
      p = A • x i + B • x (y a) + C • x (y (a+1)) := by
  choose u base first next strict using c.normalized
  obtain ⟨a,_,best⟩ := Finset.univ.exists_max_image (fun a => inner ℝ (u a) p)
    Finset.univ_nonempty
  have prev : a-1+1 = a := sub_add_cancel _ _
  have onPrev : inner ℝ (u (a-1)) (x (y a)) = 1 := by simpa only [prev] using next (a-1)
  have gap1 : inner ℝ (u (a+1)) (x (y a)) < 1 :=
    strict _ _ (by fin_cases a <;> decide) (by fin_cases a <;> decide)
  have gap2 : inner ℝ (u (a-1)) (x (y (a+1))) < 1 :=
    strict _ _ (by fin_cases a <;> decide) (by fin_cases a <;> decide)
  exact ⟨a,sector (base a) (first a) (next a)
    (base (a+1)) gap1 (first (a+1)) (base (a-1)) onPrev gap2 p
    (best _ (Finset.mem_univ _)) (best _ (Finset.mem_univ _))⟩

end Thomson.FineStar.Cycle
