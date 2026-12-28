module

public import AbelIncrement
public import AbelSimplex

@[expose] public section

/-! The inverse formula in squared coordinates away from the pole. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

variable {P Q F : ℝ → ℝ} {a b : ℝ}

theorem increment_cont (cp : Continuous P) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) (cf : ContinuousOn F (Icc a b)) :
    ContinuousOn (increment P Q F b) (Icc a b) :=
  simplex_cont a b (incIntegrand_cont cp cq hp cf)

theorem increment_abel (d : ∀ r, HasDerivAt P (Q r) r) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) (cf : ContinuousOn F (Icc a b)) :
    EqOn (halfAbel b (increment P Q F b)) (halfRow b (incRow P F)) (Ioo a b) := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  have ci := increment_cont cp cq hp cf
  have ch : ContinuousOn (halfAbel b (increment P Q F b)) (Icc a b) := by
    apply halfRow_continuous (G := fun _ y => increment P Q F b y)
    exact ci.comp continuous_snd.continuousOn fun _ h => h.2
  apply halfAbel_injective ch (halfRow_continuous (incRow_cont cp hp cf))
  intro t ht
  have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1.le
  rw [halfAbel_sq ht.2 (ci.mono sub),incRow_swapped d cq hp (cf.mono sub) ht.2]
  exact congrArg (π * ·) (simplex_swap t b (incIntegrand_cont cp cq hp (cf.mono sub)))


theorem restored_abel (d : ∀ r, HasDerivAt P (Q r) r) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) (cf : ContinuousOn F (Icc a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    halfAbel b (restored P Q F b) t =
      ∫ y in Ioo t b, (√(y-t))⁻¹ * (P y / √(secantAvg P t y) * F y) := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  let g (y : ℝ) := √(P y) * F y
  have cg : ContinuousOn g (Icc a b) := cp.sqrt.continuousOn.mul cf
  have ci := increment_cont cp cq hp cf
  have hi (f : ℝ → ℝ) (c : ContinuousOn f (Icc a b)) :
      IntegrableOn (fun y => (√(y-t))⁻¹ * f y) (Ioo t b) :=
    halfRow_integrable (G := fun _ y => f y)
      (c.comp continuous_snd.continuousOn (fun _ h => h.2)) (Ioo_subset_Icc_self ht)
  have hsum : halfAbel b (restored P Q F b) t =
      halfAbel b g t + halfAbel b (increment P Q F b) t := by
    unfold halfAbel restored
    simp_rw [mul_add]
    exact integral_add (hi g cg) (hi _ ci)
  rw [hsum,increment_abel d cq hp cf ht,halfAbel,halfRow,
    ← integral_add (hi g cg) (halfRow_integrable (incRow_cont cp hp cf) (Ioo_subset_Icc_self ht))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y _
  dsimp only [g,incRow,slopeError]
  ring

end Thomson.Email

