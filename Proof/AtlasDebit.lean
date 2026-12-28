module

public import CellLaw

@[expose] public section

/-!
# Second differences for two neutral cells

The signed interaction is the product average of a mixed difference.
Reflecting only the first variable preserves that average and turns
the pair of mixed differences into a difference of second differences.
-/
noncomputable section
namespace Thomson.Competitor
open MeasureTheory Planar

def neutral (μ : Measure Vec) (F : Vec → Vec → ℝ) :=
  F 0 0 - (∫ y, F 0 y ∂μ) - (∫ x, F x 0 ∂μ) +
    ∫ z : Vec × Vec, F z.1 z.2 ∂μ.prod μ

structure NeutralIntegrable (μ : Measure Vec) (F : Vec → Vec → ℝ) : Prop where
  right : Integrable (F 0) μ
  left : Integrable (fun x => F x 0) μ
  both : Integrable (fun z : Vec × Vec => F z.1 z.2) (μ.prod μ)

variable {μ : Measure Vec} {F G : Vec → Vec → ℝ}

theorem NeutralIntegrable.sub (hf : NeutralIntegrable μ F) (hg : NeutralIntegrable μ G) :
    NeutralIntegrable μ (fun x y => F x y - G x y) :=
  ⟨hf.right.sub hg.right, hf.left.sub hg.left, hf.both.sub hg.both⟩

theorem neutral_sub (hf : NeutralIntegrable μ F) (hg : NeutralIntegrable μ G) :
    neutral μ (fun x y => F x y - G x y) = neutral μ F - neutral μ G := by
  unfold neutral
  rw [integral_sub hf.right hg.right, integral_sub hf.left hg.left, integral_sub hf.both hg.both]
  ring

variable [IsProbabilityMeasure μ] {C : ℝ}

private theorem reflect_bound (symm : μ.map Neg.neg = μ) {f : Vec × Vec → ℝ}
    (hi : Integrable f (μ.prod μ))
    (h : ∀ᵐ z ∂μ.prod μ, |f z + f (-z.1,z.2)| ≤ 2*C) :
    |∫ z, f z ∂μ.prod μ| ≤ C := by
  let τ : Vec × Vec → Vec × Vec := Prod.map Neg.neg id
  have mp : MeasurePreserving τ (μ.prod μ) (μ.prod μ) := by
    refine ⟨by unfold τ; fun_prop, ?_⟩
    rw [show τ = Prod.map Neg.neg id from rfl,
      ← Measure.map_prod_map _ _ measurable_neg measurable_id, symm, Measure.map_id]
  have hi' := mp.integrable_comp_of_integrable hi
  have eq : (∫ z, (f ∘ τ) z ∂μ.prod μ) = ∫ z, f z ∂μ.prod μ := by
    have hm : AEStronglyMeasurable f ((μ.prod μ).map τ) := by
      rw [mp.map_eq]
      exact hi.aestronglyMeasurable
    exact (integral_map mp.measurable.aemeasurable hm).symm.trans
      (by rw [mp.map_eq])
  have bound : |∫ z, (f + f ∘ τ) z ∂μ.prod μ| ≤ ∫ _ : Vec × Vec, 2*C ∂μ.prod μ :=
    abs_integral_le_integral_abs.trans
      (integral_mono_ae (hi.add hi').abs (integrable_const _) h)
  rw [integral_add' hi hi', eq, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    integral_const, probReal_univ, one_smul] at bound
  linarith only [bound]

theorem neutral_bound (symm : μ.map Neg.neg = μ) (hf : NeutralIntegrable μ F)
    (h : ∀ᵐ z ∂μ.prod μ,
      |(F z.1 z.2 + F (-z.1) z.2 - 2*F 0 z.2) - (F z.1 0 + F (-z.1) 0 - 2*F 0 0)| ≤ 2*C) :
    |neutral μ F| ≤ C := by
  let f := fun z : Vec × Vec => F z.1 z.2 - F 0 z.2 - F z.1 0 + F 0 0
  have r := hf.right.comp_snd μ
  have l := hf.left.comp_fst μ
  have c : Integrable (fun _ : Vec × Vec => F 0 0) (μ.prod μ) := integrable_const _
  have i : Integrable f (μ.prod μ) := ((hf.both.sub r).sub l).add c
  have e : (∫ z, f z ∂μ.prod μ) = neutral μ F := by
    refine (integral_add ((hf.both.sub r).sub l) c).trans ?_
    rw [integral_sub' (hf.both.sub r) l, integral_sub' hf.both r,
      integral_fun_snd (F 0), integral_fun_fst (fun x => F x 0), integral_const]
    simp only [probReal_univ, one_smul, neutral]
    ring
  rw [← e]
  apply reflect_bound symm i
  filter_upwards [h] with z hz
  convert hz using 2
  unfold f
  ring

end Thomson.Competitor
