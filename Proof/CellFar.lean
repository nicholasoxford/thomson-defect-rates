module

public import CellCancellation
public import CellInterchange
public import CellLaw

@[expose] public section

/-!
# Far cells

Average opposite displacements before integrating time. For both the
single and double average the weight is bounded by a constant times
the squared cell radius divided by the squared distance.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory Set

variable {g : Strain} {t R : ℝ} {v : Vec}

private theorem avg_diff {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → Vec} (mf : Measurable f)
    (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (ht : 0 < t)
    (hv : 0 < quad g v) (far : 512*R ≤ quad g v)
    (supp : ∀ᵐ x ∂ν, quad Strain.zero (f x) ≤ 4*R)
    (symm : (∫ x, gauss g t (v-f x) ∂ν) = ∫ x, gauss g t (v+f x) ∂ν) :
    |(∫ x, gauss g t (v+f x) ∂ν) - gauss g t v| ≤
      5136 * (R / quad g v) * gauss g (t/4) v := by
  let D := fun x => gauss g t (v+f x) + gauss g t (v-f x) - 2*gauss g t v
  have bd : ∀ᵐ x ∂ν, ‖D x‖ ≤ 10272 * (R / quad g v) * gauss g (t/4) v := by
    filter_upwards [supp] with x hx
    have le : quad g (f x) ≤ 8*R := by linarith only [hx,(quad_bounds hg (f x)).2]
    rw [Real.norm_eq_abs]
    refine (gauss_second hg hd hv (by linarith only [le,far] : 64 * quad g (f x) ≤ quad g v)
      ht.le).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [le]) hv.le
  have h := norm_integral_le_of_norm_le_const bd
  have a : Integrable (fun x => gauss g t (v+f x)) ν := gauss_map_integrable (μ := ν) hg (measurable_const.add mf : Measurable
    (fun x => v + f x)) ht
  have b : Integrable (fun x => gauss g t (v-f x)) ν := gauss_map_integrable (μ := ν) hg (measurable_const.sub mf : Measurable
    (fun x => v - f x)) ht
  unfold D at h
  rw [integral_sub (f := fun x => gauss g t (v+f x) + gauss g t (v-f x)) (a.add b) (integrable_const _),integral_add a b,symm,
    integral_const,probReal_univ,one_smul,mul_one,Real.norm_eq_abs] at h
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩


variable {μ : Measure Vec} [IsProbabilityMeasure μ]

private theorem diff_supp (s : ∀ᵐ y ∂μ, quad Strain.zero y ≤ R) :
    ∀ᵐ z ∂μ.prod μ, quad Strain.zero (z.1-z.2) ≤ 4*R := by
  have m : Measurable (fun z : Vec × Vec => quad Strain.zero (z.1-z.2)) := by
    unfold quad
    fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le m measurable_const)).mpr
  filter_upwards [s] with x hx
  filter_upwards [s] with y hy
  change quad Strain.zero (x-y) ≤ 4*R
  linarith only [hx,hy,quad_add_sub Strain.zero x y,quad_zero_nonneg (x+y)]

theorem far_heat (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (ht : 0 < t)
    (hv : 0 < quad g v) (far : 512*R ≤ quad g v) (hR : 1 ≤ R)
    (s : ∀ᵐ y ∂μ, quad Strain.zero y ≤ R) (inv : μ.map Neg.neg = μ) :
    |gauss g t v - 2*spread μ g t v + smear μ g t v| ≤
      15408 * (R / quad g v) * gauss g (t/4) v := by
  have m : Measurable (fun x : Vec => gauss g t (v+x)) := by unfold gauss quad; fun_prop
  have one : |spread μ g t v - gauss g t v| ≤ 5136 * (R / quad g v) * gauss g (t/4) v := by
    refine avg_diff measurable_id hg hd ht hv far ?_ ?_
    · filter_upwards [s] with x hx
      linarith only [hx,hR]
    · have e := integral_map (μ := μ) (measurable_neg (G := Vec)).aemeasurable
        m.aestronglyMeasurable
      rw [inv] at e
      simpa only [id_eq,sub_eq_add_neg] using e.symm
  have two : |smear μ g t v - gauss g t v| ≤ 5136 * (R / quad g v) * gauss g (t/4) v := by
    refine avg_diff (measurable_fst.sub measurable_snd) hg hd ht hv far (diff_supp s) ?_
    have e := integral_prod_swap (μ := μ) (ν := μ)
      (fun z : Vec × Vec => gauss g t (v+(z.1-z.2)))
    simpa only [Prod.fst_swap,Prod.snd_swap,sub_eq_add_neg,neg_add_rev,neg_neg] using e
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp one).2,(abs_le.mp two).1],
    by linarith only [(abs_le.mp one).1,(abs_le.mp two).2]⟩

end Thomson.Competitor.Planar

