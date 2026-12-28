module

public import CellLaw
public import CellInterchange

@[expose] public section

/-!
# Equal-weight average of six cell laws

An equal mixture preserves the support bound and Gaussian tiling law.
Any measurable map that permutes the six summands preserves the mixture.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open MeasureTheory
open scoped ENNReal

def mix (m : Fin 6 → Measure Vec) : Measure Vec :=
  (1/6 : ℝ≥0∞) • ∑ i, m i

variable {m : Fin 6 → Measure Vec}

theorem mix_prob (p : ∀ i, IsProbabilityMeasure (m i)) :
    IsProbabilityMeasure (mix m) := by
  let := p
  have mass : (∑ i, m i) Set.univ = 6 := by simp [Measure.finsetSum_apply]
  constructor
  rw [mix,Measure.smul_apply,smul_eq_mul,mass,one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]

theorem mix_bound {R : ℝ} (h : ∀ i, ∀ᵐ y ∂m i, quad Strain.zero y ≤ R) :
    ∀ᵐ y ∂mix m, quad Strain.zero y ≤ R := by
  unfold mix
  exact Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr (fun i _ => h i)) _

/-- Permutation invariance itself holds even without normalization. -/
theorem mix_map (_p : ∀ i, IsProbabilityMeasure (m i)) {f : Vec → Vec} (mf : Measurable f)
    (e : Fin 6 ≃ Fin 6) (h : ∀ i, (m i).map f = m (e i)) :
    (mix m).map f = mix m := by
  ext s hs
  rw [Measure.map_apply mf hs, mix, Measure.smul_apply, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.finsetSum_apply]
  have eq (i : Fin 6) : m i (f ⁻¹' s) = m (e i) s := by
    rw [← Measure.map_apply mf hs, h]
  simp_rw [eq]
  rw [Equiv.sum_comp e (fun i => m i s)]

theorem mix_tile (p : ∀ i, IsProbabilityMeasure (m i)) (h : ∀ i, Tiling (m i)) :
    Tiling (mix m) := by
  intro g hg hd t ht z
  let := p
  let F := fun i y => gauss g t (node i + y - z)
  have hi (i : Index) (j : Fin 6) : Integrable (F i) (m j) := by
    exact gauss_map_integrable hg
      (show Measurable (fun y => node i + y - z) by fun_prop) ht
  have mix_eq (i : Index) :
      (∫ y, F i y ∂mix m) = 1/6 * ∑ j, ∫ y, F i y ∂m j := by
    rw [mix,integral_smul_measure,smul_eq_mul,
      integral_finsetSum_measure (fun j _ => hi i j),
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have sum : HasSum (fun i => ∑ j, ∫ y, F i y ∂m j) (∑ _j : Fin 6, 1/t) :=
    hasSum_sum (fun j _ => h j hg hd ht z)
  have mass : 1/6 * (∑ _j : Fin 6, 1/t) = 1/t := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  change HasSum (fun i => ∫ y, F i y ∂mix m) (1/t)
  simp_rw [mix_eq]
  exact mass ▸ sum.mul_left (1/6)

end Thomson.Competitor.Planar
