module

public import AtlasPlaneKernel
public import AtlasPush

@[expose] public section

/-!
# Uniform control at and near a lattice site

The two power integrals on either side of heat time one each contribute
two. This bounds the three averaged Coulomb terms uniformly, including
the self cell, and controls their errors under a relative perturbation.
-/
noncomputable section
namespace Thomson.Competitor
open MeasureTheory Planar Real Set

private theorem heat_four {f : ℝ → ℝ}
    (hi : IntegrableOn (fun t => f t / √t) (Ioi 0))
    (one : ∀ t > 0, f t ≤ 1) (mass : ∀ t > 0, f t ≤ 1/t) :
    (∫ t in Ioi (0:ℝ), f t / √t) ≤ 4 := by
  have a : IntegrableOn (fun t => f t / √t) (Ioc 0 1) :=
    hi.mono_set (fun _ h => h.1)
  have b := hi.mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))
  have small : IntegrableOn (fun t : ℝ => t ^ (-(1/2:ℝ))) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  have large := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one
  have le1 : (∫ t in Ioc (0:ℝ) 1, f t / √t) ≤ 2 := by
    calc
      _ ≤ ∫ t in Ioc (0:ℝ) 1, t ^ (-(1/2:ℝ)) := by
        refine integral_mono_ae a small ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t h
        change f t / √t ≤ t ^ (-(1/2:ℝ))
        rw [Real.rpow_neg h.1.le, ← Real.sqrt_eq_rpow, ← one_div]
        exact div_le_div_of_nonneg_right (one t h.1) (sqrt_nonneg _)
      _ = 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by norm_num)),
          Real.one_rpow, Real.zero_rpow (by norm_num)]
        norm_num
  have le2 : (∫ t in Ioi (1:ℝ), f t / √t) ≤ 2 := by
    calc
      _ ≤ ∫ t in Ioi (1:ℝ), t ^ (-3/2:ℝ) := by
        refine integral_mono_ae b large ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t h
        have p := zero_lt_one.trans (mem_Ioi.mp h)
        change f t / √t ≤ t ^ (-3/2:ℝ)
        rw [show (-3/2:ℝ) = -(1 + 1/2) by norm_num, Real.rpow_neg p.le,
          Real.rpow_add p, Real.rpow_one, ← Real.sqrt_eq_rpow, ← one_div, ← div_div]
        exact div_le_div_of_nonneg_right (mass t p) (sqrt_nonneg _)
      _ = 2 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one, Real.one_rpow]
        norm_num
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi a b]
  linarith only [le1,le2]

variable {g : Strain}

private theorem mean_four {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → Vec} (hg : g.norm2 ≤ 1/16) (mf : Measurable f)
    (mass : ∀ t > 0, (∫ x, gauss g t (f x) ∂μ) ≤ 1/t) :
    (∫ x, kernel g (f x) ∂μ) ≤ 4 := by
  have h := heat_interchange hg mf mass
  rw [← h.2.2]
  refine heat_four h.1 ?_ mass
  intro t ht
  have b := integral_mono (gauss_map_integrable (μ := μ) hg mf ht)
    (integrable_const (1:ℝ)) (fun x => gauss_map_le_one hg ht (f x))
  simpa using b

theorem plane_averages (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (i : Index) :
    (∫ y, planeKernel g i 0 y ∂centered) ≤ 4 ∧
    (∫ x, planeKernel g i x 0 ∂centered) ≤ 4 ∧
    (∫ z : Vec × Vec, planeKernel g i z.1 z.2 ∂centered.prod centered) ≤ 4 := by
  let := centered_prob
  have mf : Measurable (fun y : Vec => node i + y) := by fun_prop
  have md : Measurable (fun z : Vec × Vec => node i + (z.1-z.2)) := by fun_prop
  have one := mean_four (μ := centered) hg mf
    (fun _ ht => centered_tile.bound hg hd ht (node i))
  have two := mean_four (μ := centered.prod centered) hg md
    (fun _ ht => centered_tile.smear_bound hg hd ht i)
  refine ⟨by simpa only [planeKernel,sub_zero] using one, ?_, ?_⟩
  · have m : Measurable (fun y : Vec => kernel g (node i + y)) := (kernel_meas g).comp mf
    have eq := integral_map (μ := centered) measurable_neg.aemeasurable m.aestronglyMeasurable
    rw [centered_reflect] at eq
    simpa only [planeKernel,add_zero,sub_eq_add_neg] using eq.ge.trans one
  · rw [← integral_prod_swap]
    simpa only [planeKernel,Prod.fst_swap,Prod.snd_swap,add_sub_assoc] using two

private theorem mean_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f k : X → ℝ} (hf : Integrable f μ) (hk : Integrable k μ) {E : ℝ} (hE : 0 ≤ E)
    (b : (∫ x, k x ∂μ) ≤ 4) (h : ∀ᵐ x ∂μ, |f x - k x| ≤ E*k x) :
    |∫ x, f x - k x ∂μ| ≤ E*4 := by
  have e := integral_mono_ae (hf.sub hk).abs (hk.const_mul E) h
  rw [integral_const_mul] at e
  exact abs_integral_le_integral_abs.trans (e.trans (mul_le_mul_of_nonneg_left b hE))

theorem neutral_near (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (i : Index)
    {F : Vec → Vec → ℝ} (hf : NeutralIntegrable centered F) {E : ℝ} (hE : 0 ≤ E)
    (point : |F 0 0 - planeKernel g i 0 0| ≤ E)
    (right : ∀ᵐ y ∂centered, |F 0 y - planeKernel g i 0 y| ≤ E*planeKernel g i 0 y)
    (left : ∀ᵐ x ∂centered, |F x 0 - planeKernel g i x 0| ≤ E*planeKernel g i x 0)
    (both : ∀ᵐ z ∂centered.prod centered,
      |F z.1 z.2 - planeKernel g i z.1 z.2| ≤ E*planeKernel g i z.1 z.2) :
    |neutral centered F - term centered g (node i)| ≤ E*(1+3*4) := by
  obtain ⟨hi,eq⟩ := plane_kernel hg hd i
  obtain ⟨a,b,c⟩ := plane_averages hg hd i
  have r := mean_error hf.right hi.right hE a right
  have l := mean_error hf.left hi.left hE b left
  have d := mean_error hf.both hi.both hE c both
  rw [← eq, ← neutral_sub hf hi, neutral]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add point r)) l)) d).trans ?_)
  exact le_of_eq (by ring)

end Thomson.Competitor
