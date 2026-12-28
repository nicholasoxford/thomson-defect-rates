module

public import AtlasDebit
public import CellEven

@[expose] public section

/-! # Expressing the planar row as a signed interaction -/
noncomputable section
namespace Thomson.Competitor
open MeasureTheory Planar

def planeKernel (g : Strain) (i : Index) (x y : Vec) :=
  kernel g (node i + y - x)

theorem plane_kernel {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (i : Index) :
    NeutralIntegrable centered (planeKernel g i) ∧
      neutral centered (planeKernel g i) = term centered g (node i) := by
  let := centered_prob
  have mf : Measurable (fun y : Vec => node i + y) := by fun_prop
  have one := (heat_interchange (μ := centered) hg mf
    (fun _ ht => centered_tile.bound hg hd ht (node i))).2.1
  have md : Measurable (fun z : Vec × Vec => node i + (z.1-z.2)) := by fun_prop
  have two := (heat_interchange (μ := centered.prod centered) hg md
    (fun _ ht => centered_tile.smear_bound hg hd ht i)).2.1
  have m : Measurable (fun y : Vec => kernel g (node i + y)) := (kernel_meas g).comp mf
  have neg : Integrable (fun y : Vec => kernel g (node i + y)) (centered.map Neg.neg) := by
    rw [centered_reflect]
    exact one
  have val : (∫ x, kernel g (node i - x) ∂centered) =
      ∫ x, kernel g (node i + x) ∂centered := by
    have eq := integral_map (μ := centered) measurable_neg.aemeasurable m.aestronglyMeasurable
    rw [centered_reflect] at eq
    simpa only [sub_eq_add_neg] using eq.symm
  have dbl : Integrable (fun z : Vec × Vec => kernel g (node i + z.2 - z.1))
      (centered.prod centered) := by
    simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,add_sub_assoc] using two.swap
  constructor
  · refine ⟨?_,?_,dbl⟩
    · change Integrable (fun y => planeKernel g i 0 y) centered
      simpa only [planeKernel,sub_zero] using one
    · simpa only [Function.comp_def,planeKernel,add_zero,sub_eq_add_neg] using
        neg.comp_measurable measurable_neg
  · unfold neutral term planeKernel
    simp only [add_zero,sub_zero]
    rw [val,integral_prod_symm _ dbl]
    ring

end Thomson.Competitor

