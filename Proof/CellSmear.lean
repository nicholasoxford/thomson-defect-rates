module

public import CellInterchange
public import CellLaw
public import CellStrained
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Heat integrals for neutral lattice cells

Averaging the tiling identity over a second independent displacement
preserves its mass. The resulting bound permits a separate heat integral
for each part of a row. At the origin only the point interaction vanishes.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory Set Filter

def heatRow (μ : Measure Vec) (g : Strain) (i : Index) (t : ℝ) :=
  (latticeGaussian g t i - 2*spread μ g t (node i) + smear μ g t (node i)) / √t

variable {μ : Measure Vec} [IsProbabilityMeasure μ] {g : Strain} {t : ℝ}

theorem Tiling.double (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (ht : 0 < t) :
    HasSum (fun i => smear μ g t (node i)) (1/t) := by
  let F := fun (i : Index) (p : Vec) => ∫ y, gauss g t (node i + y - p) ∂μ
  have hs (p : Vec) : HasSum (fun i => F i p) (1/t) := P hg hd ht p
  have bound : Integrable (fun p => ∑' i, F i p) μ := by
    simp_rw [fun p => (hs p).tsum_eq]
    exact integrable_const _
  have ms (i : Index) : AEStronglyMeasurable (F i) μ := by
    have h : Continuous (fun z : Vec × Vec => gauss g t (node i + z.2 - z.1)) := by
      unfold gauss quad
      fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  have nn (i : Index) (p : Vec) : 0 ≤ F i p := integral_nonneg fun _ => exp_nonneg _
  have h := hasSum_integral_of_dominated_convergence (F := F) (f := fun _ => 1/t) F ms
    (fun i => Eventually.of_forall fun p => (Real.norm_of_nonneg (nn i p)).le)
    (Eventually.of_forall fun p => (hs p).summable) bound (Eventually.of_forall hs)
  rw [integral_const, probReal_univ, one_smul] at h
  refine h.congr_fun fun i => ?_
  have mf : Measurable (fun z : Vec × Vec => node i + (z.1-z.2)) := by fun_prop
  rw [smear, integral_prod_symm _ (gauss_map_integrable (μ := μ.prod μ) hg mf ht)]
  simp only [F, ← add_sub_assoc]

theorem Tiling.row_sum (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (ht : 0 < t) :
    HasSum (fun i => heatRow μ g i t) ((latticeTheta g t - 1/t)/√t) := by
  have lattice : HasSum (latticeGaussian g t) (latticeTheta g t) :=
    (latticeGaussian_summable hg hd ht).hasSum
  have h := ((lattice.sub ((P.single hg hd ht).mul_left 2)).add (P.double hg hd ht)).div_const (√t)
  rw [show latticeTheta g t - 2*(1/t) + 1/t = latticeTheta g t - 1/t by ring] at h
  exact h

private theorem point_integral (hg : g.norm2 ≤ 1/16) (i : Index) :
    IntegrableOn (fun t => latticeGaussian g t i / √t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), latticeGaussian g t i / √t) = kernel g (node i) := by
  by_cases hi : i = (0,0)
  · subst i
    simp [latticeGaussian, kernel, node, site]
  have hn : node i ≠ 0 := by
    intro he
    have hq : 0 < quad Strain.zero (node i) := by
      rw [node, quad_zero, Triangle.site_sq]
      have pos := zero_lt_one.trans_le (Triangle.form_one hi)
      positivity
    simp [he,quad_zero] at hq
  simp only [latticeGaussian, ite_eq_right hi]
  exact ⟨gauss_integrable hg hn, gauss_integral hg hn⟩

theorem Tiling.smear_bound (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (ht : 0 < t) (i : Index) : smear μ g t (node i) ≤ 1/t := by
  have nn (j : Index) : 0 ≤ smear μ g t (node j) := integral_nonneg fun _ => exp_nonneg _
  simpa only [Finset.sum_singleton] using
    sum_le_hasSum ({i} : Finset Index) (fun j _ => nn j) (P.double hg hd ht)

theorem Tiling.spread_integral (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (v : Vec) :
    IntegrableOn (fun t => spread μ g t v / √t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), spread μ g t v / √t) = ∫ y, kernel g (v+y) ∂μ := by
  have mf : Measurable (fun y : Vec => v+y) := by fun_prop
  have h := heat_interchange (μ := μ) hg mf (fun _ ht => P.bound hg hd ht v)
  exact ⟨h.1, h.2.2⟩

theorem Tiling.smear_integral (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (i : Index) :
    IntegrableOn (fun t => smear μ g t (node i) / √t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), smear μ g t (node i) / √t) =
        ∫ y, ∫ x, kernel g (node i+y-x) ∂μ ∂μ := by
  have mf : Measurable (fun z : Vec × Vec => node i + (z.1-z.2)) := by fun_prop
  have h := heat_interchange (μ := μ.prod μ) hg mf (fun _ ht => P.smear_bound hg hd ht i)
  refine ⟨h.1, h.2.2.trans ?_⟩
  rw [integral_prod _ h.2.1]
  simp only [← add_sub_assoc]

theorem Tiling.row_integral (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (i : Index) :
    IntegrableOn (heatRow μ g i) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), heatRow μ g i t) = term μ g (node i) := by
  obtain ⟨hi, ei⟩ := point_integral hg i
  obtain ⟨hs, es⟩ := P.spread_integral hg hd (node i)
  obtain ⟨hdbl, edbl⟩ := P.smear_integral hg hd i
  have eq : heatRow μ g i = fun t => latticeGaussian g t i / √t -
      2 * (spread μ g t (node i) / √t) + smear μ g t (node i) / √t := by
    funext t
    rw [heatRow, add_div, sub_div, mul_div_assoc]
  rw [eq]
  refine ⟨(hi.sub (hs.const_mul 2)).add hdbl, ?_⟩
  refine (integral_add (hi.sub (hs.const_mul 2)) hdbl).trans ?_
  rw [integral_sub' hi (hs.const_mul 2),
    integral_const_mul, ei, es, edbl]
  rfl

end Thomson.Competitor.Planar

