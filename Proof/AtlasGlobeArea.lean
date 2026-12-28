module

public import AtlasGlobeInverse
public import AtlasChartLaw

@[expose] public section

/-!
# Exact area and unit mass on every retained inverse tile

The map used on the reference parallelogram is the restriction of
the same inverse that is used on its entire label disk. All derivative
and injectivity hypotheses of the area formula are discharged here.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set Planar MeasureTheory
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

theorem MixedBox.measurable_backward (M : MixedBox) : Measurable M.backward := by
  classical
  let c := M.grid (Classical.choice (inferInstance : Nonempty Grid))
  have eq : M.target.piecewise M.backward (fun _ => c) = M.backward := by
    funext p
    by_cases h : p ∈ M.target
    · exact piecewise_eq_of_mem _ _ _ h
    rw [piecewise_eq_of_notMem _ _ _ h]
    change c = M.grid (Function.invFunOn M.label M.Q p)
    rw [Function.invFunOn_neg (show ¬∃ q ∈ M.Q, M.label q = p from h)]
  rw [←eq]
  exact M.backward_lipschitz.continuousOn.measurable_piecewise continuous_const.continuousOn
    M.open_target.measurableSet

theorem tile_norm {x : Grid} (inside : x ∈ tile) : ‖x‖ ≤ 2 := by
  obtain ⟨p,hp,rfl⟩ := inside
  have u : |p.1-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
  have v : |p.2-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith only [hp.2.1],by linarith only [hp.2.2]⟩
  have y : |(p.1-1/2)+(p.2-1/2)/2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp u,abs_le.mp v]
  have b : √(3:ℝ) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have l : 1 ≤ √(3:ℝ) := le_sqrt_of_sq_le (by norm_num)
  have a : √(2/√(3:ℝ)) ≤ 2 :=
    sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ (by positivity)).mpr (by linarith only [l])⟩
  simp only [reference,latticeMap,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    max_le_iff]
  constructor
  · rw [←mul_sub,show p.1+p.2/2-(1/2+1/2/2) = (p.1-1/2)+(p.2-1/2)/2 by ring,
      abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) y).trans a
  · rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (sqrt_nonneg _),abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc
      _ ≤ 2*2*((1:ℝ)/2)/2 := by gcongr
      _ ≤ _ := by norm_num

namespace Globe.Mesh
variable {m n : ℕ} {y : Center} {v w : Grid} (g : Mesh m n)

theorem shift_deriv (y : Center) (v : Grid) :
    HasFDerivAt (g.shift y) (g.h • ContinuousLinearMap.id ℝ Grid) v :=
  ((g.h • ContinuousLinearMap.id ℝ Grid).hasFDerivAt (x := v)).const_add _

theorem inverse_measurable (y : Center) : Measurable (g.inverse y) :=
  (g.patch y).measurable_backward.comp
    (show Continuous (g.shift y) from continuous_iff_continuousAt.mpr
      (fun v => (g.shift_deriv y v).continuousAt)).measurable

theorem sphere_measurable (y : Center) : Measurable (g.sphere y) :=
  (chart_cont _).measurable.comp (g.inverse_measurable y)

theorem inverse_inj (deep : g.Deep y) (fv : g.Fits y v) (fw : g.Fits y w)
    (eq : g.inverse y v = g.inverse y w) : v = w := by
  have a : (g.patch y).forward (g.inverse y v) = g.shift y v :=
    ((g.patch y).backward_spec (g.target deep fv)).2
  have b : (g.patch y).forward (g.inverse y w) = g.shift y w :=
    ((g.patch y).backward_spec (g.target deep fw)).2
  rw [eq,b,shift,shift] at a
  exact (smul_right_injective Grid g.pos.ne' (add_left_cancel a)).symm

theorem inverse_det (deep : g.Deep y) (fit : g.Fits y v) :
    DifferentiableAt ℝ (g.inverse y) v ∧
      (fderiv ℝ (g.inverse y) v).det = (radius n ^ 2)⁻¹ := by
  let F := (g.grid (owner m y)).chart (g.leaf y)
  let Q := (g.grid (owner m y)).tile (g.leaf y)
  have reg : Q.Regular := (g.grid (owner m y)).reg (g.leaf y)
  let D := fderiv ℝ (g.patch y).backward (g.shift y v)
  have back : HasFDerivAt (g.patch y).backward D (g.shift y v) :=
    (F.potential.backward_deriv Q.x reg.range le_rfl (g.target deep fit)).differentiableAt.hasFDerivAt
  have total : HasFDerivAt (g.inverse y)
      (D.comp (g.h • ContinuousLinearMap.id ℝ Grid)) v :=
    back.comp v (g.shift_deriv y v)
  have det : (D (1,0)).1*(D (0,1)).2-(D (0,1)).1*(D (1,0)).2 = 1*1-0*0 :=
    F.potential.backward_area Q.x reg.range le_rfl (g.target deep fit) (1,0) (0,1)
  refine ⟨total.differentiableAt,?_⟩
  rw [total.fderiv,det_formula]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have sq : g.h^2 = (radius n ^ 2)⁻¹ := by rw [h,one_div,inv_pow]
  rw [←sq]
  linear_combination g.h^2 * det

theorem tile_fit (room : 131072 ≤ g.cuts.d y) (hv : v ∈ tile) : g.Fits y v :=
  (tile_norm hv).trans (by linarith only [room])

theorem tile_law (deep : g.Deep y) (room : 131072 ≤ g.cuts.d y) :
    centered.map (g.sphere y) = (Competitor.area n).restrict (g.sphere y '' tile) := by
  apply chart_law g.size (pole (select y)) (g.inverse_measurable y)
    (D := fun v => fderiv ℝ (g.inverse y) v)
  · exact fun _ u _ w => g.inverse_inj deep (g.tile_fit room u) (g.tile_fit room w)
  · exact fun _ h => (g.inverse_det deep (g.tile_fit room h)).1.hasFDerivAt.hasFDerivWithinAt
  · exact fun _ h => (g.inverse_det deep (g.tile_fit room h)).2
  · exact fun _ h => (g.local_owner deep (g.inverse_near deep (g.tile_fit room h))).1
  · exact fun _ h => (g.local_owner deep (g.inverse_near deep (g.tile_fit room h))).2.1

theorem tile_mass (deep : g.Deep y) (room : 131072 ≤ g.cuts.d y) :
    Competitor.area n (g.sphere y '' tile) = 1 := by
  have law := congrArg (fun μ : Measure Center => μ univ) (g.tile_law deep room)
  simp only [Measure.map_apply (g.sphere_measurable y) MeasurableSet.univ,
    preimage_univ,centered_prob.measure_univ,Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at law
  exact law.symm

end Globe.Mesh
end Thomson.Competitor.Cylinder
