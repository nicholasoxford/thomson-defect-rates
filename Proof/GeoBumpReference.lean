module

public import GeoKernelBounds
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-! # The averaged linear reference map on the sphere -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Filter Topology Spherical RoundCenter
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℝ}

theorem reference (hr : 0 < r) (rs : r ≤ 2) (Z : Point →L[ℝ] E) (z : Center) :
    average Z (bump r) z.val = (1-r^2/16) • Z z.val := by
  let : CompactSpace Center := compact_sphere
  let T := Submodule.reflection (Submodule.span ℝ {z.val})
  have flip (q : Center) : T q.val = (2-dist z.val q.val^2) • z.val - q.val := by
    unfold T
    rw [CapLip.dist_sq,Submodule.reflection_singleton_apply,z.property]
    simp only [RCLike.ofReal_one,one_pow, div_one,two_smul]
    rw [← add_smul,show 2-(2-2*⟪z.val,q.val⟫) = ⟪z.val,q.val⟫ + ⟪z.val,q.val⟫ by ring]
  have fix : T z.val = z.val := by rw [flip,dist_self]; norm_num [two_smul]
  let K (q : Center) := bump r (z.val-q.val)
  let F (q : Center) := K q • Z q.val
  have cK : Continuous K := (bump_smooth r).continuous.comp
    (continuous_const.sub continuous_subtype_val)
  have cF : Continuous F := cK.smul (Z.continuous.comp continuous_subtype_val)
  have iF : Integrable F round := cF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have t := invariant T
  have comp := integral_map (μ := round) t.measurable.aemeasurable cF.aestronglyMeasurable
  rw [t.map_eq] at comp
  have iK : Integrable K round := Spherical.integrable cK
  have iD : Integrable (fun q => K q * dist z.val q.val^2) round :=
    Spherical.integrable (cK.mul ((continuous_const.dist continuous_subtype_val).pow 2))
  have mass : (∫ q, K q ∂round) = 1 := bump_mass hr rs z
  have cost : (∫ q, K q * dist z.val q.val^2 ∂round) = r^2/8 := bump_moment hr rs z
  have same (q : Center) : K (act T q) = K q := by
    have d : ‖z.val-T q.val‖ = ‖z.val-q.val‖ := by
      exact (congrArg (fun a => ‖a-T q.val‖) fix.symm).trans (by rw [← map_sub,T.norm_map])
    change bump r (z.val-T q.val) = _
    unfold K bump
    rw [d]

  have sum (q : Center) :
      F q + F (act T q) = (2*K q - K q * dist z.val q.val^2) • Z z.val := by
    unfold F
    rw [same,← smul_add,show (act T q).val = T q.val from rfl,flip,map_sub,map_smul,
      add_sub_cancel,smul_smul]
    congr 1
    ring
  have total : (2:ℝ) • average Z (bump r) z.val = (2 - r^2/8) • Z z.val := by
    change (2:ℝ) • (∫ q, F q ∂round) = _
    rw [two_smul]
    conv_lhs => rhs; rw [comp]
    have iT : Integrable (fun x => F (act T x)) round := t.integrable_comp_of_integrable iF
    rw [← integral_add iF iT]
    simp_rw [sum]
    rw [integral_smul_const,integral_sub (iK.const_mul 2) iD,
      integral_const_mul,mass,cost,mul_one]
  have eq := congrArg (fun u : E => (1/2:ℝ) • u) total
  simpa only [smul_smul, show (1/2:ℝ)*2=1 by ring,one_smul,
    show (1/2:ℝ)*(2-r^2/8) = 1-r^2/16 by ring] using eq

end Thomson.DyadicGeo.SourceKernel

