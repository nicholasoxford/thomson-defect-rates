module

public import AtlasCurveBound
public import AtlasPlaneKernel
public import AtlasPlanarPacking

@[expose] public section

/-!
# Exterior interactions in a planar chart

The first displacement travels on a symmetric line, the second on a
segment. Both velocities are bounded and the first acceleration vanishes.
Reflection in the first cell converts the centered-difference estimate
into an inverse fourth power bound on the neutral interaction.
-/
noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory Planar Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : Strain} (A : Vec →ₗ[ℝ] E) (realize : ∀ v, ‖A v‖^2 = quad g v)

include realize

theorem planar_node_bounds (hg : g.norm2 ≤ 1/16) (i : Index) :
    2*nodeRadius i/3 ≤ ‖A (node i)‖ ∧ ‖A (node i)‖ ≤ 3*nodeRadius i/2 := by
  have nn := nodeRadius_nonneg i
  have sq : nodeRadius i ^ 2 = quad Strain.zero (node i) :=
    Real.sq_sqrt (quad_zero_nonneg _)
  have bd := quad_bounds hg (node i)
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [realize]
    linarith only [sq,bd.1,sq_nonneg (nodeRadius i)]
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [realize]
    linarith only [sq,bd.2,sq_nonneg (nodeRadius i)]

theorem planeKernel_realized (i : Index) (x y : Vec) :
    planeKernel g i x y = ‖A x - (A (node i) + A y)‖⁻¹ := by
  change (√(quad g (node i + y - x)))⁻¹ = _
  rw [← realize, Real.sqrt_sq (norm_nonneg _), map_sub, map_add, norm_sub_rev]

variable {B : ℝ} {i : Index}

theorem planar_line_distance (hg : g.norm2 ≤ 1/16) (hB : 1 ≤ B)
    (far : 12*B ≤ nodeRadius i) {x y : Vec} (hx : ‖A x‖ ≤ B) (hy : ‖A y‖ ≤ B)
    {s t : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    nodeRadius i / 2 ≤ ‖s • A x - (A (node i) + t • A y)‖ ∧
    ‖s • A x - (A (node i) + t • A y)‖ ≤ (2*B)*nodeRadius i := by
  have one : ‖s • A x‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hs)).trans hx
  have two : ‖t • A y‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  have u := planar_node_bounds A realize hg i
  have e := norm_sub_le (t • A y) (s • A x)
  rw [norm_sub_rev, add_sub_assoc]
  constructor
  · have b := norm_sub_le (A (node i) + (t • A y - s • A x)) (t • A y - s • A x)
    rw [add_sub_cancel_right] at b
    linarith only [one,two,e,b,u.1,far]
  · apply (norm_add_le _ _).trans
    linarith only [one,two,e,u.2,far,nodeRadius_nonneg i,mul_le_mul_of_nonneg_right hB (nodeRadius_nonneg i)]

theorem planar_line_difference (hg : g.norm2 ≤ 1/16) (hB : 1 ≤ B)
    (far : 12*B ≤ nodeRadius i) {x y : Vec} (hx : ‖A x‖ ≤ B) (hy : ‖A y‖ ≤ B) :
    |(planeKernel g i x y + planeKernel g i (-x) y - 2*planeKernel g i 0 y) -
     (planeKernel g i x 0 + planeKernel g i (-x) 0 - 2*planeKernel g i 0 0)| ≤
    2*(1000*(4*(2*B)^2)^3 * (nodeRadius i ^ 4)⁻¹) := by
  let X := fun s : ℝ => s • A x
  let Y := fun t : ℝ => A (node i) + t • A y
  have dX (s : ℝ) (_ : s ∈ Icc (-1:ℝ) 1) : HasDerivAt X (A x) s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const (A x)
  have dY (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt Y (A y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (A y)).const_add (A (node i))
  have h := CoulombJet.curve_distance_difference
    (X' := fun _ => A x) (X'' := fun _ => 0) (Y' := fun _ => A y)
    dX (fun s _ => hasDerivAt_const s _) dY
    (by linarith only [hB,far] : 0 < nodeRadius i) (by linarith only [hB] : 1 ≤ 2*B)
    (le_refl (0:ℝ))
    (fun _ hs _ ht => planar_line_distance A realize hg hB far hx hy hs ht)
    (fun _ _ => by linarith only [hB,hx]) (fun _ _ => by linarith only [hB,hy])
    (fun _ _ => by simp)
  simp only [planeKernel_realized A realize, map_neg, map_zero, add_zero]
  simp only [X,Y,one_smul, neg_smul, zero_smul, add_zero, zero_mul] at h
  exact h.trans_eq (by ring)

theorem planar_far_bound (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (hB : 1 ≤ B)
    (cell : ∀ᵐ x ∂centered, ‖A x‖ ≤ B) (far : 12*B ≤ nodeRadius i) :
    |term centered g (node i)| ≤ 1000*(4*(2*B)^2)^3 * (nodeRadius i ^ 4)⁻¹ := by
  let := centered_prob
  obtain ⟨hi,eq⟩ := plane_kernel hg hd i
  rw [← eq]
  apply neutral_bound centered_reflect hi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae cell,
    Measure.quasiMeasurePreserving_snd.ae cell] with z hx hy
  exact planar_line_difference A realize hg hB far hx hy

end Thomson.Competitor

