module

public import GeoStarContinuous
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# The derivative of an actual projected face

Normalize the three linear coordinates by their sum. On every ray meeting
the face these are exactly the barycentric weights used by the continuous
star chart. Differentiating the radial lift and the planar interpolation
shows that the same two velocity coefficients occur in both.
-/
noncomputable section
namespace Thomson.FineStar.Cycle
open Filter Topology DyadicGeo

def liftScale (L : FaceCoordinates) (p : Point) := (faceDenom L p)⁻¹

def faceWeight (L : FaceCoordinates) (a : Fin 3) (p : Point) :=
  liftScale L p * L a p

def faceMap (L : FaceCoordinates) (U V : ℂ) (p : Point) :=
  faceWeight L 1 p • U + faceWeight L 2 p • V

variable {x₀ x₁ x₂ p : Point} {L : FaceCoordinates}

private theorem lift_regular (good : 0 < faceDenom L p) (m : ℕ) :
    ContDiffAt ℝ m (liftScale L) p ∧ ∀ a, ContDiffAt ℝ m (faceWeight L a) p := by
  have linear (a : Fin 3) : ContDiffAt ℝ m (L a) p :=
    (L a).toContinuousLinearMap.contDiff.contDiffAt
  have den : ContDiffAt ℝ m (faceDenom L) p := ((linear 0).add (linear 1)).add (linear 2)
  have hs : ContDiffAt ℝ m (liftScale L) p := den.inv good.ne'
  exact ⟨hs,fun a => hs.mul (linear a)⟩

theorem faceMap_regular (good : 0 < faceDenom L p) (U V : ℂ) (m : ℕ) :
    ContDiffAt ℝ m (faceMap L U V) p := by
  have h := (lift_regular good m).2
  exact ((h 1).smul_const U).add ((h 2).smul_const V)

private theorem radial_lift
    (base : ∀ q, q = L 0 q • x₀ + L 1 q • x₁ + L 2 q • x₂)
    (good : 0 < faceDenom L p) :
    faceWeight L 1 p • (x₁-x₀) + faceWeight L 2 p • (x₂-x₀) = liftScale L p • p - x₀ := by
  have sum : faceWeight L 0 p + faceWeight L 1 p + faceWeight L 2 p = 1 := by
    rw [faceWeight,faceWeight,faceWeight,← mul_add,← mul_add]
    exact inv_mul_cancel₀ good.ne'
  have eq : liftScale L p • p =
      faceWeight L 0 p • x₀ + faceWeight L 1 p • x₁ + faceWeight L 2 p • x₂ := by
    simpa only [smul_add,smul_smul,faceWeight] using congrArg (fun v => liftScale L p • v) (base p)
  have start : faceWeight L 0 p • x₀ + faceWeight L 1 p • x₀ + faceWeight L 2 p • x₀ = x₀ := by
    rw [← add_smul,← add_smul,sum,one_smul]
  rw [eq,smul_sub,smul_sub]
  conv_rhs => rhs; rw [← start]
  abel

theorem face_velocity
    (base : ∀ q, q = L 0 q • x₀ + L 1 q • x₁ + L 2 q • x₂)
    (good : 0 < faceDenom L p) (U V : ℂ) (v : Point) :
    let b := fderiv ℝ (faceWeight L 1) p v
    let c := fderiv ℝ (faceWeight L 2) p v
    fderiv ℝ (faceMap L U V) p v = b • U + c • V ∧
    b • (x₁-x₀) + c • (x₂-x₀) =
      liftScale L p • v + fderiv ℝ (liftScale L) p v • p := by
  obtain ⟨reg,w⟩ := lift_regular good 1
  have ds := (reg.differentiableAt (by norm_num)).hasFDerivAt
  have db := ((w 1).differentiableAt (by norm_num)).hasFDerivAt
  have dc := ((w 2).differentiableAt (by norm_num)).hasFDerivAt
  constructor
  · exact DFunLike.congr_fun ((db.smul_const U).add (dc.smul_const V)).fderiv v
  · have h := (db.smul_const (x₁-x₀)).add (dc.smul_const (x₂-x₀))
    have d := (ds.smul (hasFDerivAt_id (𝕜 := ℝ) p)).sub_const x₀
    have cd : Continuous (faceDenom L) :=
      (((L 0).continuous_of_finiteDimensional).add (L 1).continuous_of_finiteDimensional).add
        (L 2).continuous_of_finiteDimensional
    have eq := h.unique (d.congr_of_eventuallyEq (by
      filter_upwards [cd.continuousAt.eventually (Ioi_mem_nhds good)] with q hq
      exact radial_lift base hq))
    exact DFunLike.congr_fun eq v

variable {n : ℕ} {x : Config n} {i j k : Fin n}

def rayCoords (li : LinearIndependent ℝ ![x₀,x₁,x₂]) : FaceCoordinates :=
  (Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])).ge).coord

theorem rayCoords_repr (li : LinearIndependent ℝ ![x₀,x₁,x₂]) (q : Point) :
    q = rayCoords li 0 q • x₀ + rayCoords li 1 q • x₁ + rayCoords li 2 q • x₂ := by
  let B := Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])).ge
  have h := B.sum_repr q
  rw [Fin.sum_univ_three] at h
  have base (a : Fin 3) : B a = ![x₀,x₁,x₂] a := Module.Basis.mk_apply _ _ a
  rw [base,base,base] at h
  exact h.symm

theorem rayCoords_weights (li : LinearIndependent ℝ ![x i,x j,x k]) (r : RayBary x p i j k) :
    let L := rayCoords li
    0 < faceDenom L p ∧ liftScale L p = r.scale ∧
      faceWeight L 1 p = r.b ∧ faceWeight L 2 p = r.c := by
  let L := rayCoords li
  have h (l : Fin 3) : r.scale * L l p =
      r.a * (if (0:Fin 3) = l then 1 else 0) +
      r.b * (if (1:Fin 3) = l then 1 else 0) +
      r.c * (if (2:Fin 3) = l then 1 else 0) := by
    have coord (m : Fin 3) : L l (![x i,x j,x k] m) = if m = l then 1 else 0 :=
      Module.Basis.mk_coord_apply
    have eq := congrArg (L l) r.ray
    simp only [map_add,map_smul,smul_eq_mul] at eq
    rw [← coord 0,← coord 1,← coord 2]
    exact eq
  have a : r.scale*L 0 p = r.a := by simpa using h 0
  have b : r.scale*L 1 p = r.b := by simpa using h 1
  have c : r.scale*L 2 p = r.c := by simpa using h 2
  have total : r.scale * faceDenom L p = 1 := by
    rw [faceDenom,mul_add,mul_add,a,b,c,r.total]
  have good : 0 < faceDenom L p := pos_of_mul_pos_right (by rw [total]; exact zero_lt_one)
    r.scale_pos.le
  have scale : liftScale L p = r.scale := (eq_inv_of_mul_eq_one_left total).symm
  exact ⟨good,scale,show faceWeight L 1 p = _ by rw [faceWeight,scale,b],
    show faceWeight L 2 p = _ by rw [faceWeight,scale,c]⟩

end Thomson.FineStar.Cycle
