module

public import AtlasRemote
public import AtlasCompareLines

@[expose] public section

/-! # Signed difference of a curved cell interaction and its affine model -/
noncomputable section
namespace Thomson.Competitor
open Planar MeasureTheory Real

variable {n k : ℕ} {D S L C : ℝ} {q : Cells n k D S} {i j : Fin k}
  {A : Vec →ₗ[ℝ] Point} {g : Strain} {v : Index}

def signedPair (F : Vec → Vec → ℝ) (x y : Vec) :=
  (F x y + F (-x) y - 2*F 0 y) - (F x 0 + F (-x) 0 - 2*F 0 0)

theorem signedPair_sub (F G : Vec → Vec → ℝ) (x y : Vec) :
    signedPair (fun u w => F u w - G u w) x y = signedPair F x y - signedPair G x y := by
  unfold signedPair
  ring

theorem signedPair_plane (realize : ∀ x, ‖A x‖^2 = quad g x) (v : Index) (x y : Vec) :
    signedPair (planeKernel g v) x y =
    pathDifference (fun t => t • A x) (fun t => A (node v) + t • A y) := by
  simp only [signedPair,planeKernel_realized A realize,pathDifference,one_smul,
    neg_smul,zero_smul,map_neg,map_zero]

theorem Param.signedPair_price (a : Param q L) (i j : Fin k) (x y : Vec) :
    signedPair (a.price i j) x y =
    pathDifference (ray n (a.map i) x) (ray n (a.map j) y) := by
  simp only [signedPair,pathDifference,price,patch_norm q.size,ray,one_smul,neg_smul,zero_smul]


theorem Param.comparison (a : Param q L) (realize : ∀ x, ‖A x‖^2 = quad g x)
    (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (compare : ∀ᵐ z : Vec × Vec ∂centered.prod centered,
      |pathDifference (ray n (a.map i) z.1) (ray n (a.map j) z.2) -
       pathDifference (fun t => t • A z.1) (fun t => A (node v) + t • A z.2)| ≤ 2*C) :
    |entry q i j - term centered g (node v)| ≤ C := by
  let := centered_prob
  obtain ⟨hF,eqF⟩ := a.integral i j
  obtain ⟨hG,eqG⟩ := plane_kernel hg hd v
  rw [← eqF,← eqG,← neutral_sub hF hG]
  refine neutral_bound centered_reflect (hF.sub hG) ?_
  filter_upwards [compare] with z h
  change |signedPair (fun x y => a.price i j x y - planeKernel g v x y) z.1 z.2| ≤ _
  rw [signedPair_sub,a.signedPair_price,signedPair_plane realize]
  exact h

end Thomson.Competitor

