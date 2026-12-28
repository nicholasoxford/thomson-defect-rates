module

public import AtlasPaths
public import AtlasPlanarLines

@[expose] public section

/-! # The complete exterior comparison for a family of cell maps -/
noncomputable section
namespace Thomson.Competitor
open Planar MeasureTheory Real Set
attribute [local instance] sphereMeas sphereBorel

variable {n k : ℕ} {D S L J : ℝ} {q : Cells n k D S} {i j : Fin k}

/-- The smoothness is tested only along straight segments in the reference cell. -/
structure Param (q : Cells n k D S) (L : ℝ) where
  map : Fin k → Vec → Center
  meas : ∀ i, Measurable (map i)
  zero : ∀ i, map i 0 = q.sites i
  center : ∀ i, q.sites i = q.centers i
  push : ∀ i, centered.map (map i) = (area n).restrict (q.cell i)
  paths : ∀ i, ∀ᵐ u ∂centered,
    Nonempty (PathData (ray n (map i) u) L (depth q i ^ 2)⁻¹)

namespace Param

variable (a : Param q L)

def price (i j : Fin k) : Vec → Vec → ℝ := patchKernel n (a.map i) (a.map j)

theorem integral (i j : Fin k) :
    NeutralIntegrable centered (a.price i j) ∧ neutral centered (a.price i j) = entry q i j :=
  patch_kernel (a.meas i) (a.meas j) (a.zero i) (a.zero j) (a.push i) (a.push j)

theorem start (i j : Fin k) (x y : Vec) :
    ‖ray n (a.map i) x 0 - ray n (a.map j) y 0‖ = spacing q i j := by
  simp only [ray,zero_smul,a.zero,a.center,scaled_norm q.size,spacing]

include a in
theorem remote_entry (hL : 1 ≤ L) (far : 4*L ≤ spacing q i j) :
    |entry q i j| ≤ remoteFactor L *
      (((spacing q i j)^4)⁻¹ + (depth q i ^ 2)⁻¹ * ((spacing q i j)^3)⁻¹) := by
  let := centered_prob
  obtain ⟨hi,eq⟩ := a.integral i j
  rw [← eq]
  refine neutral_bound centered_reflect hi ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (a.paths i),
    Measure.quasiMeasurePreserving_snd.ae (a.paths j)] with z hx hy
  have h := hx.some.remote hy.some hL (by positivity) (a.start i j z.1 z.2) far
  simpa only [price,patch_norm q.size,ray,one_smul,neg_smul,zero_smul] using h

end Param

theorem remoteFactor_nn (L : ℝ) : 0 ≤ remoteFactor L := by
  unfold remoteFactor
  positivity


theorem Param.remote (a : Param q L) (hL : 1 ≤ L) (hJ : 0 < J) {s : Finset (Fin k)}
    (distances : ∀ j ∈ s, max (4*L) (depth q i / J) ≤ spacing q i j) :
    (∑ j ∈ s, entry q i j) ≤ outsideCost D J (remoteFactor L) / depth q i ^ 2 :=
  exterior_sphere (remoteFactor_nn L) hJ
    (fun j hj => (max_le_max (by linarith : 1 ≤ 4*L) le_rfl).trans (distances j hj))
    (fun j hj => (le_abs_self _).trans (a.remote_entry hL (le_of_max_le_left (distances j hj))))

theorem plane_remote {g : Strain} (A : Vec →ₗ[ℝ] Point) (realize : ∀ v, ‖A v‖^2 = quad g v)
    (small : g.norm2 ≤ 1/16) (det : g.det = 1) (hL : 1 ≤ L) (hJ : 0 < J)
    (cell : ∀ᵐ x ∂centered, ‖A x‖ ≤ L) {d : ℝ} (hd : 0 < d)
    {s : Set Index} (distances : ∀ v ∈ s, max (12*L) (d/J) ≤ nodeRadius v) :
    -(planeCost J (remoteFactor L) / d^2) ≤ ∑' v : s, term centered g (node v.val) :=
  exterior_plane small det (remoteFactor_nn L) hJ hd
    (fun v hv => (max_le_max (by linarith : 1 ≤ 12*L) le_rfl).trans (distances v hv))
    (fun v hv => (abs_le.mp
      (planar_far_bound A realize small det hL cell (le_of_max_le_left (distances v hv)))).1)

end Thomson.Competitor

