module

public import AtlasDiskChord
public import AtlasDiskVelocity
public import AtlasDiskMatch
public import AtlasGlobeLattice

@[expose] public section

/-! # The interior comparison from an actual differentiated disk -/
noncomputable section
namespace Thomson.Competitor
open Real Planar Filter Topology Set Metric MeasureTheory

namespace DiskMatch

variable {n k : ℕ} {D S L J T H : ℝ} {q : Cells n k D S} {a : Param q L} {i : Fin k}
    {F : Vec → Point} {v : Index} {g : Strain}

theorem tile_size : ∀ᵐ x ∂centered, ‖x‖ ≤ 2 := by
  filter_upwards [Cylinder.Globe.centered_in_tile] with x hx
  exact Cylinder.tile_norm hx

theorem tile_sizes : ∀ᵐ z : Vec × Vec ∂centered.prod centered, ‖z.1‖ ≤ 2 ∧ ‖z.2‖ ≤ 2 := by
  let := centered_prob
  exact (Measure.quasiMeasurePreserving_fst.ae tile_size).and
    (Measure.quasiMeasurePreserving_snd.ae tile_size)

theorem near (m : DiskMatch a i J F) (t : DiskTaylor F (depth q i) H L)
    (small : g.norm2 ≤ 1/16) (met : ∀ x, ‖fderiv ℝ F 0 x‖^2 = quad g x)
    (mem : v ∈ m.localSet) (short : nodeRadius v ≤ 12*L) :
    NearMetric a i (m.label v) (fderiv ℝ F 0).toLinearMap v (L^2/depth q i^2) := by
  have pair (x y : Vec) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
      nearPair a i (m.label v) (fderiv ℝ F 0).toLinearMap v (L^2/depth q i^2) x y := by
    have hxy : ‖node v + y‖ ≤ 13*L :=
      (norm_add_le _ _).trans (by linarith only [DiskTaylor.node_norm v,hy,short,t.size])
    have b := t.near_bound small met (by linarith only [hx,t.size] : ‖x‖ ≤ 13*L) hxy
    rw [map_sub,map_add] at b
    unfold nearPair
    rw [m.center x (by linarith only [hx]),m.translate v mem y (by linarith only [hy])]
    exact b
  have hz : ‖(0:Vec)‖ ≤ 2 := by simp
  exact ⟨pair 0 0 hz hz, tile_size.mono (fun y hy => pair 0 y hz hy),
    tile_size.mono (fun x hx => pair x 0 hx hz),
    tile_sizes.mono (fun z h => pair z.1 z.2 h.1 h.2)⟩


theorem far (m : DiskMatch a i J F) (t : DiskTaylor F (depth q i) H L)
    (mem : v ∈ m.localSet) (long : 12*L < nodeRadius v) :
    ∀ᵐ z : Vec × Vec ∂centered.prod centered,
      Tangency (ray n (a.map i) z.1) (ray n (a.map (m.label v)) z.2)
        (fderiv ℝ F 0 (node v)) (fderiv ℝ F 0 z.1) (fderiv ℝ F 0 z.2)
          (nodeRadius v) L (depth q i ^ 2)⁻¹ := by
  filter_upwards [tile_sizes] with z hz
  have z0 : ‖(0:Vec)‖ ≤ 3 := by simp
  have a0 : ‖(0:Vec)‖ ≤ nodeRadius v := (norm_zero.trans_le (nodeRadius_nonneg v))
  refine ⟨?_,?_,?_⟩
  · simp only [ray,zero_smul,m.center _ z0,m.translate v mem _ z0,add_zero]
    exact t.offset (m.radius v mem)
  · intro s hs
    exact t.velocity long (m.radius v mem) a0 hz.1
      (fun w hw => by rw [ray,m.center _ hw,zero_add]) hs
  · intro s hs
    exact t.velocity long (m.radius v mem) (DiskTaylor.node_norm v) hz.2
      (fun w hw => m.translate v mem _ hw) (Icc_subset_Icc_left (by norm_num) hs)

def window (m : DiskMatch a i J F) (t : DiskTaylor F (depth q i) H L)
    (hl : 8 ≤ L) (det : g.det = 1) (small : g.norm2 ≤ 1/16)
    (cost : g.norm2 ≤ T/depth q i^2) (met : ∀ x, ‖fderiv ℝ F 0 x‖^2 = quad g x) :
    Window a i T J where
  strain := g
  det := det
  small := small
  cost := cost
  linear := (fderiv ℝ F 0).toLinearMap
  metric := met
  bounded := tile_size.mono fun x hx => (DiskTaylor.linear_lower small met x).2.trans
    (by linarith only [hl,hx])
  localSet := m.localSet
  label := m.label
  distinct := m.distinct
  curved := m.curved
  planar := m.planar
  near _ mem short := m.near t small met mem short
  range v mem _ := t.range (m.radius v mem)
  tangent _ mem long := m.far t mem long

end DiskMatch
end Thomson.Competitor

