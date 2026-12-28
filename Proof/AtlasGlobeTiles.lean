module

public import AtlasGlobeOverlap
public import AtlasTiles

@[expose] public section

/-!
# Finite spherical tiles from the retained sites

The indexing bijection is independent of the path bound. Site,
frame, overlap, exact mass, depth, coverage and diameter are supplied
by the actual charts. The remaining input is the differential path
estimate on each closed reference tile.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Planar Real MeasureTheory
attribute [local instance] sphereMeas sphereBorel

variable {m n : ℕ} {M L : ℝ} (g : Mesh m n)

def count (bound : Good M) := @Fintype.card (g.samples M) (g.samples_finite bound).fintype

def listing (bound : Good M) : Fin (g.count bound) ≃ (g.samples M) :=
  (@Fintype.equivFin (g.samples M) (g.samples_finite bound).fintype).symm

def entry (bound : Good M) (i : Fin (g.count bound)) : Center := (g.listing bound i).val

theorem entry_mem (bound : Good M) (i : Fin (g.count bound)) :
    g.entry bound i ∈ g.samples M := (g.listing bound i).property

theorem entry_injective (bound : Good M) : Function.Injective (g.entry bound) :=
  fun _ _ eq => (g.listing bound).injective (Subtype.ext eq)

theorem entry_zero (bound : Good M) (i : Fin (g.count bound)) :
    g.sphere (g.entry bound i) 0 = g.entry bound i :=
  g.sphere_zero (g.deep_at bound (g.entry_mem bound i).2)

def PathInput (M L : ℝ) : Prop :=
  ∀ y ∈ g.samples M, ∀ u ∈ tile,
    Nonempty (PathData (ray n (g.sphere y) u) L (g.cuts.d y ^ 2)⁻¹)

def tiles (bound : Good M) (paths : g.PathInput M L) :
    Tiles g.cuts (g.count bound) (M+3584) L where
  map i := g.sphere (g.entry bound i)
  patch i := g.cell (g.entry bound i)
  bound := by linarith only [bound.2]
  inj := by
    intro i j eq
    change g.sphere (g.entry bound i) 0 = g.sphere (g.entry bound j) 0 at eq
    rw [g.entry_zero bound i,g.entry_zero bound j] at eq
    exact g.entry_injective bound eq
  measurable i := g.sphere_measurable _
  meas i := (g.cell_compact (g.deep_at bound (g.entry_mem bound i).2)
    (g.room_at bound (g.entry_mem bound i).2)).measurableSet
  overlap i j ne := g.overlap bound (g.entry_mem bound i) (g.entry_mem bound j)
    (fun eq => ne (g.entry_injective bound eq))
  push i := g.tile_law (g.deep_at bound (g.entry_mem bound i).2)
    (g.room_at bound (g.entry_mem bound i).2)
  diameter i z hz := by
    rw [g.entry_zero]
    exact (g.cell_dist (g.deep_at bound (g.entry_mem bound i).2)
      (g.room_at bound (g.entry_mem bound i).2) hz).trans (by linarith only [bound.2])
  thick i := by
    rw [g.entry_zero]
    exact le_trans (by linarith only [bound.2] : (1:ℝ) ≤ M) (g.entry_mem bound i).2
  cover z hz := by
    obtain ⟨y,hy,mem⟩ := g.cover bound hz
    obtain ⟨i,eq⟩ := (g.listing bound).surjective ⟨y,hy⟩
    have id : g.entry bound i = y := congrArg Subtype.val eq
    exact ⟨i,by rw [id]; exact mem⟩
  paths i := by
    rw [g.entry_zero]
    filter_upwards [centered_in_tile] with u hu
    exact paths _ (g.entry_mem bound i) u hu

end Thomson.Competitor.Cylinder.Globe.Mesh
