module

public import AtlasGlobeChord
public import AtlasGlobeTiles
public import AtlasGlobeTranslate
public import AtlasDiskMatch
public import AtlasEdge

@[expose] public section

/-!
# Matching a disk of labels in the spherical mesh

For a site at depth at least twice the threshold, every label in a
fixed fraction of the depth disk occurs. Conversely all sufficiently
close spherical samples arise from such labels. The lift is also
available for every point in the radius-three ball about each label.
-/

noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Planar Real

variable {m n r : ℕ} {M L : ℝ} (g : Mesh m n)
    (bound : Good M) (paths : g.PathInput M L) (hm : 2*(cost m+1) ≤ (4:ℝ)^r)

theorem depth_entry (i : Fin (g.count bound)) :
    Competitor.depth ((g.tiles bound paths).surface hm).cells i = g.cuts.d (g.entry bound i) := by
  change g.cuts.d (g.sphere (g.entry bound i) 0) = _
  rw [g.entry_zero bound i]

theorem spacing_entry (i j : Fin (g.count bound)) :
    Competitor.spacing ((g.tiles bound paths).surface hm).cells i j =
      radius n * dist (g.entry bound i) (g.entry bound j) := by
  change radius n * dist (g.sphere (g.entry bound i) 0) (g.sphere (g.entry bound j) 0) = _
  rw [g.entry_zero bound i,g.entry_zero bound j]

theorem guard (i : Fin (g.count bound)) :
    Guard ((g.tiles bound paths).surface hm).cells i L (1/10000) := by
  intro j ne _
  rw [g.spacing_entry bound paths hm i j]
  exact g.separation bound (g.entry_mem bound i) (g.entry_mem bound j)
    (fun h => ne (g.entry_injective bound h))

theorem disk_match (large : 4*1000000000*L ≤ M) (i : Fin (g.count bound))
    (deep : 2*M ≤ g.cuts.d (g.entry bound i)) :
    Nonempty (DiskMatch ((g.tiles bound paths).param hm) i 1000000000
      (fun x => scaledPoint n (g.sphere (g.entry bound i) x))) := by
  classical
  let y := g.entry bound i
  have mem : y ∈ g.samples M := g.entry_mem bound i
  let s : Set Index := {v | nodeRadius v ≤ g.cuts.d y/131072}
  have exists_label (v : Index) : ∃ j, v ∈ s → g.entry bound j = g.sphere y (node v) := by
    by_cases hv : v ∈ s
    · obtain ⟨j,eq⟩ := (g.listing bound).surjective
        ⟨g.sphere y (node v),g.local_node bound mem deep hv⟩
      exact ⟨j,fun _ => congrArg Subtype.val eq⟩
    exact ⟨i,fun h => (hv h).elim⟩
  choose label label_spec using exists_label
  have fit {v : Index} (hv : v ∈ s) : g.Fits y (node v) :=
    (node_sup_norm _).trans ((show nodeRadius v ≤ g.cuts.d y/131072 from hv).trans
      (by linarith only [mem.2,bound.2]))
  have inj : Set.InjOn label s := by
    intro u hu v hv eq
    apply node_injective
    apply g.sphere_injective (g.deep_at bound mem.2) (fit hu) (fit hv)
    rw [←label_spec u hu,←label_spec v hv,eq]
  have finite : s.Finite :=
    Set.Finite.of_injOn (t := Set.univ) (fun _ _ => Set.mem_univ _) inj Set.finite_univ
  have id : ∀ v, v ∈ finite.toFinset ↔ v ∈ s := fun _ => Set.Finite.mem_toFinset finite
  refine ⟨⟨finite.toFinset,label,?_,?_,?_,?_,fun _ _ => rfl,?_⟩⟩
  · exact fun u hu v hv => inj ((id u).mp hu) ((id v).mp hv)
  · intro j hj
    rw [g.depth_entry bound paths hm i,g.spacing_entry bound paths hm i j]
    change max (4*L) (g.cuts.d y/1000000000) ≤ radius n * dist y (g.entry bound j)
    apply (max_le (by linarith only [large,mem.2] : 4*L ≤ g.cuts.d y/1000000000)
      le_rfl).trans
    by_contra! near
    obtain ⟨v,_,hv,eq⟩ := g.relative_label bound mem (g.entry_mem bound j) near.le
    apply (Finset.mem_compl.mp hj)
    exact Finset.mem_image.mpr ⟨v,(id v).mpr hv,
      g.entry_injective bound ((label_spec v hv).trans eq)⟩
  · intro v hv
    rw [g.depth_entry bound paths hm i]
    have outside : ¬ nodeRadius v ≤ g.cuts.d y/131072 := fun rad => hv ((id v).mpr rad)
    change max (12*L) (g.cuts.d y/1000000000) ≤ nodeRadius v
    apply max_le <;> linarith only [not_le.mp outside,large,mem.2,bound.2]
  · intro v hv
    rw [g.depth_entry bound paths hm i]
    exact (id v).mp hv
  · intro v hv x hx
    change scaledPoint n (g.sphere (g.entry bound (label v)) x) =
      scaledPoint n (g.sphere y (node v+x))
    rw [label_spec v ((id v).mp hv), g.node_translate bound mem ((id v).mp hv) x hx]

end Thomson.Competitor.Cylinder.Globe.Mesh
