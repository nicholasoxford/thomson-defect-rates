module

public import AtlasGlobeSite

@[expose] public section

/-!
# Distinct sampled cells have disjoint area

Two parameters over a common point differ by a lattice vector.
Interior representatives force this vector to be zero. Reversing
the displacement at that point then recovers both centers.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Planar MeasureTheory Set Real
attribute [local instance] sphereMeas sphereBorel

variable {m n : ℕ} {y z : Center} {u v p : Grid} {M : ℝ} (g : Mesh m n)

theorem cell_compact (deep : g.Deep y) (room : 131072 ≤ g.cuts.d y) :
    IsCompact (g.cell y) := by
  have cont : ContinuousOn (g.inverse y) tile :=
    fun _ h => (g.inverse_det deep (g.tile_fit room h)).1.continuousAt.continuousWithinAt
  exact tile_compact.image_of_continuousOn ((chart_cont _).comp_continuousOn cont)

theorem sample_label (deep : g.Deep y) (s : g.site y) (fit : g.Fits y u) :
    ∃ i : Index, g.label (g.sphere y u) = g.h • (u + node i) := by
  obtain ⟨i,base⟩ := s
  obtain ⟨j,eq⟩ := g.inverse_label deep fit
  refine ⟨i+j,?_⟩
  rw [eq,shift,base,node_add,smul_add,smul_add]
  abel

theorem collision (bound : Good M) (one : y ∈ g.samples M) (two : z ∈ g.samples M)
    (x : p ∈ OpenSquare) (w : v ∈ tile)
    (eq : g.sphere y (reference p) = g.sphere z v) : y = z := by
  have first := g.deep_at bound one.2
  have second := g.deep_at bound two.2
  have fu : g.Fits y (reference p) :=
    g.tile_fit (g.room_at bound one.2) ⟨p,open_subset x,rfl⟩
  have fv := g.tile_fit (g.room_at bound two.2) w
  obtain ⟨i,a⟩ := g.sample_label first one.1 fu
  obtain ⟨j,b⟩ := g.sample_label second two.1 fv
  rw [eq,b] at a
  have same := smul_right_injective Grid g.pos.ne' a
  have step : reference p = v + node (j-i) := by
    rw [node_sub,←add_sub_assoc,same,add_sub_cancel_right]
  have hit := lattice_unique x w step
  have rev := g.reverse first fu
  rw [eq,hit] at rev
  exact rev.symm.trans (g.reverse second fv)

theorem overlap (bound : Good M) (one : y ∈ g.samples M) (two : z ∈ g.samples M)
    (ne : y ≠ z) : Competitor.area n (g.cell y ∩ g.cell z) = 0 := by
  have meas := (g.cell_compact (g.deep_at bound two.2) (g.room_at bound two.2)).measurableSet
  have law : centered.map (g.sphere y) = (Competitor.area n).restrict (g.cell y) :=
    g.tile_law (g.deep_at bound one.2) (g.room_at bound one.2)
  have ref : Measurable reference :=
    (latticeMap_continuous.sub continuous_const).measurable
  have empty : (g.sphere y ∘ reference) ⁻¹' g.cell z ∩ OpenSquare = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨v,hv,eq⟩,hp⟩
    exact ne (g.collision bound one two hp hv eq.symm)
  rw [inter_comm,←Measure.restrict_apply meas,←law,centered_open,Measure.map_map
    (g.sphere_measurable y) ref,Measure.map_apply ((g.sphere_measurable y).comp ref) meas,
    Measure.restrict_apply (meas.preimage ((g.sphere_measurable y).comp ref)),empty,measure_empty]

theorem card_bound (bound : Good M) (s : Finset Center) (sub : (s:Set Center) ⊆ g.samples M) :
    s.card ≤ n := by
  have h := measure_biUnion_finset₀ (s := s) (f := g.cell) (μ := Competitor.area n)
    (fun _ u _ v ne => g.overlap bound (sub u) (sub v) ne)
    (fun _ u => (g.cell_compact (g.deep_at bound (sub u).2)
      (g.room_at bound (sub u).2)).measurableSet.nullMeasurableSet)
  have mass : ∀ y ∈ s, Competitor.area n (g.cell y) = 1 :=
    fun y hy => g.tile_mass (g.deep_at bound (sub hy).2) (g.room_at bound (sub hy).2)
  have big := measure_mono (μ := Competitor.area n) (subset_univ (⋃ y ∈ s, g.cell y))
  rw [h,Finset.sum_congr rfl mass] at big
  simpa [Competitor.area] using big

theorem samples_finite (bound : Good M) : (g.samples M).Finite := by
  by_contra inf
  obtain ⟨s,sub,len⟩ := Set.Infinite.exists_subset_card_eq inf (n+1)
  have le := g.card_bound bound s sub
  omega

end Thomson.Competitor.Cylinder.Globe.Mesh
