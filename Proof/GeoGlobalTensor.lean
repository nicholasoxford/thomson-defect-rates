module

public import GeoOrientShell
public import GeoStretchRaw

@[expose] public section

/-!
# One tensor for the entire sphere, independent of the center of the circle

The tensor is intrinsic on the chart domain. The arbitrary choice of a
representative has no effect. The zero extension is locally zero off the
domain wherever the clearance still exceeds the inner cutoff margin.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology Real Spherical RoundCenter SourceKernel DiskMoment
open scoped RealInnerProductSpace
variable {Y Z : Development} {p : Center} {a x y : Point}

namespace MapFamily

theorem same_coeff {G : MapFamily} (hy : Y ∈ G.maps p) (hz : Z ∈ G.maps p)
    (x y : Point) : coeff Y p.val x y = coeff Z p.val x y := by
  obtain ⟨ξ,b,u,v⟩ := G.compatible p Y Z hy hz
  have e := (G.regular p Y hy).rotate (G.regular p Z hz) v
  have unit : star ξ * ξ = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one u (by decide),one_pow,Complex.ofReal_one]
  have dot_eq (a b : ℂ) : dot (vec a) (vec b) = (star a * b).re := by
    simp only [dot,vec,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [coeff,coeff,e,e,dot_eq,dot_eq,star_mul]
  congr 1
  linear_combination (star (fderiv ℝ Z p.val x) * fderiv ℝ Z p.val y) * unit

open Classical in
def tensor (G : MapFamily) : AngularTensor :=
  fun a p => if h : (G.maps p).Nonempty then Frame.raw h.choose a p.val else 0

variable {G : MapFamily}

theorem tensor_eq (hy : Y ∈ G.maps p) (a) :
    G.tensor a p = Frame.raw Y a p.val := by
  have h : (G.maps p).Nonempty := ⟨Y,hy⟩
  rw [tensor,dite_eq_left h]
  exact Frame.raw_eq (same_coeff h.choose_spec hy) a

theorem tensor_near (hy : Y ∈ G.maps p) (a) :
    G.tensor a =ᶠ[𝓝 p] fun q => Frame.raw Y a q.val := by
  filter_upwards [G.local_chart p Y hy] with q h
  exact tensor_eq h a

theorem tensor_positive {X V : Center → Point} {cx : Continuous X} {cv : Continuous V}
    (h : Y ∈ (G.positiveMaps cx cv).maps p) (a) :
    G.tensor a =ᶠ[𝓝 p] fun q => Frame.raw Y a q.val := by
  obtain ⟨U,hu,e⟩ := G.coeff_positive h
  refine (tensor_near hu a).trans ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually e] with q hq
  exact (Frame.raw_eq (x := q.val) hq a).symm

theorem germs (hy : Y ∈ G.maps p) : ∀ᶠ q in 𝓝 p, MapGerm Y q.val := by
  filter_upwards [G.local_chart p Y hy] with q h
  exact G.regular q Y h

end MapFamily
end Thomson.DyadicGeo

