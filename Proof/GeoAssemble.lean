module

public import GeoTensorPatches
public import GoelMaps
public import GeoStretchLocal

@[expose] public section

/-! # Assembly of the global stretch and the exact collar periods -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

open Real RadialStars ShellField

variable {n : ℕ} {g : Ground n} {t z B C H θ : ℝ} {j : ℕ}
    {o : Center} {A : CleanAtlas g t C}

theorem ScaleData.controlled (s : ScaleData g t z j B) (est : ControlsMix B)
    (pair : A.PairControl) : Controlled (s.maps A).tensor g t z j B := by
  intro p i hi
  by_cases h : ((s.maps A).maps p).Nonempty
  · obtain ⟨Y,hy⟩ := h
    exact Frame.scaled (MapFamily.tensor_near hy) (MapFamily.germs hy) (atlasMaps_three hy)
      (s.maps_metric est pair hy hi) (rpos s.pos i).le
      ((s.small i hi.1 p).trans (by norm_num))
  · have off := s.vacant hi h
    exact ⟨fun a => ⟨fun _ => 0,contDiffAt_const,off a⟩,Or.inl off⟩

theorem ScaleData.models (s : ScaleData g t z j B) (hb : 0 < B) (est : ControlsMix B)
    (pair : A.PairControl) (c : Collar g t H θ o)
    (hs : 2*z ≤ H*h n/2) (hθ : 0 < sin θ) :
    (s.positive A o θ).Models (realize (s.maps A).tensor g t z j) j o θ hθ := by
  have reg := (s.controlled est pair).regular s.pos (s.top.trans (by norm_num))
    hb.le s.small
  intro u
  obtain ⟨Y,hy,pos⟩ := s.positive_cover est pair c hs hθ u
  obtain ⟨sign,m⟩ := Frame.models (s.positive_near hy) (MapFamily.germs hy) (latitude_basis o hθ u) pos
  exact ⟨Y,hy,pos,sign,m.fits reg (s.collar_cut c hs u)⟩

theorem map_input : MapInput := by
  intro M hm
  obtain ⟨B,w,τ,hb,est,hw,ht,ev⟩ := uniform_mixed_family
  obtain ⟨K,hk,der⟩ := gates
  obtain ⟨a,b⟩ := angle_range hm (by norm_num : (1:ℝ) ≤ 128)
  have hθ := Real.sin_pos_of_pos_of_lt_pi a (lt_of_le_of_lt b (by linarith only [Real.pi_gt_three]))
  refine ⟨128,boundConstant (scalarBound K B),32,w,τ,by norm_num,
    constant_one (scalarBound_one hk.le hb.le),by norm_num,hw,ht,?_⟩
  filter_upwards [ev] with n data
  intro g t hp top _ j range
  obtain ⟨C,A,_,pair,scales⟩ := data g t hp top
  have s := scales j range
  have control := s.controlled est pair
  refine ⟨realize (s.maps A).tensor g t (32*h n) j,
    control.bounds s.pos s.top hb.le s.small hk.le der,?_⟩
  intro o c
  exact ⟨s.positive A o (angle M 128),hθ,s.models hb est pair c (by linarith) hθ⟩

theorem collar_input : CollarInput := map_input.stretch.developed.phase.collar

theorem geometry : Trade.Geometry :=
  geometry_of_field collar_input.localInput.field.field

end Thomson.DyadicGeo.ShellMix

