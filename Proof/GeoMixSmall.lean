module

public import GeoMixMetric
public import InverseTolerance

@[expose] public section

/-! # Simultaneous scales and tolerances for the mixed disk estimate -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

open Real RadialStars

variable {n : ℕ} {g : Ground n} {t z δ r B : ℝ} {j i : ℕ}

theorem aver_small (g : Ground n) (p : Center) (hn : 0 < n) (hh : h n ≤ δ)
    (ht : 0 ≤ t) (small : t ≤ δ) (hr : 0 ≤ r) (top : r ≤ δ) (hδ : δ ≤ 1) :
    √(aver g t r p) ≤ 2*δ := by
  have d := ht.trans small
  have a {u : ℝ} (hu : 0 ≤ u) (le : u ≤ δ) : u^4 ≤ δ^2 := by
    have b := mul_le_of_le_one_right hu (le.trans hδ)
    rw [show u^4 = (u^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) ((sq u).le.trans (b.trans le)) 2
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have l : localSq g t r p ≤ t^2 := min_le_left _ _
  unfold aver
  linarith only [a hr top,a (h_pos hn).le hh,l,pow_le_pow_left₀ ht small 2,sq_nonneg δ]

structure ScaleData (g : Ground n) (t z : ℝ) (j : ℕ) (B : ℝ) : Prop where
  population : 0 < n
  spacing_le : spacing n ≤ 1/100
  mesh : h n ≤ 1/1000
  tol : 0 < t
  tol_le : t < 1/100000
  pos : 0 < z
  base : 32*h n ≤ z
  top : radius z j ≤ 1/8
  small : ∀ i ≤ j, ∀ p : Center, B * √(aver g t (radius z i) p) ≤ 1/60


theorem uniform_scales (hb : 0 < B) :
    ∃ w τ : ℝ, 0 < w ∧ 0 < τ ∧ ∀ᶠ n in atTop,
      ∀ (g : Ground n) (t : ℝ), 0 < t → t ≤ τ → ∀ j, radius (32*h n) j < 2*w →
      ScaleData g t (32*h n) j B := by
  let δ := min (1/200000 : ℝ) (1/(120*B))
  have pos : 0 < δ := by unfold δ; positivity
  have u : δ ≤ 1/200000 := min_le_left _ _
  have v : δ * (120*B) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 120*B)).mp (min_le_right _ _)
  refine ⟨δ/2,δ,by positivity,pos,?_⟩
  filter_upwards [eventually_gt_atTop 0,Flux.small_eventually,
    h_zero.eventually (ge_mem_nhds pos)] with n hn sp hh
  intro g t ht small j top
  have hz : 0 < 32*h n := mul_pos (by norm_num) (h_pos hn)
  have r : radius (32*h n) j ≤ δ := by linarith only [top]
  refine ⟨hn,sp,by linarith only [hh,u],ht,by linarith only [small,u],hz,le_rfl,
    by linarith only [r,u],?_⟩
  intro i hi p
  have a := aver_small g p hn hh ht.le small (rpos hz i).le ((rmono hz hi).trans r)
    (by linarith only [u])
  linarith only [mul_le_mul_of_nonneg_left a hb.le,v]

theorem ScaleData.metric (s : ScaleData g t z j B) (est : ControlsMix B)
    {C : ℝ} {A : CleanAtlas g t C} (pair : A.PairControl) (D : CleanCap g t)
    {p : Center} {m : Bool} (hi : Active m z j (clearance g t p.val) i)
    (fit : D.fits p (4*testWidth z i)) :
    LocalMetric (mix (clearance g t) z j (A.source D)) p (radius z i)
      (B * √(aver g t (radius z i) p)) := by
  have low := rmono s.pos (Nat.zero_le i)
  rw [radius, pow_zero,one_mul] at low
  exact est pair s.population s.tol.le D (clearance_lip g t) s.pos
    (s.top.trans (by norm_num)) hi
    (by linarith only [low,s.base,h_pos s.population]) ((rmono s.pos hi.1).trans s.top) fit


theorem uniform_mixed_family :
    ∃ B w τ : ℝ, 0 < B ∧ ControlsMix B ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (g : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      ∃ (C : ℝ) (A : CleanAtlas g t C), 0 < C ∧ A.PairControl ∧
      ∀ j, radius (32*h n) j < 2*w → ScaleData g t (32*h n) j B := by
  obtain ⟨B,hb,est⟩ := controls_mix
  obtain ⟨w,τ,hw,ht,scale⟩ := uniform_scales hb
  obtain ⟨C,hc,fam⟩ := clean_pair_family
  refine ⟨B,w,min τ (1/200000),hb,est,hw,by positivity,?_⟩
  filter_upwards [scale,eventually_gt_atTop 0,Flux.small_eventually,
    h_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1000))] with n data hn sp hh
  intro g t pos low
  obtain ⟨a,b⟩ := le_min_iff.mp low
  obtain ⟨A,pair⟩ := fam g hn pos.le (by linarith only [b]) sp hh
  exact ⟨C,A,hc,pair,data g t pos a⟩

end Thomson.DyadicGeo.ShellMix

