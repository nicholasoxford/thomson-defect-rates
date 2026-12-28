module

public import GeoMixMoments
public import GeoMixRefScreen
public import GeoKernelDensity

@[expose] public section

/-!
# Quantitative control of the actual smoothed development across changes of scale

All comparison terms, including cross products at different scales, use the
same cap. The conclusion uses the field radius, not a smaller averaging width.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

open DiskMoment.Green Real

theorem mixed_disk :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} {g : Ground n} {t C : ℝ} {A : CleanAtlas g t C},
      A.PairControl → ∀ (D : CleanCap g t) {d : Point → ℝ}, LipschitzWith 1 d →
      ∀ {z : ℝ}, 0 < z → ∀ {j : ℕ}, radius z j ≤ 1 →
      ∀ {p : Center} {m : Bool} {i : ℕ}, Active m z j (d p.val) i →
      D.fits p (4*testWidth z i) →
      LocalMetric (mix d z j (A.source D)) p (testWidth z i)
        (B * diskError g t p (testWidth z i)) := by
  obtain ⟨K,hk,tests⟩ := mix_tests
  obtain ⟨L,hl,ref⟩ := screen_metric_error
  have nn := pairFactor_nonneg
  refine ⟨3/2*K^2*pairFactor+L, by positivity,?_⟩
  intro n g t C A pair D d hd z hz j ht p m i hi fit
  have hr := testWidth_pos hz i
  have hs : 4*testWidth z i ≤ 1 := by
    unfold testWidth
    linarith only [(rmono hz hi.1).trans ht]
  obtain ⟨F⟩ := Gnomonic.exists_frame p
  obtain ⟨my,mz,cost⟩ := pair D F hr hs fit
  have hy := A.finite D
  have iz : Integrable (fun q : Center => F.screen q.val) round := by
    let : CompactSpace Center := compact_sphere
    exact (show Continuous (fun q : Center => F.screen q.val) from F.screen.continuous.comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨mix_germ hd hz hy j p,?_⟩
  intro u v w hu hv hw nu nv nw
  obtain ⟨f,f'⟩ := tests hd hz ht hi w u nw nu hw hu
  obtain ⟨a,a'⟩ := tests hd hz ht hi w v nw nv hw hv
  have e := ref hd hz ht hi F u v w hu hv hw nu nv nw
  obtain ⟨cy,dy⟩ := mix_identity hd hz ht hi hy hu hv hw
  obtain ⟨cz,dz⟩ := mix_identity hd hz ht hi iz hu hv hw
  rw [cz,dz] at e
  rw [cy,dy]
  exact metric_estimate hr hk.le hl.le (diskIntegral_nonneg g t p _) my mz f a f' a' cost e

def ControlsMix (B : ℝ) : Prop :=
  ∀ {n : ℕ} {g : Ground n} {t C : ℝ} {A : CleanAtlas g t C},
    A.PairControl → 0 < n → 0 ≤ t →
    ∀ (D : CleanCap g t) {d : Point → ℝ}, LipschitzWith 1 d →
    ∀ {z : ℝ}, 0 < z → ∀ {j : ℕ}, radius z j ≤ 1 →
    ∀ {p : Center} {m : Bool} {i : ℕ}, Active m z j (d p.val) i →
    2*h n ≤ radius z i → radius z i ≤ 1/8 → D.fits p (4*testWidth z i) →
    LocalMetric (mix d z j (A.source D)) p (radius z i)
      (B * √(aver g t (radius z i) p))

theorem controls_mix : ∃ B : ℝ, 0 < B ∧ ControlsMix B := by
  obtain ⟨K,hk,est⟩ := mixed_disk
  refine ⟨512*K*(1+18*512^2),by positivity,?_⟩
  intro n g t C A pair hn ht D d hd z hz j top p m i hi low high fit
  obtain ⟨germ,b⟩ := est pair D hd hz top hi fit
  have r := testWidth_pos hz i
  have e : radius z i = 512 * testWidth z i := by unfold testWidth; ring
  have q := diskError_density g hn ht p low high r (testWidth_le hz (le_refl i)) e.le
  refine ⟨germ,?_⟩
  intro u v w hu hv hw nu nv nw
  have a := (b u v w hu hv hw nu nv nw).trans (mul_le_mul_of_nonneg_left q hk.le)
  nth_rw 1 [e]
  linarith only [a,abs_nonneg (coeff (mix d z j (A.source D)) p.val u v - ⟪u,v⟫)]

end Thomson.DyadicGeo.ShellMix

