module

public import GeoMixRefMetric
public import GeoMixJets

@[expose] public section

/-! # The mixed reference map on the exact projection of a sphere -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open StrainProduct MeasureTheory Spherical RoundCenter SourceKernel
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {d : Point → ℝ} {z : ℝ} {j : ℕ} {p : Center} {Z : Point →L[ℝ] ℂ}

theorem mix_reference_jet (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (zero : Z p.val = 0) {w v : Point} (hw : ⟪p.val,w⟫ = 0) (hv : ⟪p.val,v⟫ = 0) :
    fderiv ℝ (mix d z j Z) p.val v = attenuation d z j p • Z v ∧
    fderiv ℝ (fderiv ℝ (mix d z j Z)) p.val w v =
      slope d z j p w • Z v + slope d z j p v • Z w := by
  have iz : Integrable (fun q : Center => Z q.val) round := by
    let : CompactSpace Center := compact_sphere
    exact (show Continuous (fun q : Center => Z q.val) from Z.continuous.comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ws (k : ℕ) (hk : k ∈ indices true z j (d p.val)) : width z k ≤ 1 :=
    (width_le hz (mem_indices.mp hk).1).trans ht
  have off (k : ℕ) (hk : k ∈ indices true z j (d p.val)) :
      smoothed Z (width z k) p.val = 0 := by
    rw [smoothed,Function.comp_apply,normalizeRay_self p.property,
      reference (width_pos hz k) ((ws k hk).trans (by norm_num)) Z p,zero,smul_zero]
  obtain ⟨one,two⟩ := mix_jets hd hz ht iz p w v
  constructor
  · rw [one,attenuation,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [off k hk,(reference_jet (width_pos hz k) (ws k hk) zero hv hw).1,
      smul_zero,add_zero,smul_smul]
  · rw [two,slope,slope,Finset.sum_smul,Finset.sum_smul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨dv,dd⟩ := reference_jet (width_pos hz k) (ws k hk) zero hv hw
    have dw := (reference_jet (width_pos hz k) (ws k hk) zero hw hv).1
    rw [off k hk,dd,dv,dw,smul_zero,smul_zero,zero_add,add_zero,smul_smul,smul_smul]

theorem mix_reference_error :
    ∃ A : ℝ, 0 < A ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
    ∀ {j : ℕ}, radius z j ≤ 1 → ∀ {p : Center} {m : Bool} {i : ℕ},
    Active m z j (d p.val) i → ∀ {Z : Point →L[ℝ] ℂ}, Z p.val = 0 →
    ∀ u v w : Point, ⟪p.val,u⟫ = 0 → ⟪p.val,v⟫ = 0 → ⟪p.val,w⟫ = 0 →
    ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    (∀ x y : Point, ⟪p.val,x⟫ = 0 → DiskMoment.dot (vec (Z x)) (vec (Z y)) = ⟪x,y⟫) →
    |coeff (mix d z j Z) p.val u v - ⟪u,v⟫| +
      testWidth z i * |change (mix d z j Z) p.val u v w| ≤ A * (testWidth z i)^2 := by
  obtain ⟨C,c,b⟩ := slope_bound
  refine ⟨1+4*C,by positivity,?_⟩
  intro d hd z hz j ht p m i hi Z zero u v w hu hv hw nu nv nw base
  obtain ⟨nn,up,e⟩ := attenuation_bounds hd hz ht hi
  exact metric_from_jet (testWidth_pos hz i) nn up e (b hd hz ht hi)
    u v w hu hv hw nu nv nw base (fun _ hx => mix_reference_jet hd hz ht zero hw hx)

end Thomson.DyadicGeo.ShellMix
