module

public import GeoMixBounds
public import GeoAtlasPairs

@[expose] public section

/-! # Localized moments of the mixed derivatives on the common comparison disk -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

open DiskMoment.Green Metric

variable {d : Point → ℝ} {z : ℝ} {i k j : ℕ} {p : Center} {Y : Development}

variable {m : Bool} {w u v : Point}

theorem mixed_off (hz : 0 < z) (hi : Active m z j (d p.val) i)
    (w v : Point) (q : Center) (out : q ∉ closedBall p (testWidth z i)) :
    testOne d z j p v q = 0 ∧ testTwo d z j p w v q = 0 := by
  rw [mem_closedBall,dist_comm] at out
  exact tests_off hz hi w v (lt_of_not_ge out)

theorem mix_moments (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (hi : Active m z j (d p.val) i)
    (hy : Integrable (fun q : Center => Y q.val) round)
    (hw : ⟪p.val,w⟫ = 0) (hv : ⟪p.val,v⟫ = 0) :
    let μ := round.restrict (closedBall p (testWidth z i))
    vec (fderiv ℝ (mix d z j Y) p.val v) =
      DiskMoment.moment μ (testOne d z j p v) (values Y) ∧
    vec (fderiv ℝ (fderiv ℝ (mix d z j Y)) p.val w v) =
      DiskMoment.moment μ (testTwo d z j p w v) (values Y) := by
  obtain ⟨one,two⟩ := mixed_rep hd hz ht hy hw hv
  rw [← one.value,← two.value]
  exact ⟨vec_integral hy one.cont (fun q a => (mixed_off hz hi w v q a).1),
    vec_integral hy two.cont (fun q a => (mixed_off hz hi w v q a).2)⟩

theorem mix_identity (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (hi : Active m z j (d p.val) i)
    (hy : Integrable (fun q : Center => Y q.val) round)
    (hu : ⟪p.val,u⟫ = 0) (hv : ⟪p.val,v⟫ = 0) (hw : ⟪p.val,w⟫ = 0) :
    let μ := round.restrict (closedBall p (testWidth z i))
    coeff (mix d z j Y) p.val u v =
      metric μ (values Y) (testOne d z j p u) (testOne d z j p v) ∧
    change (mix d z j Y) p.val u v w =
      metricDeriv μ (values Y) (testOne d z j p u) (testOne d z j p v)
        (testTwo d z j p w u) (testTwo d z j p w v) := by
  obtain ⟨a,b⟩ := mix_moments hd hz ht hi hy hw hu
  obtain ⟨c,e⟩ := mix_moments hd hz ht hi hy hw hv
  rw [coeff,change,a,b,c,e]
  exact ⟨rfl,rfl⟩

theorem mix_tests :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
      ∀ {j : ℕ}, radius z j ≤ 1 → ∀ {p : Center} {m : Bool} {i : ℕ},
      Active m z j (d p.val) i → ∀ (w v : Point), ‖w‖ ≤ 1 → ‖v‖ ≤ 1 →
      ⟪p.val,w⟫ = 0 → ⟪p.val,v⟫ = 0 →
      let R := testWidth z i
      let μ := round.restrict (closedBall p R)
      Test μ (C/R^3) (testOne d z j p v) ∧ Test μ (C/R^4) (testTwo d z j p w v) := by
  obtain ⟨C,hc,b⟩ := test_bounds
  refine ⟨C,hc,?_⟩
  intro d hd z hz j ht p m i hi w v nw nv hw hv
  obtain ⟨one,two⟩ := mixed_rep hd hz ht (Y := fun _ => 0) (integrable_const _) hw hv
  have est := b hd hz ht hi w v nw nv hw hv
  exact ⟨Test.localize ⟨one.cont.aestronglyMeasurable,ae_of_all _ (fun q => (est q).1),one.mass⟩
      (ae_of_all _ fun q h => (mixed_off hz hi w v q h).1),
    Test.localize ⟨two.cont.aestronglyMeasurable,ae_of_all _ (fun q => (est q).2),two.mass⟩
      (ae_of_all _ fun q h => (mixed_off hz hi w v q h).2)⟩

end Thomson.DyadicGeo.ShellMix

