module

public import GeoMixRep

@[expose] public section

/-! # Product-rule tests for every active shell, and their exact joint cancellation -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {d : Point → ℝ} {z : ℝ} {i k j : ℕ} {p : Center} {Y : Development}

def kernelOne (f : Point → ℝ) (r : ℝ) (x v : Point) (q : Center) : ℝ :=
  f x * first (bump r) x v q + fderiv ℝ f x v * bump r (x-q.val)

def kernelTwo (f : Point → ℝ) (r : ℝ) (x w v : Point) (q : Center) : ℝ :=
  f x * second (bump r) x w v q + fderiv ℝ f x w * first (bump r) x v q +
    fderiv ℝ f x v * first (bump r) x w q + fderiv ℝ (fderiv ℝ f) x w v * bump r (x-q.val)

def testOne (d : Point → ℝ) (z : ℝ) (j : ℕ) (p : Center) (v : Point) (q : Center) : ℝ :=
  ∑ k ∈ indices true z j (d p.val), kernelOne (auxiliary d z j k) (width z k) p.val v q

def testTwo (d : Point → ℝ) (z : ℝ) (j : ℕ) (p : Center) (w v : Point) (q : Center) : ℝ :=
  ∑ k ∈ indices true z j (d p.val), kernelTwo (auxiliary d z j k) (width z k) p.val w v q

theorem product_kernels {r : ℝ} (hr : 0 < r) (rs : r ≤ 1)
    (hy : Integrable (fun q : Center => Y q.val) round) {w v : Point}
    (hw : ⟪p.val,w⟫ = 0) (hv : ⟪p.val,v⟫ = 0) (f : Point → ℝ) :
    Rep Y (kernelOne f r p.val v) (fderiv ℝ f p.val v)
      (f p.val • fderiv ℝ (smoothed Y r) p.val v +
        fderiv ℝ f p.val v • (smoothed Y r) p.val) ∧
    Rep Y (kernelTwo f r p.val w v) (fderiv ℝ (fderiv ℝ f) p.val w v)
      (f p.val • fderiv ℝ (fderiv ℝ (smoothed Y r)) p.val w v +
        fderiv ℝ f p.val w • fderiv ℝ (smoothed Y r) p.val v +
        fderiv ℝ f p.val v • fderiv ℝ (smoothed Y r) p.val w +
        fderiv ℝ (fderiv ℝ f) p.val w v • (smoothed Y r) p.val) := by
  obtain ⟨a,b,c⟩ := three_kernels hr rs hy hw hv
  have b' := (three_kernels hr rs hy hv hw).2.1
  have one := (b.scale (f p.val)).add (a.scale (fderiv ℝ f p.val v)) hy
  have two := (((c.scale (f p.val)).add (b.scale (fderiv ℝ f p.val w)) hy).add
    (b'.scale (fderiv ℝ f p.val v)) hy).add (a.scale (fderiv ℝ (fderiv ℝ f) p.val w v)) hy
  simp only [mul_zero,mul_one,zero_add] at one two
  exact ⟨one,two⟩

theorem mixed_rep (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (hy : Integrable (fun q : Center => Y q.val) round) {w v : Point}
    (hw : ⟪p.val,w⟫ = 0) (hv : ⟪p.val,v⟫ = 0) :
    Rep Y (testOne d z j p v) 0 (fderiv ℝ (mix d z j Y) p.val v) ∧
    Rep Y (testTwo d z j p w v) 0 (fderiv ℝ (fderiv ℝ (mix d z j Y)) p.val w v) := by
  obtain ⟨one,two⟩ := mix_jets hd hz ht hy p w v
  obtain ⟨_,s,t⟩ := active_jet_sums hd hz ht p w v
  have u (k) (hk : k ∈ indices true z j (d p.val)) := product_kernels (width_pos hz k)
    ((width_le hz (mem_indices.mp hk).1).trans ht) hy hw hv (auxiliary d z j k)
  rw [one,two]
  constructor
  · rw [← s]
    exact Rep.sum hy (fun k hk => (u k hk).1)
  · rw [← t]
    exact Rep.sum hy (fun k hk => (u k hk).2)

end Thomson.DyadicGeo.ShellMix

