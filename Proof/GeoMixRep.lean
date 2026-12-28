module

public import GeoMixJets
public import GeoMixRefWidth

@[expose] public section

/-! # Signed kernels recording their mass and the corresponding development integral -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {d : Point → ℝ} {z : ℝ} {i k j : ℕ} {p : Center} {Y : Development}

structure Rep (Y : Development) (f : Center → ℝ) (m : ℝ) (u : ℂ) : Prop where
  cont : Continuous f
  mass : (∫ q, f q ∂round) = m
  value : (∫ q : Center, f q • Y q.val ∂round) = u

namespace Rep
variable {f g : Center → ℝ} {a b : ℝ} {u v : ℂ}

theorem finite (h : Rep Y f a u) : Integrable f round := by
  let : CompactSpace Center := compact_sphere
  exact h.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem finiteY (h : Rep Y f a u) (hy : Integrable (fun q : Center => Y q.val) round) :
    Integrable (fun q : Center => f q • Y q.val) round := by
  let : CompactSpace Center := compact_sphere
  exact hy.locallyIntegrable.integrable_smul_left_of_hasCompactSupport h.cont
    (HasCompactSupport.of_compactSpace _)

theorem scale (h : Rep Y f a u) (c : ℝ) :
    Rep Y (fun q => c * f q) (c*a) (c • u) := by
  refine ⟨continuous_const.mul h.cont,?_,?_⟩
  · rw [integral_const_mul,h.mass]
  · simp_rw [mul_smul]
    rw [integral_smul,h.value]

theorem add (h : Rep Y f a u) (k : Rep Y g b v)
    (hy : Integrable (fun q : Center => Y q.val) round) :
    Rep Y (fun q => f q + g q) (a+b) (u+v) := by
  refine ⟨h.cont.add k.cont,?_,?_⟩
  · rw [integral_add h.finite k.finite,h.mass,k.mass]
  · simp_rw [add_smul]
    rw [integral_add (h.finiteY hy) (k.finiteY hy),h.value,k.value]

theorem sum {F : ℕ → Center → ℝ} {M : ℕ → ℝ} {U : ℕ → ℂ} {s : Finset ℕ}
    (hy : Integrable (fun q : Center => Y q.val) round)
    (h : ∀ k ∈ s, Rep Y (F k) (M k) (U k)) :
    Rep Y (fun q => ∑ k ∈ s, F k q) (∑ k ∈ s, M k) (∑ k ∈ s, U k) := by
  refine ⟨continuous_finsetSum s (fun k hk => (h k hk).cont),?_,?_⟩
  · rw [integral_finsetSum s (fun k hk => (h k hk).finite)]
    exact Finset.sum_congr rfl fun k hk => (h k hk).mass
  · simp_rw [Finset.sum_smul]
    rw [integral_finsetSum s (fun k hk => (h k hk).finiteY hy)]
    exact Finset.sum_congr rfl fun k hk => (h k hk).value

end Rep

theorem three_kernels {r : ℝ} (hr : 0 < r) (rs : r ≤ 1)
    (hy : Integrable (fun q : Center => Y q.val) round) {w v : Point}
    (hw : ⟪p.val,w⟫ = 0) (hv : ⟪p.val,v⟫ = 0) :
    Rep Y (fun q => bump r (p.val-q.val)) 1 (smoothed Y r p.val) ∧
    Rep Y (first (bump r) p.val v) 0 (fderiv ℝ (smoothed Y r) p.val v) ∧
    Rep Y (second (bump r) p.val w v) 0 (fderiv ℝ (fderiv ℝ (smoothed Y r)) p.val w v) := by
  have two := rs.trans (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨u,v'⟩ := continuous_tests r p.val w v
  obtain ⟨s,t⟩ := bump_zero_mass hr two p.property hv hw
  obtain ⟨a,b⟩ := derivatives hy (bump_compact hr) (bump_smooth r) p.property hv hw
  refine ⟨⟨(bump_smooth r).continuous.comp (continuous_const.sub continuous_subtype_val),
    bump_mass hr two p,?_⟩,⟨u,s,a.symm⟩,⟨v',t,b.symm⟩⟩
  rw [smoothed,Function.comp_apply,normalizeRay_self p.property]
  rfl

end Thomson.DyadicGeo.ShellMix

