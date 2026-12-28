module

public import ProjectionBridge

@[expose] public section

/-!
# Compact planar input for the inverse projection

Hankel reflection gives continuity away from the pole. At zero the
cutoff vanishes on a neighborhood and the compact correction shifts the
finite part by exactly the fee.
-/
noncomputable section
namespace Thomson.Email
open Real Filter Topology Set

theorem Plane.cont {C : ℝ} (p : Plane C) : ContinuousOn p.Φ (Ioi 0) := by
  have pole : ContinuousOn (fun r : ℝ => 1/r) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hr => (mem_Ioi.mp hr).ne')
  have dual : Continuous (fun r => hankel p.Φ (r/2) / 2) :=
    (p.finite.hankel_cont.comp (continuous_id'.div_const 2)).div_const 2
  apply (pole.sub dual.continuousOn).congr
  intro r hr
  change p.Φ r = 1/r - hankel p.Φ (r/2)/2
  linarith only [p.reflect r hr]

theorem AtomicProfile.compact_cont (A : AtomicProfile) (n : ℕ) :
    ContinuousOn (compact A.deficiency n) (Ioi 0) := by
  have cp : ContinuousOn A.deficiency (Ioi 0) := A.plane.cont
  have ct : ContinuousOn (tail A.deficiency n) (Ioi 0) :=
    (ramp_cont.comp (continuous_id'.sub (continuous_const (y := √(n:ℝ))))).continuousOn.mul cp
  exact (cp.sub ct).sub (continuousOn_const.mul Qspace_cont.continuousOn)

theorem AtomicProfile.compact_limit (A : AtomicProfile) {n : ℕ} (large : 6.4 ≤ √(n:ℝ)) :
    Tendsto (fun y => 1/y - compact A.deficiency n y) (𝓝[>] 0)
      (𝓝 (Triangle.constant/2 + fee n)) := by
  have q : Tendsto Qspace (𝓝[>] 0) (𝓝 1) := by
    rw [← Qspace_zero]
    exact Qspace_cont.continuousAt.continuousWithinAt.tendsto
  have e : Tendsto (fun y => fee n * Qspace y) (𝓝[>] 0) (𝓝 (fee n)) := by
    simpa only [mul_one] using q.const_mul (fee n)
  apply (A.origin.add e).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
    (show 0 < √(n:ℝ) by linarith))] with y hy
  rw [compact,tail_off (show y ≤ √(n:ℝ) from hy)]
  ring

theorem AtomicProfile.compact_origin (A : AtomicProfile) {n : ℕ} (large : 6.4 ≤ √(n:ℝ)) :
    ∃ c : ℝ, Tendsto (fun y => 1/y - compact A.deficiency n y) (𝓝[>] 0) (𝓝 c) :=
  ⟨_, A.compact_limit large⟩

theorem compact_cut {Φ : ℝ → ℝ} {n : ℕ} (large : 6.4 ≤ √(n:ℝ)) (r : ℝ)
    (hr : 3/(2*h n) ≤ r) : compact Φ n r = 0 := by
  apply compact_off large
  have pos : 0 < √(n:ℝ) := by linarith
  have e : 3/(2*h n) = 3*√(n:ℝ)/2 := by
    unfold h
    field_simp
  linarith only [large,e,hr]

end Thomson.Email
