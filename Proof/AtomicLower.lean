module

public import AbelSolution

@[expose] public section

/-! # A lower estimate requiring only the explicit radial profile

This bound applies to every distinct configuration on the unit sphere.
The sign and linear size of the next correction require separate estimates.
-/
noncomputable section
namespace Thomson.Email
open Filter Topology Real AnalyticEnergy

theorem AtomicProfile.penalty (A : AtomicProfile) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ x, Trade.cost n x ≤
      D*(1+h n*Trade.remainder Triangle.constant n x) := by
  obtain ⟨P,_,ker⟩ := A.plane.spherical A.tail_decay (A.abelData A.inverse)
  exact lower_penalty P ker

theorem AtomicProfile.lower (A : AtomicProfile) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Config n, Feasible x →
      (n:ℝ)^2 - Triangle.constant * n * √(n:ℝ) - √(n:ℝ)/1000000 ≤ energy x := by
  obtain ⟨P,_,ker⟩ := A.plane.spherical A.tail_decay (A.abelData A.inverse)
  obtain ⟨c,hc,margin⟩ := uniform_slack P.pos spacing_floor P.pole P.quad
  filter_upwards [ker,eventually_gt_atTop 0,
    h_zero.eventually (ge_mem_nhds (show (0:ℝ) < 1/30 by norm_num))] with n data hn hs
  intro x hx
  obtain ⟨K⟩ := data
  obtain ⟨e,_⟩ := aligned_expansion sphericalModes hx hn hs K.cont K.chord K.nonneg
    K.identity K.transform P.nonneg hc margin K.low K.diagonal
  have b := e.A_lower hx hn
  unfold Kernel.A Kernel.remainder at b
  have p : 0 < √(n:ℝ) := by positivity
  have id : √(n:ℝ) * h n = 1 := mul_inv_cancel₀ p.ne'
  have t := mul_le_mul_of_nonneg_left b p.le
  rw [mul_add,←mul_assoc _ (h n),id] at t
  linarith only [t]

end Thomson.Email

