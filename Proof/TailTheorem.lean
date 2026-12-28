module

public import TailIntegral
public import JetCauchy

@[expose] public section

/-! # Fourier decay of the discarded tail from a spatial Gaussian bound -/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory Filter Topology

theorem GaussianExtension.tail_decay {Φ : ℝ → ℝ} (ext : GaussianExtension Φ)
    (fin : massFinite Φ) : TailDecay Φ := by
  obtain ⟨f,K,hk,prop⟩ := ext.jet
  obtain ⟨R,hR⟩ := eventually_atTop.1 prop
  have lim : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨100000010*K,by positivity,?_⟩
  filter_upwards [lim.eventually (eventually_ge_atTop (max R 1))] with n hn
  intro s hs
  exact tail_limit fin hk hs ((le_max_right _ _).trans hn)
    (fun r hr => hR r (((le_max_left _ _).trans hn).trans hr))

theorem GaussianExtension.add {Φ Ψ : ℝ → ℝ} (hx : GaussianExtension Φ) (hy : GaussianExtension Ψ) :
    GaussianExtension (fun r => Φ r + Ψ r) := by
  obtain ⟨F,A,a,hA,ha,bf⟩ := hx
  obtain ⟨G,B,b,hB,hb,bg⟩ := hy
  refine ⟨F+G,A+B,min a b,by positivity,lt_min ha hb,?_⟩
  filter_upwards [bf,bg] with r f g
  refine ⟨by simp [f.1,g.1],f.2.1.add g.2.1,?_⟩
  intro z hz
  rw [Pi.add_apply,add_mul]
  apply (norm_add_le _ _).trans
  have m {c : ℝ} (hc : min a b ≤ c) : exp (-c*r^2) ≤ exp (-min a b*r^2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg _))
  exact add_le_add ((f.2.2 z hz).trans (mul_le_mul_of_nonneg_left (m (min_le_left _ _)) hA.le))
    ((g.2.2 z hz).trans (mul_le_mul_of_nonneg_left (m (min_le_right _ _)) hB.le))

end Thomson.Email
