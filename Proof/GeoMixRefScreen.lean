module

public import GeoMixRef
public import GeoGreenSky

@[expose] public section

/-! # Uniform estimates on the projected gnomonic reference map -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open StrainProduct SourceKernel
open scoped RealInnerProductSpace

theorem screen_metric_error :
    ∃ A : ℝ, 0 < A ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
    ∀ {j : ℕ}, radius z j ≤ 1 → ∀ {p : Center} {m : Bool} {i : ℕ},
    Active m z j (d p.val) i → ∀ (F : Gnomonic p) (u v w : Point),
    ⟪p.val,u⟫ = 0 → ⟪p.val,v⟫ = 0 → ⟪p.val,w⟫ = 0 →
    ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    |coeff (mix d z j F.screen) p.val u v - ⟪u,v⟫| +
      testWidth z i * |change (mix d z j F.screen) p.val u v w| ≤ A * (testWidth z i)^2 := by
  obtain ⟨A,ha,err⟩ := mix_reference_error
  refine ⟨A,ha,?_⟩
  intro d hd z hz j ht p m i hi F u v w hu hv hw nu nv nw
  exact err hd hz ht hi F.screen_zero u v w hu hv hw nu nv nw (fun _ _ hx => F.screen_dot hx)

theorem screen_hessian :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
    ∀ {j : ℕ}, radius z j ≤ 1 → ∀ {p : Center} {m : Bool} {i : ℕ},
    Active m z j (d p.val) i → ∀ (F : Gnomonic p) (w v : Point),
    ⟪p.val,w⟫ = 0 → ⟪p.val,v⟫ = 0 → ‖w‖ ≤ 1 → ‖v‖ ≤ 1 →
    ‖fderiv ℝ (fderiv ℝ (mix d z j F.screen)) p.val w v‖ ≤ C * testWidth z i := by
  obtain ⟨C,c,b⟩ := slope_bound
  refine ⟨2*C,by positivity,?_⟩
  intro d hd z hz j ht p m i hi F w v hw hv nw nv
  have small (x : Point) (hx : ⟪p.val,x⟫ = 0) (nx : ‖x‖ ≤ 1) : ‖F.screen x‖ ≤ 1 := by
    have dot := F.screen_dot (v := x) hx
    rw [real_inner_self_eq_norm_sq] at dot
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re (F.screen x))]
    simp only [DiskMoment.dot,vec] at dot
    linarith only [dot,pow_le_pow_left₀ (norm_nonneg _) nx 2]
  rw [(mix_reference_jet hd hz ht F.screen_zero hw hv).2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have a := (mul_le_of_le_one_right (abs_nonneg _) (small v hv nv)).trans (b hd hz ht hi w hw nw)
  have b' := (mul_le_of_le_one_right (abs_nonneg _) (small w hw nw)).trans (b hd hz ht hi v hv nv)
  exact (add_le_add a b').trans_eq (by ring)

end Thomson.DyadicGeo.ShellMix
