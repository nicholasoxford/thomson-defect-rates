module

public import FineStar

@[expose] public section

/-!
# An actual tangent frame from the azimuth Gram matrix

Use the first normalized ray and the orthogonal part of the second.
Pairwise cosines then prescribe both components of every ray. The
original enumeration of the six sites is retained.
-/
noncomputable section
namespace Thomson
open Real
open LocalGap (proj proj_lower)

private theorem tangent_frame (p : Point) (v : Fin 6 → Point) (θ : Fin 6 → ℝ)
    (perp : ∀ j, inner ℝ p (v j) = 0)
    (dot : ∀ i j, inner ℝ (v i) (v j) = cos (θ i - θ j))
    (base : θ 0 = 0) (ind : sin (θ 1) ≠ 0) :
    ∃ u w : Point, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ u w = 0 ∧
      inner ℝ p u = 0 ∧ inner ℝ p w = 0 ∧
      ∀ j, v j = cos (θ j) • u + sin (θ j) • w := by
  let u := v 0
  let w := (sin (θ 1))⁻¹ • (v 1 - cos (θ 1) • u)
  have uu (j : Fin 6) : inner ℝ (v j) (v j) = 1 := by rw [dot, sub_self, cos_zero]
  have cv (j : Fin 6) : inner ℝ u (v j) = cos (θ j) := by
    rw [show u = v 0 by rfl, dot, base, zero_sub, cos_neg]
  have sv (j : Fin 6) : inner ℝ w (v j) = sin (θ j) := by
    unfold w
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, cv, dot, cos_sub]
    rw [show cos (θ 1) * cos (θ j) + sin (θ 1) * sin (θ j) -
      cos (θ 1) * cos (θ j) = sin (θ 1) * sin (θ j) by ring]
    exact inv_mul_cancel_left₀ ind _
  have wu : inner ℝ w u = 0 := by
    change inner ℝ w (v 0) = 0
    rw [sv, base, sin_zero]
  have uw := (real_inner_comm w u).trans wu
  have ww : inner ℝ w w = 1 := by
    change inner ℝ w ((sin (θ 1))⁻¹ • (v 1 - cos (θ 1) • u)) = 1
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, wu, sv,
      mul_zero, sub_zero, inv_mul_cancel₀ ind]
  have hu : ‖u‖ = 1 := by
    have h : inner ℝ u u = 1 := uu 0
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h, norm_nonneg u]
  have hw : ‖w‖ = 1 := by
    have h := ww
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h, norm_nonneg w]
  have pw : inner ℝ p w = 0 := by
    simp only [w, u, real_inner_smul_right, inner_sub_right, perp, mul_zero, sub_zero]
  refine ⟨u,w,hu,hw,uw,perp 0,pw,?_⟩
  intro j
  apply eq_of_sub_eq_zero
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have vu := (real_inner_comm u (v j)).trans (cv j)
  have vw := (real_inner_comm w (v j)).trans (sv j)
  have self : inner ℝ u u = 1 := uu 0
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, cv, sv, vu, vw, uu, self, uw, wu, ww]
  linarith only [cos_sq_add_sin_sq (θ j)]

theorem cycle_cyclic {n : ℕ} {x : Config n} {i : Fin n} {y : Fin 6 → Fin n}
    {η : ℝ} {φ : Fin 6 → ℝ} (cycle : FineStar.Cycle x η i y φ)
    (unit : ∀ j, ‖x j‖ = 1) (tol : η ≤ 1/1000) (small : spacing n ≤ 1/10) :
    Cyclic (x i) (x ∘ y) := by
  let r (j : Fin 6) := ‖proj (x i) (x (y j))‖
  let v (j : Fin 6) := (r j)⁻¹ • proj (x i) (x (y j))
  let θ (j : Fin 6) := φ j - φ 0
  have sp := Marking.positive_spacing i
  have rp (j : Fin 6) : 0 < r j := by
    obtain ⟨lo,hi⟩ := abs_le.mp ((cycle.star.radii j).trans
      (mul_le_mul_of_nonneg_right tol sp.le))
    have near : dist (x i) (x (y j)) ≤ 11/100 := by linarith only [hi, small]
    exact lt_of_lt_of_le (by linarith only [lo, sp]) (proj_lower (unit i) (unit _) near)
  have perp (j : Fin 6) : inner ℝ (x i) (v j) = 0 := by
    simp [v, proj, inner_sub_right, real_inner_smul_right, unit i]
  have dot (a b : Fin 6) : inner ℝ (v a) (v b) = cos (θ a - θ b) := by
    unfold v
    rw [real_inner_smul_left, real_inner_smul_right, cycle.angles,
      show θ a - θ b = φ a - φ b by unfold θ; ring]
    change (r a)⁻¹ * ((r b)⁻¹ * (r a * r b * cos (φ a - φ b))) = cos (φ a - φ b)
    have pa := rp a
    have pb := rp b
    field_simp
  have ind : 0 < sin (θ 1) := by
    apply sin_pos_of_pos_of_lt_pi (sub_pos.mpr (cycle.order (by decide : (0:Fin 6) < 1)))
    have bound := (cycle.turns 0).2
    rw [FineStar.turn, ite_eq_right (by decide : (0:Fin 6) ≠ 5), zero_add, add_zero] at bound
    linarith only [bound, tol, pow_le_pow_left₀ sp.le small 2, two_le_pi]
  obtain ⟨u,w,hu,hw,uw,pu,pw,repr⟩ :=
    tangent_frame (x i) v θ perp dot (sub_self _) ind.ne'
  refine ⟨u,w,θ,r,fun j => inner ℝ (x i) (x (y j)),hu,hw,uw,pu,pw,?_,?_,?_⟩
  · intro a b lt
    unfold θ; linarith only [cycle.order lt]
  · unfold θ
    linarith only [cycle.singleTurn]
  intro j
  refine ⟨rp j,?_⟩
  rw [← repr j]
  unfold v
  rw [smul_inv_smul₀ (rp j).ne', proj, add_sub_cancel, Function.comp_apply]

end Thomson
