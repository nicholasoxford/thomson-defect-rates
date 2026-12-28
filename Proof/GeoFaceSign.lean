module

public import GeoVolumeCalc
public import GeoCapMetric

@[expose] public section

/-!
# Oriented Jacobian on every active sector

The fan orientation used for the actual equilateral labels preserves the
differential orientation of the sphere. This is also true for arbitrary
transitions of the assembled chart.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Filter Topology Spherical FineStar FineStar.Cycle RadialStars
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def complexArea (u v : ℂ) := u.re*v.im - u.im*v.re

theorem complexArea_pair (u v : ℂ) (b c d k : ℝ) :
    complexArea (b • u + c • v) (d • u + k • v) = (b*k-c*d) * complexArea u v := by
  simp only [complexArea,Complex.real_smul,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem complexArea_rotate (ξ u v : ℂ) :
    complexArea (ξ*u) (ξ*v) = ‖ξ‖^2 * complexArea u v := by
  rw [sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re ξ)]
  simp only [complexArea,Complex.mul_re,Complex.mul_im]
  ring

theorem complexArea_turn (u ξ : ℂ) :
    complexArea u (u*ξ) = ‖u‖^2 * ξ.im := by
  rw [sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re u)]
  simp only [complexArea,Complex.mul_re,Complex.mul_im]
  ring

theorem SixthMotion.area (M : SixthMotion) {Y : Point → ℂ} {p : Point}
    (h : DifferentiableAt ℝ Y p) (v w : Point) :
    complexArea (fderiv ℝ (fun q => M.act (Y q)) p v) (fderiv ℝ (fun q => M.act (Y q)) p w) =
      complexArea (fderiv ℝ Y p v) (fderiv ℝ Y p w) := by
  have der : HasFDerivAt (fun q => M.act (Y q)) (M.rot • fderiv ℝ Y p) p :=
    (h.hasFDerivAt.const_smul M.rot).add_const M.offset
  rw [der.fderiv,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,complexArea_rotate,
    Complex.norm_eq_one_of_pow_eq_one M.sixth (by decide),one_pow,one_mul]

variable {n : ℕ} {x : Config n} {p : Point} {i j k : Fin n} {t : ℝ}
  {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

private theorem sign_transfer {a b c : ℝ} (left : 0 < a*b) (right : 0 < b*c) :
    0 < a*c := by
  rcases mul_pos_iff.mp left with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact mul_pos ha (pos_of_mul_pos_right right hb.le)
  · exact mul_pos_of_neg_of_neg ha (neg_of_mul_pos_right right hb.le)

theorem orientation_labels (c : Cycle x t i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : t ≤ 1/1000) (a : Fin 6) :
    0 < orientedVolume (x i) (x (y a)) (x (y (a+1))) *
      complexArea (label x i y (y a)) (label x i y (y (a+1))) := by
  rw [c.label_next,complexArea_turn,c.norm_label]
  have pos := pow_pos (Marking.positive_spacing i) 2
  have turn : 0 < sixthTurn.im := by
    change 0 < Real.sqrt 3 / 2
    positivity
  have sign := c.forward_iff unit tol a
  unfold starRoot
  split
  · rename_i h
    exact mul_pos (sign.mp h) (mul_pos pos turn)
  · rename_i h
    have neg := (not_lt.mp (mt sign.mpr h)).lt_of_ne (volume_nonzero (c.triple_independent unit tol a))
    rw [Complex.sub_im,Complex.one_im,zero_sub]
    exact mul_pos_of_neg_of_neg neg (mul_neg_of_pos_of_neg pos (neg_neg_of_pos turn))

theorem RayBary.lift_edges (r : RayBary x p i j k) :
    r.scale • p = x i + r.b • (x j-x i) + r.c • (x k-x i) := by
  have start : r.a • x i + r.b • x i + r.c • x i = x i := by
    rw [← add_smul,← add_smul,r.total,one_smul]
  rw [r.ray,smul_sub,smul_sub]
  conv_rhs => lhs; lhs; rw [← start]
  abel

theorem sector_positive (c : Cycle x t i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : t ≤ 1/1000) {a : Fin 6} (r : RayBary x p i (y a) (y (a+1)))
    (M : SixthMotion) {v w : Point} (orient : 0 < orientedVolume p v w) :
    let F := sectorMap c unit tol a
    0 < complexArea (fderiv ℝ (fun q => M.act (F q)) p v)
      (fderiv ℝ (fun q => M.act (F q)) p w) := by
  dsimp only
  have smooth := (sector_at_ray c unit tol r).2 1
  rw [M.area (smooth.differentiableAt (by norm_num))]
  obtain ⟨good,scale,_,_⟩ := rayCoords_weights (c.triple_independent unit tol a) r
  have vel := face_velocity (rayCoords_repr (c.triple_independent unit tol a)) good
    (label x i y (y a)) (label x i y (y (a+1)))
  obtain ⟨ef,hf⟩ := vel v
  obtain ⟨eg,hg⟩ := vel w
  rw [scale] at hf hg
  unfold sectorMap
  rw [ef,eg,complexArea_pair]
  refine sign_transfer ?_ (orientation_labels c unit tol a)
  rw [volume_transport r.lift_edges hf hg]
  exact mul_pos (pow_pos r.scale_pos 3) orient

variable {g : Ground n} {o : Center} {R : ℝ} {Y : chordCap o.val R → ℂ}
    {u : Unmarked g.val t → Fin 6 → Fin n} {ψ : Unmarked g.val t → Fin 6 → ℝ}
    {T : Unmarked g.val t → Unmarked g.val t → SixthMotion}

theorem Aligned.positive_ae
    (h : Aligned g.val Subtype.val u T (chordCap o.val R) Y)
    (cycles : ∀ l, Cycle g.val t l.val (u l) (ψ l))
    (cover : ∀ q ∈ chordCap o.val R, ∃ l : Unmarked g.val t, q ∈ starBall g.val l.val)
    (top : t < 1/100000) (small : spacing n ≤ 1/100) :
    ∀ᵐ z : Center ∂RoundCenter.round, z.val ∈ chordCap o.val R →
      ∀ v w : Point, 0 < orientedVolume z.val v w →
        0 < complexArea (fderiv ℝ (capExtension Y) z.val v)
          (fderiv ℝ (capExtension Y) z.val w) := by
  have unit := g.property.1.2
  have tol : t ≤ 1/1000 := by linarith
  have off : ∀ᵐ z : Center ∂RoundCenter.round, ∀ l a k,
      rayCoords ((cycles l).triple_independent unit tol a) k z.val ≠ 0 :=
    ae_all_iff.mpr fun i => sector_walls_null (cycles i) unit tol
  filter_upwards [off,height_ae_ne o (1-R^2/2)] with z walls boundary
  intro mem
  have inside : dist o.val z.val < R := by
    apply mem.2.lt_of_ne
    intro e
    apply boundary
    have f := CapLip.dist_sq o z
    rw [e] at f
    unfold height
    linarith only [f]
  obtain ⟨l,near⟩ := cover z.val mem
  obtain ⟨M,map⟩ := h.local_extension inside (i := l) near
  obtain ⟨a,r,hr⟩ := (cycles l).ball_cover unit top.le small z.property near.2.le
  have sec := sector_neighborhood (cycles l) unit tol z.property r hr (walls l a)
  let F := sectorMap (cycles l) unit tol a
  have eq : capExtension Y =ᶠ[𝓝 z.val] (fun q => M.act (F q)) := by
    filter_upwards [map,sec] with q hq he
    exact hq.trans (congrArg M.act he)
  intro v w hdir
  rw [eq.fderiv_eq]
  exact sector_positive (cycles l) unit tol r M hdir

end Thomson.DyadicGeo
