module

public import GeoReflection

@[expose] public section

/-! # Selecting positively oriented charts without assuming the sign of the Jacobian -/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology Real Spherical RoundCenter SourceKernel DiskMoment
open scoped RealInnerProductSpace
variable {Y Z : Development} {p : Center} {a x y : Point}

def signedJac (Y : Development) (a x y : Point) : ℝ :=
  (star (fderiv ℝ Y a x) * fderiv ℝ Y a y).im

theorem signedJac_det (Y : Development) (a x y : Point) : signedJac Y a x y =
    det (vec (fderiv ℝ Y a x)) (vec (fderiv ℝ Y a y)) := by
  simp only [signedJac,det,vec,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem MapGerm.jac_mirror (h : MapGerm Y a) (x y : Point) :
    signedJac (mirror Y) a x y = -signedJac Y a x y := by
  rw [signedJac_det,signedJac_det,mirror_first h.first.differentiableAt,
    mirror_first h.first.differentiableAt]
  simp only [det,vec,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem LocalMetric.jac_nonzero {r B : ℝ} (h : LocalMetric Y p r B)
    (hr : 0 ≤ r) (small : B ≤ 1/4) (basis : TangentBasis p x y) :
    signedJac Y p.val x y ≠ 0 := by
  have b := (h.gram hr small basis).1
  rw [signedJac_det]
  intro e
  rw [e] at b
  norm_num at b

theorem MapFamily.same_jac {G : MapFamily} (hy : Y ∈ G.maps p) (hz : Z ∈ G.maps p)
    (x y : Point) : signedJac Y p.val x y = signedJac Z p.val x y := by
  obtain ⟨ξ,b,u,v⟩ := G.compatible p Y Z hy hz
  have e := (G.regular p Y hy).rotate (G.regular p Z hz) v
  have unit : star ξ * ξ = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one u (by decide),one_pow,Complex.ofReal_one]
  rw [signedJac,signedJac,e,e,star_mul]
  congr 1
  linear_combination (star (fderiv ℝ Z p.val x) * fderiv ℝ Z p.val y) * unit

theorem orientation_near {X V : Center → Point} (h : MapGerm Y p.val)
    (cx : Continuous X) (cv : Continuous V) (pos : orientation Y p.val (X p) (V p)) :
    ∀ᶠ q in 𝓝 p, orientation Y q.val (X q) (V q) := by
  have d := (h.smooth.continuousAt_fderiv (by norm_num)).comp
    (continuous_subtype_val (p := fun x : Point => ‖x‖ = 1)).continuousAt
  have s := Complex.continuous_im.continuousAt.comp
    ((d.clm_apply cx.continuousAt).star.mul (d.clm_apply cv.continuousAt))
  exact s.eventually (lt_mem_nhds pos)


namespace MapFamily

variable (G : MapFamily) {X V : Center → Point} (cx : Continuous X) (cv : Continuous V)

/-- Only one of the two signs can occur at each point. -/
def positiveMaps (cx : Continuous X) (cv : Continuous V) : MapFamily where
  maps p := {Y | orientation Y p.val (X p) (V p) ∧
    (Y ∈ G.maps p ∨ ∃ U ∈ G.maps p, Y = mirror U)}
  regular := by
    rintro p Y ⟨_,h|⟨U,k,rfl⟩⟩
    · exact G.regular p _ h
    · exact (G.regular p _ k).mirror_map
  compatible := by
    rintro p Y Z ⟨a,h|⟨U,h,rfl⟩⟩ ⟨b,k|⟨T,k,rfl⟩⟩
    · exact G.compatible p _ _ h k
    · change 0 < signedJac Y p.val (X p) (V p) at a
      change 0 < signedJac (mirror T) p.val (X p) (V p) at b
      rw [(G.regular p T k).jac_mirror,← same_jac h k] at b
      linarith only [a,b]
    · change 0 < signedJac (mirror U) p.val (X p) (V p) at a
      change 0 < signedJac Z p.val (X p) (V p) at b
      rw [(G.regular p U h).jac_mirror,same_jac h k] at a
      linarith only [a,b]
    · obtain ⟨ξ,c,hξ,e⟩ := G.compatible p _ _ h k
      refine ⟨star ξ,star c,by rw [← star_pow,hξ,star_one],?_⟩
      filter_upwards [e] with q hq
      rw [mirror,hq,star_add,star_mul,mul_comm]
      rfl
  local_chart := by
    rintro p Y ⟨pos,h|⟨U,h,rfl⟩⟩
    · filter_upwards [G.local_chart p Y h,orientation_near (G.regular p Y h) cx cv pos]
        with q a b
      exact ⟨b,Or.inl a⟩
    · filter_upwards [G.local_chart p U h,orientation_near (G.regular p U h).mirror_map cx cv pos]
        with q a b
      exact ⟨b,Or.inr ⟨U,a,rfl⟩⟩


theorem positive_cover {r B : ℝ} (hy : Y ∈ G.maps p) (m : LocalMetric Y p r B)
    (hr : 0 ≤ r) (small : B ≤ 1/4) (basis : TangentBasis p (X p) (V p)) :
    ((G.positiveMaps cx cv).maps p).Nonempty := by
  rcases lt_or_gt_of_ne (m.jac_nonzero hr small basis) with neg|pos
  · refine ⟨mirror Y,?_,Or.inr ⟨Y,hy,rfl⟩⟩
    change 0 < signedJac (mirror Y) p.val (X p) (V p)
    rw [m.1.jac_mirror]
    exact neg_pos.mpr neg
  · exact ⟨Y,pos,Or.inl hy⟩

theorem mem_positive : Y ∈ (G.positiveMaps cx cv).maps p ↔
    orientation Y p.val (X p) (V p) ∧ (Y ∈ G.maps p ∨ ∃ U ∈ G.maps p, Y = mirror U) :=
  Iff.rfl

theorem coeff_positive {cx : Continuous X} {cv : Continuous V}
    (h : Y ∈ (G.positiveMaps cx cv).maps p) :
    ∃ U ∈ G.maps p, ∀ᶠ q in 𝓝 p.val, ∀ u v : Point, coeff Y q u v = coeff U q u v := by
  rcases ((G.mem_positive cx cv).mp h).2 with h|⟨U,hu,rfl⟩
  · exact ⟨Y,h,Eventually.of_forall (fun _ _ _ => rfl)⟩
  refine ⟨U,hu,?_⟩
  filter_upwards [(G.regular _ _ hu).smooth.eventually (by norm_num)] with q hq
  exact mirror_coeff (hq.differentiableAt (by norm_num))

end MapFamily
end Thomson.DyadicGeo

