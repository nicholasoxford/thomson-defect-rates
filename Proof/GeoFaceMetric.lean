module

public import GeoDistortion
public import GeoFaceJet
public import DyadicGeoAverage

@[expose] public section

/-!
# Local metric bounds for projected sectors of the actual star charts

At any active face, including its boundary, use the smooth extension of
that individual sector. It has the correct value there. Its tangent metric
is controlled by the same strain field for *every* possible choice of
active face. No differentiability of the assembled chart across a seam
is asserted.
-/
noncomputable section
namespace Thomson.DyadicGeo
open FineStar FineStar.Cycle RadialStars

variable {n : ℕ} {x : Config n} {p : Point} {i j k : Fin n} {t σ : ℝ}

private theorem chord_dot {v : Point} (hu : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (d : dist p v ≤ 2*σ) : 1-2*σ^2 ≤ inner ℝ p v ∧ inner ℝ p v ≤ 1 := by
  have h := pow_le_pow_left₀ dist_nonneg d 2
  rw [dist_eq_norm,norm_sub_sq_real,hu,hv] at h
  exact ⟨by linarith only [h], by simpa only [hu,hv,mul_one] using real_inner_le_norm p v⟩

/-- The three support vectors lie within distance 2σ of p. Their scalar
products with p bound the scale and both edge components at once. -/
private theorem ray_estimates (r : RayBary x p i j k) (unit : ∀ l, ‖x l‖ = 1)
    (hp : ‖p‖ = 1) (di : dist p (x i) ≤ 2*σ)
    (dj : dist p (x j) ≤ 2*σ) (dk : dist p (x k) ≤ 2*σ) :
    1-2*σ^2 ≤ r.scale ∧ r.scale ≤ 1 ∧
      |inner ℝ p (x j - x i)| ≤ 2*σ^2 ∧ |inner ℝ p (x k - x i)| ≤ 2*σ^2 := by
  have a := chord_dot hp (unit i) di
  have b := chord_dot hp (unit j) dj
  have c := chord_dot hp (unit k) dk
  have eq := congrArg (fun q => inner ℝ p q) r.ray
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp,
    one_pow,mul_one] at eq
  refine ⟨?_,?_,?_,?_⟩
  · have e : (r.a+r.b+r.c)*(1-2*σ^2) = 1-2*σ^2 := by rw [r.total,one_mul]
    linarith only [e,eq,mul_le_mul_of_nonneg_left a.1 r.a_nonneg,
      mul_le_mul_of_nonneg_left b.1 r.b_nonneg,mul_le_mul_of_nonneg_left c.1 r.c_nonneg]
  · linarith only [eq,r.total,mul_le_mul_of_nonneg_left a.2 r.a_nonneg,
      mul_le_mul_of_nonneg_left b.2 r.b_nonneg,mul_le_mul_of_nonneg_left c.2 r.c_nonneg]
  · rw [inner_sub_right,abs_le]
    constructor <;> linarith only [a,b]
  · rw [inner_sub_right,abs_le]
    constructor <;> linarith only [a,c]

/-- Constant translations have zero derivative and all sixth-root
rotations preserve each directional length. -/
theorem SixthMotion.metric (M : SixthMotion) {Y : Point → ℂ} {p : Point}
    (h : DifferentiableAt ℝ Y p) (v : Point) :
    ‖fderiv ℝ (fun q => M.act (Y q)) p v‖ = ‖fderiv ℝ Y p v‖ := by
  have der : HasFDerivAt (fun q => M.act (Y q)) (M.rot • fderiv ℝ Y p) p :=
    (h.hasFDerivAt.const_smul M.rot).add_const M.offset
  rw [der.fderiv,smul_apply,norm_smul,
    Complex.norm_eq_one_of_pow_eq_one M.sixth (by decide),one_mul]

variable {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

def sectorMap (c : Cycle x t i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : t ≤ 1/1000) (a : Fin 6) : Point → ℂ :=
  faceMap (rayCoords (c.triple_independent unit tol a))
    (label x i y (y a)) (label x i y (y (a+1)))

theorem sector_at_ray (c : Cycle x t i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : t ≤ 1/1000) {a : Fin 6} (r : RayBary x p i (y a) (y (a+1))) :
    sectorMap c unit tol a p = chart x i y p ∧
      ∀ m : ℕ, ContDiffAt ℝ m (sectorMap c unit tol a) p := by
  obtain ⟨good,_,b,d⟩ := rayCoords_weights (c.triple_independent unit tol a) r
  refine ⟨?_,fun m => faceMap_regular good _ _ m⟩
  rw [sectorMap,faceMap,b,d,c.chart_eval unit tol r,RayBary.eval,c.label_center,smul_zero,zero_add]

/-- This is the integrable majorant of the relative squared-length error. -/
def metricError (g : Ground n) (t : ℝ) (z : Center) := 15000 * strain g t z

theorem sector_metric {g : Ground n} (c : Cycle g.val t i y φ) (ht : 0 ≤ t)
    (top : t < 1/100000) (clear : i ∉ marked g.val t)
    (small : spacing n ≤ 1/100) (hs : h n ≤ 1/1000)
    {z : Center} (near : z.val ∈ starBall g.val i)
    {a : Fin 6} (r : RayBary g.val z.val i (y a) (y (a+1)))
    (M : SixthMotion) (v : Point) (tangent : inner ℝ z.val v = 0) :
    let F := sectorMap c g.property.1.2 (by linarith) a
    |‖fderiv ℝ (fun q => M.act (F q)) z.val v‖^2 - ‖v‖^2| ≤ metricError g t z * ‖v‖^2 := by
  have tol : t ≤ 1/1000 := by linarith
  have unit := g.property.1.2
  let F := sectorMap c unit tol a
  have smooth := (sector_at_ray c unit tol r).2 1
  change |‖fderiv ℝ (fun q => M.act (F q)) z.val v‖^2 - ‖v‖^2| ≤ _
  rw [M.metric (smooth.differentiableAt (by norm_num))]
  obtain ⟨good,scale,_,_⟩ := rayCoords_weights (c.triple_independent unit tol a) r
  obtain ⟨eff,vel⟩ := face_velocity (rayCoords_repr (c.triple_independent unit tol a))
    good (label g.val i y (y a)) (label g.val i y (y (a+1))) v
  rw [scale] at vel
  unfold sectorMap
  rw [eff]
  have pos := Marking.positive_spacing i
  have rad (b : Fin 6) : dist z.val (g.val (y b)) ≤ 2*spacing n := by
    have close := near.2
    have spoke := (abs_le.mp (c.star.radii b)).2
    refine (dist_triangle _ (g.val i) _).trans ?_
    rw [dist_comm z.val (g.val i)]
    linarith only [close,spoke,pos,mul_le_mul_of_nonneg_right tol pos.le]
  have di : dist z.val (g.val i) ≤ 2*spacing n := by
    rw [dist_comm]
    linarith only [near.2,pos]
  obtain ⟨lo,hi,pu,pw⟩ := ray_estimates r unit z.property di (rad a) (rad (a+1))
  obtain ⟨eu,ew,ed⟩ := projected_edges c ht top clear small (by linarith) a z
    r.scale_pos r.in_hull
  have hp := h_pos i.pos
  have size : spacing n ^ 2 ≤ 16*strain g t z := by
    have sp : spacing n ≤ 4*h n := by
      linarith only [spacing_bound n top,mul_nonneg ht pos.le]
    unfold strain
    linarith only [pow_le_pow_left₀ pos.le sp 2,show 0 ≤ tolerance g t z from Real.sqrt_nonneg _]
  have tiny : strain g t z ≤ 1/50000 := by
    linarith only [strain_sup g ht z,top,pow_le_pow_left₀ hp.le hs 2]
  refine chord_differential _ _ pos.le (strain_nonneg g t z) tiny size ?_ ?_ ?_
    (c.norm_label a) (c.norm_label (a+1)) (c.norm_rim a) pu pw z.property tangent
    lo hi r.scale_pos vel
  · rw [← dist_eq_norm,dist_comm]
    exact eu
  · rw [← dist_eq_norm,dist_comm]
    exact ew
  · rw [sub_sub_sub_cancel_right,← dist_eq_norm]
    exact ed

end Thomson.DyadicGeo
