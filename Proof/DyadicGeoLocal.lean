module

public import DyadicGeo
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-!
# Localizing the errors of actual exposed triangles
Every unmarked cycle can be tested at the smaller local RMS field without
changing the six labels, their ordering or the planes of its six facets.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts FineStar
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} {x : Ground n} {r t : ℝ} {i : Fin n}
  {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

def tolerance (x : Ground n) (t : ℝ) (z : Center) :=
  √(localSq x t (h n) z)

theorem tol_le (x : Ground n) (ht : 0 ≤ t) (z : Center) :
    tolerance x t z ≤ t := Real.sqrt_le_iff.mpr ⟨ht, min_le_left _ _⟩

theorem tol_sq (x : Ground n) (t : ℝ) (z : Center) :
    tolerance x t z ^ 2 = localSq x t (h n) z :=
  Real.sq_sqrt (le_min (sq_nonneg _) (raw_nonneg _ _ _ _))

theorem covers (pass : Radial x.val t i) (ht : 0 ≤ t) (ht' : t < 1/100000)
    {z : Center} (near : dist (x.val i) z.val ≤ 8 * h n) :
    Radial x.val (tolerance x t z) i := by
  have hp := h_pos (show 0 < n from i.pos)
  have he : errors n x i ≤ t := Cumulative.error_le_of_radial ht pass
  have nn : 0 ≤ errors n x i := Cumulative.error_nonneg _ _
  have ub : (errors n x i)^2 ≤ raw x t (h n) z := by
    unfold raw
    rw [div_self hp.ne',one_pow,one_mul]
    have e : bead x t (h n) i z = (errors n x i)^2 := by
      rw [bead,indicator_of_mem ((disk_mem (site x i) z hp.le).mpr near),min_eq_left he]
    rw [← e]
    exact Finset.single_le_sum (f := fun j => bead x t (h n) j z)
      (fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) (Finset.mem_univ i)
  apply (Cumulative.error_iff (Real.sqrt_nonneg _) ((tol_le x ht z).trans_lt ht')).mp
  exact (Real.le_sqrt nn (le_min (sq_nonneg _) (raw_nonneg _ _ _ _))).mpr
    (le_min (pow_le_pow_left₀ nn he 2) ub)

theorem spacing_bound (n : ℕ) (ht' : t < 1/100000) :
    (1+t)*spacing n ≤ 4*h n := by
  have root : (17:ℝ)/10 ≤ √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have coeff : √(8*π/√3) ≤ 39/10 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [root,pi_lt_d2]
  unfold spacing
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold h; positivity)
  exact (mul_le_mul (by linarith : 1+t ≤ 1001/1000) coeff (by positivity)
    (by norm_num)).trans (by norm_num)

private theorem tighten_star (c : Cycle x.val t i y φ)
    (ht : 0 ≤ t) (ht' : t < 1/100000) (clear : i ∉ marked x.val t)
    {z : Center} (near : dist (x.val i) z.val ≤ 4*h n) :
    Star x.val (tolerance x t z) i y := by
  have hp := h_pos (show 0 < n from i.pos)
  have pos := Marking.positive_spacing i
  have unit := x.property.1.2
  have pass := covers (x := x) c.star.pass ht ht' (z := z) (by linarith)
  have ne (a : Fin 6) : Radial x.val (tolerance x t z) (y a) := by
    apply covers (x := x) (c.star.neighbors a) ht ht'
    have b := (c.star.ball unit (by linarith) clear (y a)).mpr ⟨a,rfl⟩
    exact (dist_triangle _ (x.val i) _).trans
      ((add_le_add ((dist_comm _ _).trans_le (b.2.trans (spacing_bound n ht'))) near).trans
        (by linarith))
  obtain ⟨v,inj,hv⟩ := pass.2
  have sub : Finset.univ.image v ⊆ Finset.univ.image y := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    have close := (hv a).2.trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (tol_le x ht z) 1) pos.le)
    obtain ⟨b,e⟩ := (c.star.ball unit (by linarith) clear _).mp ⟨(hv a).1,close⟩
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,e⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ c.star.inj])
  refine ⟨pass,c.star.inj,c.star.other,ne,?_,fun a b h => (ne a).1 (y b) (c.star.inj.ne h.symm)⟩
  intro a
  have m : y a ∈ Finset.univ.image v := by
    rw [eq]
    exact Finset.mem_image_of_mem y (Finset.mem_univ a)
  obtain ⟨b,_,e⟩ := Finset.mem_image.mp m
  have bd := (hv b).2
  rw [e] at bd
  rw [abs_le]
  constructor <;> linarith only [bd,pass.1 _ (c.star.other a)]

/-- The same cycle of sites, at the local tolerance. -/
theorem local_cycle (c : Cycle x.val t i y φ)
    (ht : 0 ≤ t) (ht' : t < 1/100000) (clear : i ∉ marked x.val t)
    (small : spacing n ≤ 1/100) {z : Center} (near : dist (x.val i) z.val ≤ 4*h n) :
    Cycle x.val (tolerance x t z) i y φ := by
  let b := tolerance x t z
  have bp : 0 ≤ b := Real.sqrt_nonneg _
  have upper : b ≤ 1/1000 := (tol_le x ht z).trans (by linarith)
  have star := tighten_star c ht ht' clear near
  have unit := x.property.1.2
  have pos := Marking.positive_spacing i
  have coarse (a : Fin 6) : 0 ≤ turn φ a ∧ turn φ a ≤ 3*π/8 := by
    have sq := pow_le_pow_left₀ pos.le small 2
    obtain ⟨lo,hi⟩ := c.turns a
    constructor <;> linarith only [ht',sq,lo,hi,pi_gt_d2]
  have chord (a : Fin 6) : dist (x.val (y a)) (x.val (y (a+1)))^2 ≤
      (2-2*cos (turn φ a)+10*b+2*spacing n^2)*spacing n^2 := by
    apply chord_upper (unit i) (unit _) (unit _) pos upper (star.radii a)
      (star.radii (a+1)) (coarse a).1 (coarse a).2
    rw [c.angles, ← cos_neg (φ a - _), neg_sub,turn]
    split
    · rw [cos_add_two_pi]
    · rw [add_zero]
  have apart (a : Fin 6) := star.apart a (a+1) (by revert a; decide)
  have lo (a : Fin 6) := opening_lower pos bp upper (coarse a).1 (apart a) (chord a)
  have hi (a : Fin 6) : turn φ a ≤ π/3+5*(24*b+4*spacing n^2) := by
    linarith only [turn_upper lo a]
  exact ⟨star,c.order,c.singleTurn,c.angles,fun a => ⟨lo a,hi a⟩,
    fun a => rim_bound pos bp (lo a) (hi a) (apart a) (chord a),c.caps⟩


/-- Every ray through the flat triangle remains within chord distance
4h of the selecting site after radial projection. -/
theorem projected_near (c : Cycle x.val t i y φ)
    (ht' : t < 1/100000) (small : h n ≤ 1/8) (a : Fin 6) (z : Center)
    {l : ℝ} (lp : 0 < l)
    (inside : l • z.val ∈ convexHull ℝ
      ({x.val i,x.val (y a),x.val (y (a+1))} : Set Point)) :
    dist (x.val i) z.val ≤ 4*h n := by
  let vertices : Set Point := {x.val i,x.val (y a),x.val (y (a+1))}
  have hp := h_pos (show 0 < n from i.pos)
  have bd (b : Fin 6) : 1-8*(h n)^2 ≤ inner ℝ (x.val i) (x.val (y b)) := by
    have d : dist (x.val i) (x.val (y b)) ≤ 4*h n := by
      linarith only [(abs_le.mp (c.star.radii b)).2, spacing_bound n ht']
    have eq : dist (x.val i) (x.val (y b))^2 =
        2-2*inner ℝ (x.val i) (x.val (y b)) := CapLip.dist_sq (site x i) (site x (y b))
    linarith only [eq,pow_le_pow_left₀ dist_nonneg d 2]
  have unit := x.property.1.2
  have enclosed : convexHull ℝ vertices ⊆ Metric.closedBall (0:Point) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro p mem
    rw [Metric.mem_closedBall,dist_zero_right]
    simp only [vertices,mem_insert_iff,mem_singleton_iff] at mem
    rcases mem with rfl|rfl|rfl <;> exact (unit _).le
  have plane : convexHull ℝ vertices ⊆
      {p | 1-8*(h n)^2 ≤ inner ℝ (x.val i) p} := by
    have lin : IsLinearMap ℝ (fun p => inner ℝ (x.val i) p) :=
      ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩
    apply convexHull_min _ (convex_halfSpace_ge lin _)
    intro p mem
    simp only [vertices,mem_insert_iff,mem_singleton_iff] at mem
    rcases mem with rfl|rfl|rfl
    · change _ ≤ inner ℝ (x.val i) (x.val i)
      rw [real_inner_self_eq_norm_sq,unit i]
      linarith only [sq_nonneg (h n)]
    · exact bd a
    · exact bd (a+1)
  have ub := enclosed inside
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos lp,z.property,mul_one] at ub
  have b : 1-8*(h n)^2 ≤ inner ℝ (x.val i) (l • z.val) := plane inside
  rw [real_inner_smul_right] at b
  have lower : 0 ≤ 1-8*(h n)^2 := by nlinarith
  have pos := nonneg_of_mul_nonneg_right (lower.trans b) lp
  have eq : dist (x.val i) z.val ^ 2 = 2 - 2 * inner ℝ (x.val i) z.val :=
    CapLip.dist_sq (site x i) z
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [b,eq,mul_le_of_le_one_left pos ub]

/-- Pointwise domination of every selected triangle's three chord errors by
the explicitly integrable field. There is no choice of a preferred face at
a point lying on more than one of the projections. -/
theorem projected_edges (c : Cycle x.val t i y φ)
    (ht : 0 ≤ t) (ht' : t < 1/100000) (clear : i ∉ marked x.val t)
    (small : spacing n ≤ 1/100) (hs : h n ≤ 1/8) (a : Fin 6) (z : Center)
    {l : ℝ} (lp : 0 < l)
    (inside : l • z.val ∈ convexHull ℝ
      ({x.val i,x.val (y a),x.val (y (a+1))} : Set Point)) :
    let d := 420*(tolerance x t z + (h n)^2)*spacing n
    |dist (x.val i) (x.val (y a))-spacing n| ≤ d ∧
    |dist (x.val i) (x.val (y (a+1)))-spacing n| ≤ d ∧
    |dist (x.val (y a)) (x.val (y (a+1)))-spacing n| ≤ d := by
  have cyc := local_cycle c ht ht' clear small (projected_near c ht' hs a z lp inside)
  have rad (b : Fin 6) := cyc.star.radii b
  have nn : 0 ≤ tolerance x t z := Real.sqrt_nonneg _
  have ext : tolerance x t z * spacing n ≤ 420*(tolerance x t z + (h n)^2)*spacing n :=
    mul_le_mul_of_nonneg_right (by linarith only [nn,sq_nonneg (h n)]) (spacing_nonneg n)
  exact ⟨(rad a).trans ext,(rad (a+1)).trans ext,cyc.rim_h a⟩

end Thomson.DyadicGeo
