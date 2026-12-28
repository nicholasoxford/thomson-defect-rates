module

public import RadialStars

@[expose] public section

/-!
# Strictly empty circumcaps for radial stars

The support calculation uses homogeneous barycentric weights. It suffices
that the three squared edge lengths are at most U, all distances squared
from these vertices to other sites are at least L, and 2U < 3L with U < 3.
The conclusion is a strict supporting plane with positive support value.
-/

noncomputable section
namespace Thomson.EmptyCap
open Real LocalGap RadialStars

variable {n : ℕ} {x : Config n} {i j k : Fin n} {η L U : ℝ}

/-- The plane with normal u and positive height t supports the sites.
The only sites on it are the three distinct named vertices. -/
def StrictSupport (x : Config n) (i j k : Fin n) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ (u : Point) (t : ℝ), u ≠ 0 ∧ 0 < t ∧
    inner ℝ u (x i) = t ∧ inner ℝ u (x j) = t ∧ inner ℝ u (x k) = t ∧
    ∀ l, l ≠ i → l ≠ j → l ≠ k → inner ℝ u (x l) < t

private def weight (a b c : ℝ) := a * (b+c-a)

private theorem weight_pos {a b c : ℝ} (pos : 0 < L) (ratio : 2*U < 3*L)
    (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c) (top : a ≤ U) :
    0 < weight a b c := by
  unfold weight
  exact mul_pos (pos.trans_le ha) (by linarith)

/-- Bound the squared circumradius without computing any divisions.
Here a,b,c are the squared opposite sides and A,B,C are the weights. -/
private theorem radius_bound {a b c A B C : ℝ}
    (up : 0 ≤ U) (ap : 0 < A) (bp : 0 < B) (cp : 0 < C)
    (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U)
    (aw : A = weight a b c) (bw : B = weight b c a) (cw : C = weight c a b) :
    3 * (a*b*c) ≤ U * (A+B+C) := by
  have id : (a*b*c)*(A+B+C) = a*(B*C) + b*(C*A) + c*(A*B) := by
    rw [aw, bw, cw, weight, weight, weight]
    ring
  have spread : 3 * (B*C + C*A + A*B) ≤ (A+B+C)^2 := by
    linarith only [sq_nonneg (A-B), sq_nonneg (B-C), sq_nonneg (C-A)]
  have le : (a*b*c)*(A+B+C) ≤ U*(B*C + C*A + A*B) := by
    rw [id, mul_add, mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (mul_pos bp cp).le)
      (mul_le_mul_of_nonneg_right hb (mul_pos cp ap).le))
      (mul_le_mul_of_nonneg_right hc (mul_pos ap bp).le)
  apply le_of_mul_le_mul_right _ (show 0 < A+B+C by positivity)
  linarith only [le, mul_le_mul_of_nonneg_left spread up]

private theorem dot_formula {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    inner ℝ p q = 1 - dist p q ^ 2 / 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, hp, hq]
  ring

/-- A generic strict support criterion on the unit sphere. There is no
energy, triangulation, global spacing, or cap regularity hypothesis. -/
theorem support_of_bounds (unit : ∀ l, ‖x l‖ = 1)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (pos : 0 < L) (ratio : 2*U < 3*L) (small : U < 3)
    (sepI : ∀ l, l ≠ i → L ≤ dist (x i) (x l) ^ 2)
    (sepJ : ∀ l, l ≠ j → L ≤ dist (x j) (x l) ^ 2)
    (sepK : ∀ l, l ≠ k → L ≤ dist (x k) (x l) ^ 2)
    (dij : dist (x i) (x j) ^ 2 ≤ U)
    (dik : dist (x i) (x k) ^ 2 ≤ U)
    (djk : dist (x j) (x k) ^ 2 ≤ U) : StrictSupport x i j k := by
  let a := dist (x j) (x k)^2
  let b := dist (x i) (x k)^2
  let c := dist (x i) (x j)^2
  let A := weight a b c
  let B := weight b c a
  let C := weight c a b
  have al : L ≤ a := sepJ k jk.symm
  have bl : L ≤ b := sepI k ik.symm
  have cl : L ≤ c := sepI j ij.symm
  have ap : 0 < A := weight_pos pos ratio al bl cl djk
  have bp : 0 < B := weight_pos pos ratio bl cl al dik
  have cp : 0 < C := weight_pos pos ratio cl al bl dij
  have sp : 0 < A+B+C := by positivity
  have bound : 3*(a*b*c) ≤ U*(A+B+C) :=
    radius_bound (pos.le.trans (al.trans djk)) ap bp cp djk dik dij rfl rfl rfl
  let u := A • x i + B • x j + C • x k
  let t := A+B+C - a*b*c
  have height : 0 < t := by
    unfold t
    linarith only [bound, mul_lt_mul_of_pos_right small sp]
  have dot (l : Fin n) : inner ℝ u (x l) =
      A+B+C - (A * dist (x i) (x l)^2 + B * dist (x j) (x l)^2 +
        C * dist (x k) (x l)^2) / 2 := by
    unfold u
    simp only [inner_add_left, real_inner_smul_left, dot_formula (unit _) (unit _)]
    ring
  have atI : inner ℝ u (x i) = t := by
    rw [dot, dist_self, dist_comm (x j) (x i), dist_comm (x k) (x i)]
    unfold t A B C a b c weight
    ring
  have atJ : inner ℝ u (x j) = t := by
    rw [dot, dist_self, dist_comm (x k) (x j)]
    unfold t A B C a b c weight
    ring
  have atK : inner ℝ u (x k) = t := by
    rw [dot, dist_self]
    unfold t A B C a b c weight
    ring
  have ne : u ≠ 0 := by
    intro zero
    rw [zero, inner_zero_left] at atI
    exact height.ne atI
  refine ⟨ij, ik, jk, u, t, ne, height, atI, atJ, atK, ?_⟩
  intro l li lj lk
  have sa := mul_le_mul_of_nonneg_left (sepI l li) ap.le
  have sb := mul_le_mul_of_nonneg_left (sepJ l lj) bp.le
  have sc := mul_le_mul_of_nonneg_left (sepK l lk) cp.le
  rw [dot]
  unfold t
  linarith only [bound, mul_lt_mul_of_pos_right ratio sp, sa, sb, sc]

/-- Three radially passing sites with all three chords at most 1.2 σ
have a strictly empty closed circumcap, apart from their own vertices. -/
theorem radial_triangle (unit : ∀ l, ‖x l‖ = 1)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (tol : η ≤ 1/100) (small : spacing n ≤ 1)
    (pi : Radial x η i) (pj : Radial x η j) (pk : Radial x η k)
    (dij : dist (x i) (x j) ≤ 6/5 * spacing n)
    (dik : dist (x i) (x k) ≤ 6/5 * spacing n)
    (djk : dist (x j) (x k) ≤ 6/5 * spacing n) :
    StrictSupport x i j k := by
  have pos := Marking.positive_spacing i
  have lower (m : Fin n) (pass : Radial x η m) (l : Fin n) (ne : l ≠ m) :
      (99/100 * spacing n)^2 ≤ dist (x m) (x l)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul_of_nonneg_right (by linarith : 99/100 ≤ 1-η) pos.le).trans
      (pass.1 l ne)
  apply support_of_bounds unit ij ik jk (by positivity) _ _
    (lower i pi) (lower j pj) (lower k pk)
    (pow_le_pow_left₀ dist_nonneg dij 2) (pow_le_pow_left₀ dist_nonneg dik 2)
    (pow_le_pow_left₀ dist_nonneg djk 2)
  · linarith only [sq_pos_of_pos pos]
  · linarith only [pow_le_pow_left₀ pos.le small 2]

private theorem cos_margin {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 3*π/8) :
    35/100 ≤ cos θ := by
  have rt : (√2 : ℝ) ≤ 3/2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have s : 0 ≤ sin (π/8) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have eq := cos_two_mul_eq_one_sub (π/8)
  rw [show 2 * (π/8) = π/4 by ring, cos_pi_div_four] at eq
  have bound : 35/100 ≤ sin (π/8) := by nlinarith
  rw [← cos_pi_div_two_sub] at bound
  exact bound.trans (cos_le_cos_of_nonneg_of_le_pi lo (by linarith [pi_pos]) (by linarith))

/-- Two spokes of a clean star subtending at most 67.5 degrees have a
short enough third side for the strict-support estimate. -/
theorem short_side {p q z : Point} {σ θ : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1) (hs : 0 < σ)
    (small : σ ≤ 1/10) (qBand : |dist p q - σ| ≤ 1/1000 * σ)
    (zBand : |dist p z - σ| ≤ 1/1000 * σ)
    (low : 0 ≤ θ) (high : θ ≤ 3*π/8)
    (dot : inner ℝ (proj p q) (proj p z) = ‖proj p q‖ * ‖proj p z‖ * cos θ) :
    dist q z ≤ 6/5 * σ := by
  obtain ⟨ql, qu⟩ := abs_le.mp qBand
  obtain ⟨zl, zu⟩ := abs_le.mp zBand
  have pq : 996/1000*σ ≤ ‖proj p q‖ :=
    le_trans (by linarith) (proj_lower hp hq (by linarith))
  have pz : 996/1000*σ ≤ ‖proj p z‖ :=
    le_trans (by linarith) (proj_lower hp hz (by linarith))
  have prod := mul_le_mul (mul_le_mul pq pz (by positivity) (norm_nonneg _))
    (cos_margin low high) (by norm_num) (by positivity)
  have qsq := pow_le_pow_left₀ dist_nonneg (show dist p q ≤ 1001/1000*σ by linarith) 2
  have zsq := pow_le_pow_left₀ dist_nonneg (show dist p z ≤ 1001/1000*σ by linarith) 2
  have vert := mul_nonneg (sq_nonneg (dist p q)) (sq_nonneg (dist p z))
  have eq := chord_identity hp hq hz
  rw [dot] at eq
  by_contra! large
  have d := pow_le_pow_left₀ (by positivity) large.le 2
  linarith only [d, eq, vert, qsq, zsq, prod, sq_pos_of_pos hs]

/-- Sort six distinct azimuths without committing to a particular
enumeration of the radial witnesses. -/
private theorem sort_angles {θ : Fin 6 → ℝ} (inj : Function.Injective θ) :
    ∃ e : Equiv.Perm (Fin 6), StrictMono (θ ∘ e) := by
  let s := Finset.univ.image θ
  have size : s.card = 6 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  let f := s.orderEmbOfFin size
  have pre (i : Fin 6) : ∃ j, θ j = f i := by
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem size i)
    exact ⟨j, eq⟩
  choose g hg using pre
  have ginj : Function.Injective g := by
    intro a b h
    apply f.injective
    rw [← hg, ← hg, h]
  let e : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨ginj, rfl⟩)
  refine ⟨e, ?_⟩
  intro a b h
  change θ (g a) < θ (g b)
  rw [hg, hg]
  exact f.strictMono h

private def opening (φ : Fin 6 → ℝ) (a : Fin 6) : ℝ :=
  φ (a+1) - φ a + if a = 5 then 2*π else 0

private theorem full_turn (φ : Fin 6 → ℝ) :
    opening φ 0 + opening φ 1 + opening φ 2 + opening φ 3 + opening φ 4 + opening φ 5 =
      2*π := by
  unfold opening
  norm_num
  ring

/-- Six azimuths with pairwise gaps greater than 13π/40 have all
successive openings bounded by 3π/8. This includes the wraparound. -/
private theorem openings {φ : Fin 6 → ℝ} (mon : StrictMono φ)
    (gaps : ∀ a b, a ≠ b → 13*π/40 < |φ a - φ b| ∧ |φ a - φ b| < 2*π - 13*π/40)
    (a : Fin 6) :
    0 ≤ opening φ a ∧ opening φ a ≤ 3*π/8 ∧
    cos (φ a - φ (a+1)) = cos (opening φ a) := by
  have lower (b : Fin 6) : 13*π/40 < opening φ b := by
    by_cases last : b = 5
    · subst b
      have far := (gaps 5 0 (by decide)).2
      rw [abs_of_pos (sub_pos.mpr (mon (by decide : (0 : Fin 6) < 5)))] at far
      rw [opening, ite_eq_left rfl, show (5+1 : Fin 6) = 0 by decide]
      linarith
    · have h : b < Fin.last 5 := by change b.val < 5; omega
      have up : b < b+1 := by rw [Fin.lt_def, Fin.val_add_one_of_lt h]; omega
      have far := (gaps (b+1) b (ne_of_gt up)).1
      rw [abs_of_pos (sub_pos.mpr (mon up))] at far
      rwa [opening, ite_eq_right last, add_zero]
  refine ⟨by linarith [lower a, pi_pos], ?_, ?_⟩
  · have total := full_turn φ
    have h₀ := lower 0
    have h₁ := lower 1
    have h₂ := lower 2
    have h₃ := lower 3
    have h₄ := lower 4
    have h₅ := lower 5
    fin_cases a <;> norm_num at * <;> linarith
  · rw [← cos_neg, neg_sub, opening]
    split
    · rw [cos_add_two_pi]
    · rw [add_zero]

/-- All six consecutive triples of a clean star have strict supporting
planes. The permutation orders the actual radial neighbors by azimuth. -/
theorem six_caps {y : Fin 6 → Fin n} (star : Star x η i y)
    (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (small : spacing n ≤ 1/10) :
    ∃ e : Equiv.Perm (Fin 6), ∀ a : Fin 6,
      StrictSupport x i (y (e a)) (y (e (a+1))) := by
  obtain ⟨θ, _, dot, gaps⟩ := star.angles unit tol
  have inj : Function.Injective θ := by
    intro a b h
    by_contra ne
    have impossible := (gaps a b ne).1
    rw [h, sub_self, abs_zero] at impossible
    linarith [pi_pos]
  obtain ⟨e, mon⟩ := sort_angles inj
  have gap (a b : Fin 6) (ne : a ≠ b) := gaps (e a) (e b) (e.injective.ne ne)
  have pos := Marking.positive_spacing i
  have band (a : Fin 6) := (star.radii a).trans (mul_le_mul_of_nonneg_right tol pos.le)
  have near (a : Fin 6) : dist (x i) (x (y a)) ≤ 6/5 * spacing n := by
    linarith only [(abs_le.mp (band a)).2, pos]
  refine ⟨e, ?_⟩
  intro a
  obtain ⟨lo, hi, turn⟩ := openings mon gap a
  have angle := dot (e a) (e (a+1))
  simp only [Function.comp_apply] at turn
  rw [turn] at angle
  have side := short_side (unit i) (unit _) (unit _) pos small
    (band (e a)) (band (e (a+1))) lo hi angle
  have ne : a ≠ a + 1 := by fin_cases a <;> decide
  exact radial_triangle unit (star.other _).symm (star.other _).symm
    (star.inj.ne (e.injective.ne ne)) (by linarith) (by linarith)
    star.pass (star.neighbors _) (star.neighbors _) (near _) (near _) side

/-- The strict-support result after removing at most seven sites per
radial failure. Valid for every configuration of unit points. -/
theorem marked_caps (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/1000) (small : spacing n ≤ 1/10) :
    (marked x η).card ≤ 7 * exceptions (Radial x η) ∧
    ∀ i, i ∉ marked x η → ∃ y, Star x η i y ∧
      ∀ a : Fin 6, StrictSupport x i (y a) (y (a+1)) := by
  refine ⟨marked_card unit tol, ?_⟩
  intro i clear
  obtain ⟨y, star⟩ := star_of_clear clear
  obtain ⟨e, caps⟩ := six_caps star unit tol small
  refine ⟨y ∘ e, ?_, caps⟩
  exact ⟨star.pass, star.inj.comp e.injective, fun a => star.other (e a),
    fun a => star.neighbors (e a), fun a => star.radii (e a),
    fun a b ne => star.apart (e a) (e b) (e.injective.ne ne)⟩

/-- The supporting plane cuts the whole convex hull in precisely the
convex hull of the three vertices. -/
theorem StrictSupport.hull (support : StrictSupport x i j k) :
    ∃ (u : Point) (t : ℝ), u ≠ 0 ∧ 0 < t ∧
      (∀ z ∈ convexHull ℝ (Set.range x), inner ℝ u z ≤ t) ∧
      {z ∈ convexHull ℝ (Set.range x) | inner ℝ u z = t} =
        convexHull ℝ ({x i, x j, x k} : Set Point) := by
  obtain ⟨_, _, _, u, t, ne, pos, hi, hj, hk, below⟩ := support
  let sites : Set Point := {x i, x j, x k}
  let face := convexHull ℝ sites
  have incl : sites ⊆ Set.range x := by
    intro z hz
    simp only [sites, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> exact Set.mem_range_self _
  have onPlane : face ⊆ {z | inner ℝ u z = t} := by
    have lin : IsLinearMap ℝ (fun z => inner ℝ u z) :=
      ⟨fun _ _ => inner_add_right _ _ _, fun _ _ => real_inner_smul_right _ _ _⟩
    apply convexHull_min _ (convex_hyperplane lin t)
    intro z hz
    simp only [sites, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  let region := {z | inner ℝ u z ≤ t ∧ (inner ℝ u z = t → z ∈ face)}
  have regionConvex : Convex ℝ region := by
    apply convex_iff_openSegment_subset.mpr
    rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩ _ ⟨a, b, ha, hb, sum, rfl⟩
    have lhs := mul_le_mul_of_nonneg_left hp ha.le
    have rhs := mul_le_mul_of_nonneg_left hq hb.le
    have total : a*t + b*t = t := by rw [← add_mul, sum, one_mul]
    simp only [region, Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right]
    refine ⟨(add_le_add lhs rhs).trans_eq total, ?_⟩
    intro full
    have atP : inner ℝ u p = t := by
      by_contra bad
      linarith only [full, total, rhs, mul_lt_mul_of_pos_left (hp.lt_of_ne bad) ha]
    have atQ : inner ℝ u q = t := by
      by_contra bad
      linarith only [full, total, lhs, mul_lt_mul_of_pos_left (hq.lt_of_ne bad) hb]
    exact convex_convexHull ℝ sites (ep atP) (eq atQ) ha.le hb.le sum
  have hull : convexHull ℝ (Set.range x) ⊆ region := by
    apply convexHull_min _ regionConvex
    rintro _ ⟨l, rfl⟩
    by_cases h : x l ∈ sites
    · have member := subset_convexHull ℝ sites h
      have on : inner ℝ u (x l) = t := onPlane member
      exact ⟨on.le, fun _ => member⟩
    have lt := below l (by rintro rfl; simp [sites] at h)
      (by rintro rfl; simp [sites] at h) (by rintro rfl; simp [sites] at h)
    exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  refine ⟨u, t, ne, pos, fun _ hz => (hull hz).1, ?_⟩
  exact Set.Subset.antisymm (fun _ hz => (hull hz.1).2 hz.2)
    (fun _ hz => ⟨convexHull_mono incl hz, onPlane hz⟩)

/-- Three distinct points of the unit sphere span a genuine triangle.
Expressed by independence of the two edges issuing from p. -/
theorem triangle_independent {p q z : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hz : ‖z‖ = 1) (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z) :
    LinearIndependent ℝ ![q-p, z-p] := by
  apply linearIndependent_fin2.mpr
  refine ⟨sub_ne_zero.mpr pz.symm, ?_⟩
  intro a
  change a • (z-p) ≠ q-p
  intro h
  have u (v : Point) (hv : ‖v‖ = 1) : ‖v-p‖^2 = -2 * inner ℝ p (v-p) := by
    rw [norm_sub_sq_real, real_inner_comm p v, inner_sub_right,
      real_inner_self_eq_norm_sq, hv, hp]
    ring
  have e := u q hq
  rw [← h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at e
  have cancel : (a*(a-1))*‖z-p‖^2 = 0 := by
    linarith only [e, congrArg (fun s => a*s) (u z hz)]
  have zero := (mul_eq_zero.mp cancel).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr pz.symm)))
  rcases mul_eq_zero.mp zero with h0 | h1
  · rw [h0, zero_smul] at h
    exact (sub_ne_zero.mpr pq.symm) h.symm
  · rw [sub_eq_zero.mp h1, one_smul] at h
    exact qz (sub_left_inj.mp h.symm)

/-- The geometric conclusion at every unmarked center. The six triangles
are nondegenerate and each is the exact exposed section of the convex hull. -/
theorem hull_stars (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/1000) (small : spacing n ≤ 1/10) :
    (marked x η).card ≤ 7 * exceptions (Radial x η) ∧
    ∀ i, i ∉ marked x η → ∃ y, Star x η i y ∧ ∀ a : Fin 6,
      LinearIndependent ℝ ![x (y a) - x i, x (y (a+1)) - x i] ∧
      ∃ (u : Point) (t : ℝ), u ≠ 0 ∧ 0 < t ∧
        (∀ z ∈ convexHull ℝ (Set.range x), inner ℝ u z ≤ t) ∧
        {z ∈ convexHull ℝ (Set.range x) | inner ℝ u z = t} =
          convexHull ℝ ({x i, x (y a), x (y (a+1))} : Set Point) := by
  obtain ⟨size, stars⟩ := marked_caps unit tol small
  refine ⟨size, ?_⟩
  intro i clear
  obtain ⟨y, star, caps⟩ := stars i clear
  refine ⟨y, star, ?_⟩
  intro a
  have sep {j k : Fin n} (pass : Radial x η j) (ne : j ≠ k) : x j ≠ x k := by
    have positive := mul_pos (by linarith : 0 < 1-η) (Marking.positive_spacing j)
    exact dist_pos.mp (positive.trans_le (pass.1 k ne.symm))
  have s := caps a
  exact ⟨triangle_independent (unit _) (unit _) (unit _) (sep star.pass s.1)
    (sep star.pass s.2.1) (sep (star.neighbors a) s.2.2.1), s.hull⟩

end Thomson.EmptyCap
