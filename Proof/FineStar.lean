module

public import EmptyCap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Quantitative rim estimate on clean radial stars

Adjacent outer vertices in azimuth order have relative chord error at
most 125η + 21σ². The same order gives all six exposed hull triangles.
No minimality, power bound on η, or triangulation assumption is needed.
-/

noncomputable section
namespace Thomson.FineStar
open Real LocalGap RadialStars EmptyCap

variable {n : ℕ} {x : Config n} {i : Fin n} {η σ θ : ℝ}

/-- A radial squared distance lies in a convenient affine window. -/
private theorem radial_sq {r : ℝ} (hr : 0 ≤ r) (pos : 0 < σ)
    (tol : η ≤ 1/1000) (band : |r - σ| ≤ η * σ) :
    (1-2*η)*σ^2 ≤ r^2 ∧ r^2 ≤ (1+3*η)*σ^2 := by
  obtain ⟨l, u⟩ := abs_le.mp band
  have ep : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans band) pos
  have low : (1-η)*σ ≤ r := by linarith
  have high : r ≤ (1+η)*σ := by linarith
  have error : η^2 ≤ η := by nlinarith
  constructor
  · have lowSq := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-η) pos.le) low 2
    linarith only [lowSq, mul_nonneg (sq_nonneg η) (sq_nonneg σ)]
  · linarith only [pow_le_pow_left₀ hr high 2, mul_le_mul_of_nonneg_right error (sq_nonneg σ)]

private theorem tangent_sq {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (pos : 0 < σ) (tol : η ≤ 1/1000) (band : |dist p q - σ| ≤ η * σ) :
    (1-2*η-σ^2)*σ^2 ≤ ‖proj p q‖^2 := by
  obtain ⟨lo, hi⟩ := radial_sq dist_nonneg pos tol band
  have upper : dist p q ^ 2 ≤ 2 * σ^2 := by
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have fourth := pow_le_pow_left₀ (sq_nonneg _) upper 2
  have id := chord_identity hp hq hq
  rw [dist_self, real_inner_self_eq_norm_sq] at id
  linarith only [id, fourth, lo]

/-- Compare the squared rim length to the equal-radius flat cosine rule.
The cost 2σ² is relative to σ² and hence fourth order in the chord. -/
theorem chord_upper {p q z : Point}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (pos : 0 < σ) (tol : η ≤ 1/1000)
    (qr : |dist p q - σ| ≤ η * σ) (zr : |dist p z - σ| ≤ η * σ)
    (low : 0 ≤ θ) (high : θ ≤ 3*π/8)
    (angle : inner ℝ (proj p q) (proj p z) = ‖proj p q‖ * ‖proj p z‖ * cos θ) :
    dist q z ^ 2 ≤ (2 - 2*cos θ + 10*η + 2*σ^2)*σ^2 := by
  have ep : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans qr) pos
  have qp := tangent_sq hp hq pos tol qr
  have zp := tangent_sq hp hz pos tol zr
  have product : (1-2*η-σ^2)*σ^2 ≤ ‖proj p q‖ * ‖proj p z‖ := by
    rcases le_total ‖proj p q‖ ‖proj p z‖ with h | h
    · rw [sq (‖proj p q‖)] at qp
      exact qp.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    · rw [sq (‖proj p z‖)] at zp
      exact zp.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have cosine := cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ)
    (by linarith [pi_pos]) (by linarith [pi_pos])
  have dot := mul_le_mul_of_nonneg_right product cosine
  have remainder := mul_le_of_le_one_right
    (show 0 ≤ (2*η+σ^2)*σ^2 by positivity) (cos_le_one θ)
  have id := chord_identity hp hq hz
  rw [angle] at id
  have qsq := (radial_sq dist_nonneg pos tol qr).2
  have zsq := (radial_sq dist_nonneg pos tol zr).2
  have vert := mul_nonneg (sq_nonneg (dist p q)) (sq_nonneg (dist p z))
  linarith only [id, dot, remainder, qsq, zsq, vert]

/-- On [0,π/3] the deficit in angle is at most four times the
excess of cosine over 1/2. -/
theorem deficit (lo : 0 ≤ θ) (hi : θ ≤ π/3) :
    π/3 - θ ≤ 4 * (cos θ - 1/2) := by
  have left : 1/2 ≤ sin ((π/3+θ)/2) := by
    rw [← sin_pi_div_six]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos]
  have arg : 0 ≤ (π/3-θ)/2 := by linarith
  have coeff : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have right := (mul_le_mul_of_nonneg_right coeff arg).trans
    (Real.mul_le_sin arg (by linarith [pi_pos]))
  have prod := mul_le_mul left right (by positivity) (by linarith)
  have eq := cos_sub_cos (π/3) θ
  rw [cos_pi_div_three] at eq
  linarith only [prod, eq]

theorem opening_lower {d : ℝ} (pos : 0 < σ) (ep : 0 ≤ η) (tol : η ≤ 1/1000)
    (low : 0 ≤ θ) (sep : (1-η)*σ ≤ d)
    (upper : d^2 ≤ (2 - 2*cos θ + 10*η + 2*σ^2)*σ^2) :
    π/3 - (24*η + 4*σ^2) ≤ θ := by
  have ll : (1-2*η)*σ^2 ≤ d^2 := by
    have posL := mul_nonneg (by linarith : 0 ≤ 1-η) pos.le
    linarith only [pow_le_pow_left₀ posL sep 2, mul_nonneg (sq_nonneg η) (sq_nonneg σ)]
  have h := le_of_mul_le_mul_right (ll.trans upper) (sq_pos_of_pos pos)
  rcases le_total θ (π/3) with small | large
  · linarith only [h, deficit low small]
  · linarith only [large, ep, sq_nonneg σ]

/-- Convert opening bounds back to a two-sided rim estimate. -/
theorem rim_bound {d : ℝ} (pos : 0 < σ) (ep : 0 ≤ η)
    (low : π/3 - (24*η + 4*σ^2) ≤ θ) (high : θ ≤ π/3 + 5*(24*η + 4*σ^2))
    (sep : (1-η)*σ ≤ d)
    (upper : d^2 ≤ (2 - 2*cos θ + 10*η + 2*σ^2)*σ^2) :
    |d-σ| ≤ (125*η + 21*σ^2)*σ := by
  have gap : |θ-π/3| ≤ 5*(24*η + 4*σ^2) := by
    rw [abs_le]
    constructor <;> linarith only [low, high, ep, sq_nonneg σ]
  have c := (abs_cos_sub_cos_le θ (π/3)).trans gap
  rw [cos_pi_div_three, abs_le] at c
  have target : d^2 ≤ (1+250*η+42*σ^2)*σ^2 :=
    upper.trans (mul_le_mul_of_nonneg_right (by linarith only [c.1]) (sq_nonneg _))
  have bound : d ≤ σ + (125*η+21*σ^2)*σ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [target, sq_nonneg ((125*η+21*σ^2)*σ)]
  rw [abs_le]
  constructor
  · linarith only [sep, mul_nonneg ep pos.le, pow_nonneg pos.le 3]
  · linarith only [bound]

/-- Order all labels by their distinct azimuths. -/
private theorem cyclic_order {θ : Fin 6 → ℝ} (inj : Function.Injective θ) :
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

/-- Consecutive azimuth gap, including the final wraparound. -/
def turn (φ : Fin 6 → ℝ) (a : Fin 6) : ℝ :=
  φ (a+1) - φ a + if a = 5 then 2*π else 0

theorem turn_sum (φ : Fin 6 → ℝ) :
    ∑ a, turn φ a = 2*π := by
  simp only [Fin.sum_univ_succ, turn]
  norm_num
  ring

/-- A common lower bound on all turns gives an upper bound on each by
subtracting five others from the total. -/
theorem turn_upper {φ : Fin 6 → ℝ} {b : ℝ} (lower : ∀ a, b ≤ turn φ a) (j : Fin 6) :
    turn φ j ≤ 2*π - 5*b := by
  have rest := Finset.sum_le_sum (s := Finset.univ.erase j)
    (fun i _ => lower i)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at rest
  norm_num at rest
  linarith only [rest, turn_sum φ]

private theorem opening_coarse {φ : Fin 6 → ℝ} (mon : StrictMono φ)
    (gaps : ∀ a b, a ≠ b → 13*π/40 < |φ a - φ b| ∧ |φ a - φ b| < 2*π - 13*π/40)
    (a : Fin 6) :
    0 ≤ turn φ a ∧ turn φ a ≤ 3*π/8 ∧
    cos (φ a - φ (a+1)) = cos (turn φ a) := by
  have lower (b : Fin 6) : 13*π/40 ≤ turn φ b := by
    by_cases last : b = 5
    · subst b
      have far := (gaps 5 0 (by decide)).2
      rw [abs_of_pos (sub_pos.mpr (mon (by decide : (0 : Fin 6) < 5)))] at far
      rw [turn, ite_eq_left rfl, show (5+1 : Fin 6) = 0 by decide]
      linarith
    · have h : b < Fin.last 5 := by change b.val < 5; omega
      have up : b < b+1 := by rw [Fin.lt_def, Fin.val_add_one_of_lt h]; omega
      have far := (gaps (b+1) b (ne_of_gt up)).1
      rw [abs_of_pos (sub_pos.mpr (mon up))] at far
      rw [turn, ite_eq_right last, add_zero]
      exact far.le
  refine ⟨by linarith [lower a, pi_pos], by linarith [turn_upper lower a], ?_⟩
  rw [← cos_neg, neg_sub, turn]
  split
  · rw [cos_add_two_pi]
  · rw [add_zero]

/-- One scaled cosine-rule bound and one supporting plane for each
consecutive neighbor pair in angular order. -/
private theorem ordered_estimate {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}
    (star : Star x η i y) (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/1000) (small : spacing n ≤ 1/10) (mon : StrictMono φ)
    (dot : ∀ a b, inner ℝ (proj (x i) (x (y a))) (proj (x i) (x (y b))) =
      ‖proj (x i) (x (y a))‖ * ‖proj (x i) (x (y b))‖ * cos (φ a - φ b))
    (gaps : ∀ a b, a ≠ b → 13*π/40 < |φ a - φ b| ∧ |φ a - φ b| < 2*π - 13*π/40)
    (a : Fin 6) : StrictSupport x i (y a) (y (a+1)) ∧
      0 ≤ turn φ a ∧ (1-η)*spacing n ≤ dist (x (y a)) (x (y (a+1))) ∧
      dist (x (y a)) (x (y (a+1))) ^ 2 ≤
        (2-2*cos (turn φ a) + 10*η + 2*spacing n^2)*spacing n^2 := by
  have pos := Marking.positive_spacing i
  have band (b : Fin 6) := (star.radii b).trans (mul_le_mul_of_nonneg_right tol pos.le)
  have near (b : Fin 6) : dist (x i) (x (y b)) ≤ 6/5 * spacing n := by
    linarith only [(abs_le.mp (band b)).2, pos]
  obtain ⟨lo, hi, same⟩ := opening_coarse mon gaps a
  have angle := dot a (a+1)
  rw [same] at angle
  have side := short_side (unit i) (unit _) (unit _) pos small
    (band a) (band (a+1)) lo hi angle
  have ne : a ≠ a + 1 := by fin_cases a <;> decide
  refine ⟨?_, lo, star.apart _ _ ne, ?_⟩
  · exact radial_triangle unit (star.other _).symm (star.other _).symm
      (star.inj.ne ne) (by linarith) (by linarith)
      star.pass (star.neighbors _) (star.neighbors _) (near _) (near _) side
  · exact chord_upper (unit i) (unit _) (unit _) pos tol
      (star.radii a) (star.radii (a+1)) lo hi angle

/-- One ordering witnesses the radial, angular, rim, and exposed-face
properties simultaneously. The angles refer to projections at the center. -/
structure Cycle (x : Config n) (η : ℝ) (i : Fin n) (y : Fin 6 → Fin n)
    (φ : Fin 6 → ℝ) : Prop where
  star : Star x η i y
  order : StrictMono φ
  singleTurn : φ 5 < φ 0 + 2*π
  angles : ∀ a b, inner ℝ (proj (x i) (x (y a))) (proj (x i) (x (y b))) =
    ‖proj (x i) (x (y a))‖ * ‖proj (x i) (x (y b))‖ * cos (φ a - φ b)
  turns : ∀ a, π/3 - (24*η + 4*spacing n^2) ≤ turn φ a ∧
    turn φ a ≤ π/3 + 5*(24*η + 4*spacing n^2)
  rim : ∀ a, |dist (x (y a)) (x (y (a+1))) - spacing n| ≤
    (125*η + 21*spacing n^2)*spacing n
  caps : ∀ a, StrictSupport x i (y a) (y (a+1))

/-- Sort any clean radial star and control each rim, including the
last-to-first link. The six openings sum to 2π exactly. -/
theorem star_cycle {y : Fin 6 → Fin n} (star : Star x η i y)
    (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (small : spacing n ≤ 1/10) :
    ∃ (e : Equiv.Perm (Fin 6)) (φ : Fin 6 → ℝ), Cycle x η i (y ∘ e) φ := by
  obtain ⟨θ, _, dot, gaps⟩ := star.angles unit tol
  have inj : Function.Injective θ := by
    intro a b h
    by_contra ne
    have impossible := (gaps a b ne).1
    rw [h, sub_self, abs_zero] at impossible
    linarith [pi_pos]
  obtain ⟨e, mon⟩ := cyclic_order inj
  let φ := θ ∘ e
  have gap (a b : Fin 6) (ne : a ≠ b) := gaps (e a) (e b) (e.injective.ne ne)
  have ordered : Star x η i (y ∘ e) :=
    ⟨star.pass, star.inj.comp e.injective, fun a => star.other (e a),
      fun a => star.neighbors (e a), fun a => star.radii (e a),
      fun a b ne => star.apart (e a) (e b) (e.injective.ne ne)⟩
  have info := ordered_estimate ordered unit tol small mon (fun a b => dot (e a) (e b)) gap
  have pos := Marking.positive_spacing i
  have ep : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (star.radii 0)) pos
  have lower (a : Fin 6) : π/3 - (24*η + 4*spacing n^2) ≤ turn φ a := by
    obtain ⟨_, lo, sep, upper⟩ := info a
    exact opening_lower pos ep tol lo sep upper
  have upper (a : Fin 6) : turn φ a ≤ π/3 + 5*(24*η + 4*spacing n^2) := by
    linarith only [turn_upper lower a]
  have last : φ 5 < φ 0 + 2*π := by
    have h : |φ 5 - φ 0| < 2*π - 13*π/40 := (gap 5 0 (by decide)).2
    linarith only [h, le_abs_self (φ 5 - φ 0), pi_pos]
  refine ⟨e, φ, ordered, mon, last, fun a b => dot (e a) (e b),
    fun a => ⟨lower a, upper a⟩, ?_, fun a => (info a).1⟩
  intro a
  obtain ⟨_, _, sep, bound⟩ := info a
  exact rim_bound pos ep (lower a) (upper a) sep bound

/-- The uniform marking statement for all configurations on the unit
sphere with small enough spacing. The two smallness conditions are independent. -/
theorem marked_cycles (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000)
    (small : spacing n ≤ 1/10) :
    (marked x η).card ≤ 7 * exceptions (Radial x η) ∧
      ∀ i, i ∉ marked x η → ∃ y φ, Cycle x η i y φ := by
  refine ⟨marked_card unit tol, ?_⟩
  intro i clear
  obtain ⟨y, star⟩ := star_of_clear clear
  obtain ⟨e, φ, cycle⟩ := star_cycle star unit tol small
  exact ⟨y ∘ e, φ, cycle⟩

variable {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

/-- A single constant times η+σ² suffices for both the radii and rims. -/
theorem Cycle.all_edges (cycle : Cycle x η i y φ) (a : Fin 6) :
    |dist (x i) (x (y a)) - spacing n| ≤ 125*(η+spacing n^2)*spacing n ∧
    |dist (x (y a)) (x (y (a+1))) - spacing n| ≤ 125*(η+spacing n^2)*spacing n := by
  have pos := Marking.positive_spacing i
  have ep := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (cycle.star.radii a)) pos
  constructor
  · exact (cycle.star.radii a).trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (spacing n)]) pos.le)
  · exact (cycle.rim a).trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (spacing n)]) pos.le)

/-- The exact contact set of the supporting plane and the full convex
hull is the nondegenerate consecutive triangle in this same order. -/
theorem Cycle.exposed (cycle : Cycle x η i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/1000) (a : Fin 6) :
    LinearIndependent ℝ ![x (y a) - x i, x (y (a+1)) - x i] ∧
    ∃ (u : Point) (t : ℝ), u ≠ 0 ∧ 0 < t ∧
      (∀ z ∈ convexHull ℝ (Set.range x), inner ℝ u z ≤ t) ∧
      {z ∈ convexHull ℝ (Set.range x) | inner ℝ u z = t} =
        convexHull ℝ ({x i, x (y a), x (y (a+1))} : Set Point) := by
  have sep {j k : Fin n} (pass : Radial x η j) (ne : j ≠ k) : x j ≠ x k := by
    have positive := mul_pos (by linarith : 0 < 1-η) (Marking.positive_spacing j)
    exact dist_pos.mp (positive.trans_le (pass.1 k ne.symm))
  have s := cycle.caps a
  exact ⟨triangle_independent (unit _) (unit _) (unit _)
    (sep cycle.star.pass s.1) (sep cycle.star.pass s.2.1)
    (sep (cycle.star.neighbors a) s.2.2.1), s.hull⟩

/-- The same estimate in the h = 1/√n notation of the lower-bound draft. -/
theorem Cycle.rim_h (cycle : Cycle x η i y φ) (a : Fin 6) :
    |dist (x (y a)) (x (y (a+1))) - spacing n| ≤
      420*(η + (Thomson.h n)^2) * spacing n := by
  have pos := Marking.positive_spacing i
  have ep := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (cycle.star.radii a)) pos
  have root : (8:ℝ)/5 ≤ √3 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  have coefficient : 8*π / √3 ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [root, pi_le_four]
  have scale : spacing n ^ 2 ≤ 20 * (Thomson.h n)^2 := by
    rw [spacing, mul_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 8*π / √3)]
    exact mul_le_mul_of_nonneg_right coefficient (sq_nonneg _)
  exact (cycle.rim a).trans (mul_le_mul_of_nonneg_right (by linarith only [ep, scale]) pos.le)

end Thomson.FineStar
