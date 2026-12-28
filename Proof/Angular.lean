module

public import HexMarking

@[expose] public section

/-!
# From a near-equilateral cyclic star to an angular comparison

We derive the ray data in HexMarking from unit norms and the six radial
and consecutive edge estimates. The constants are deliberately conservative.
-/

noncomputable section
namespace Thomson.Marking

open Real LocalGap

private theorem small_sine : (1 : ℝ) / 40 ≤ sin (π / 120) := by
  have h : ∀ n : ℕ, n ≤ 20 → sin (n * (π / 120)) ≤ n * sin (π / 120) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn' : (n : ℝ) ≤ 20 := by exact_mod_cast (show n ≤ 20 by omega)
      have hnpi := mul_le_mul_of_nonneg_right hn' Real.pi_pos.le
      have left : 0 ≤ sin (n * (π / 120)) :=
        sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      have right : 0 ≤ sin (π / 120) :=
        sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [sin_add_le_sin_add_sin left right, ih (by omega)]
  have last := h 20 (by decide)
  rw [show ((20 : ℕ) : ℝ) * (π / 120) = π / 6 by norm_num; ring,
    sin_pi_div_six] at last
  norm_num at last
  linarith

theorem cosine_margin : (51 : ℝ) / 100 < cos (13 * π / 40) := by
  have rt₂ : (7 : ℝ) / 5 ≤ √2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have rt₃ : (17 : ℝ) / 10 ≤ √3 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  have e : 921 / 1000 ≤ cos (π / 8) := by
    rw [cos_pi_div_eight]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 + √2 by positivity), sqrt_nonneg (2 + √2)]
  have m := cos_two_mul (π / 16)
  rw [show 2 * (π / 16) = π / 8 by ring] at m
  have p : 0 ≤ cos (π / 16) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_pos])
  have c : 98 / 100 ≤ cos (π / 16) := by nlinarith only [p, e, m]
  have cc : 98 / 100 ≤ cos (π / 120) :=
    c.trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos]))
  rw [show 13 * π / 40 = π / 3 - π / 120 by ring, cos_sub, cos_pi_div_three,
    sin_pi_div_three]
  nlinarith only [cc, mul_le_mul rt₃ small_sine (by norm_num) (sqrt_nonneg _)]

private theorem lower_gap {p q z : Point} {σ θ : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (pos : 0 < σ) (small : σ ≤ 1 / 10)
    (rq : |dist p q - σ| ≤ 1 / 1000 * σ) (rz : |dist p z - σ| ≤ 1 / 1000 * σ)
    (edge : |dist q z - σ| ≤ 1 / 1000 * σ)
    (theta : 0 ≤ θ)
    (angle : inner ℝ (proj p q) (proj p z) = ‖proj p q‖ * ‖proj p z‖ * cos θ) :
    13 * π / 40 ≤ θ := by
  by_contra! fail
  have cosine := cosine_margin.le.trans
    (cos_le_cos_of_nonneg_of_le_pi theta (by linarith [pi_pos]) fail.le)
  obtain ⟨ql, qu⟩ := abs_le.mp rq
  obtain ⟨zl, zu⟩ := abs_le.mp rz
  have pr : (996 : ℝ) / 1000 * σ ≤ ‖proj p q‖ :=
    le_trans (by linarith) (proj_lower hp hq (by linarith))
  have pt : (996 : ℝ) / 1000 * σ ≤ ‖proj p z‖ :=
    le_trans (by linarith) (proj_lower hp hz (by linarith))
  have low := mul_le_mul (mul_le_mul pr pt (by positivity) (norm_nonneg _))
    cosine (by norm_num) (by positivity)
  have qsq := pow_le_pow_left₀ (dist_nonneg (x := p) (y := q))
    (show dist p q ≤ 1001/1000 * σ by linarith) 2
  have zsq := pow_le_pow_left₀ (dist_nonneg (x := p) (y := z))
    (show dist p z ≤ 1001/1000 * σ by linarith) 2
  have esq := pow_le_pow_left₀ (show 0 ≤ 999/1000 * σ by positivity)
    (show 999/1000 * σ ≤ dist q z by linarith [(abs_le.mp edge).1]) 2
  have eq := chord_identity hp hq hz
  rw [angle] at eq
  have vert := mul_nonneg (sq_nonneg (dist p q)) (sq_nonneg (dist p z))
  nlinarith only [eq, low, qsq, zsq, esq, vert, sq_pos_of_pos pos]

private theorem polar (a b start : ℝ) (unit : a ^ 2 + b ^ 2 = 1) :
    ∃ φ : ℝ, start ≤ φ ∧ φ ≤ start + 2*π ∧ cos φ = a ∧ sin φ = b := by
  have h : a ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg b]
  obtain ⟨t, _, ht⟩ := surjOn_cos h
  have sq : sin t ^ 2 = b ^ 2 := by rw [← ht] at unit; linarith only [unit, cos_sq_add_sin_sq t]
  have base : ∃ w, cos w = a ∧ sin w = b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact ⟨t, ht, e⟩
    · exact ⟨-t, by rw [cos_neg, ht], by rw [sin_neg, e, neg_neg]⟩
  obtain ⟨w, hw, hw'⟩ := base
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos w start
  rw [zsmul_eq_mul] at hn
  exact ⟨_, hn.1, hn.2.le, (cos_sub_int_mul_two_pi w n).trans hw,
    (sin_sub_int_mul_two_pi w n).trans hw'⟩

private structure Frame (p u v : Point) : Prop where
  hp : ‖p‖ = 1
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  uv : inner ℝ u v = 0
  pu : inner ℝ p u = 0
  pv : inner ℝ p v = 0

namespace Frame

variable {p u v : Point}

private theorem parseval (F : Frame p u v) (w : Point) (perp : inner ℝ p w = 0) :
    inner ℝ u w ^ 2 + inner ℝ v w ^ 2 = ‖w‖ ^ 2 := by
  let basis : Fin 3 → Point := ![p, u, v]
  have orth : Orthonormal ℝ basis := by
    rw [orthonormal_iff_ite]
    have up := (real_inner_comm p u).trans F.pu
    have vp := (real_inner_comm p v).trans F.pv
    have vu := (real_inner_comm u v).trans F.uv
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [basis, F.hp, F.hu, F.hv, F.uv, F.pu, F.pv, up, vp, vu]
  have span := orth.linearIndependent.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have id := (OrthonormalBasis.mk orth span.ge).sum_sq_inner_right w
  rw [OrthonormalBasis.coe_mk, Fin.sum_univ_three] at id
  simpa [basis, perp] using id

private theorem azimuth (F : Frame p u v) (w : Point) (start : ℝ)
    (perp : inner ℝ p w = 0) :
    ∃ φ : ℝ, start ≤ φ ∧ φ ≤ start + 2*π ∧
      inner ℝ u w = ‖w‖ * cos φ ∧ inner ℝ v w = ‖w‖ * sin φ := by
  by_cases h : ‖w‖ = 0
  · have hw := norm_eq_zero.mp h
    exact ⟨start, le_rfl, by linarith [pi_pos], by simp [hw], by simp [hw]⟩
  have id : (inner ℝ u w / ‖w‖)^2 + (inner ℝ v w / ‖w‖)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, F.parseval w perp, div_self (pow_ne_zero _ h)]
  obtain ⟨φ, lo, hi, c, s⟩ := polar _ _ start id
  exact ⟨φ, lo, hi, by rw [c, mul_div_cancel₀ _ h], by rw [s, mul_div_cancel₀ _ h]⟩

private theorem components (F : Frame p u v) {q : Point} {r z t : ℝ}
    (pos : 0 < r)
    (form : q = z • p + r • (cos t • u + sin t • v)) :
    proj p q = r • (cos t • u + sin t • v) ∧
    ‖proj p q‖ = r ∧
    inner ℝ u (proj p q) = r * cos t ∧ inner ℝ v (proj p q) = r * sin t := by
  have pr : proj p q = r • (cos t • u + sin t • v) := by
    simp [proj, form, inner_add_right, real_inner_smul_right, F.pu, F.pv,
      F.hp]
  have c : inner ℝ u (proj p q) = r * cos t := by
    simp [pr, inner_add_right, real_inner_smul_right, F.hu, F.uv]
  have s : inner ℝ v (proj p q) = r * sin t := by
    have vu := (real_inner_comm u v).trans F.uv
    simp [pr, inner_add_right, real_inner_smul_right, F.hv, vu]
  have perp : inner ℝ p (proj p q) = 0 := by
    simp [proj, inner_sub_right, real_inner_smul_right, F.hp]
  have id := F.parseval (proj p q) perp
  rw [c, s, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one] at id
  exact ⟨pr, by nlinarith [norm_nonneg (proj p q)], c, s⟩

private theorem dot {q w : Point} {r t φ : ℝ}
    (form : proj p q = r • (cos t • u + sin t • v))
    (norm : ‖proj p q‖ = r)
    (c : inner ℝ u w = ‖w‖ * cos φ) (s : inner ℝ v w = ‖w‖ * sin φ) :
    inner ℝ (proj p q) w = ‖proj p q‖ * ‖w‖ * cos (φ - t) := by
  rw [norm, form, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, c, s, cos_sub]
  ring

end Frame

/-- Unroll the six cyclic azimuths through one additional endpoint. -/
private def unroll (θ : Fin 6 → ℝ) (j : ℕ) : ℝ :=
  if h : j < 6 then θ ⟨j, h⟩ else θ 0 + 2 * π

private theorem unroll_val (θ : Fin 6 → ℝ) (j : Fin 6) :
    unroll θ j.val = θ j := by simp [unroll, j.isLt]

private theorem unroll_next {θ : Fin 6 → ℝ}
    (mon : StrictMono θ) (last : θ 5 < θ 0 + 2 * π) (j : Fin 6) :
    0 ≤ unroll θ (j.val + 1) - θ j ∧
    cos (θ (j + 1) - θ j) = cos (unroll θ (j.val + 1) - θ j) := by
  by_cases e : j = 5
  · subst j
    rw [show (5 + 1 : Fin 6) = 0 by decide,
      show unroll θ ((5 : Fin 6).val + 1) = θ 0 + 2 * π by rfl]
    refine ⟨sub_nonneg.mpr last.le, ?_⟩
    rw [show θ 0 + 2 * π - θ 5 = (θ 0 - θ 5) + 2 * π by ring, cos_add_two_pi]
  · have h : j < Fin.last 5 := by change j.val < 5; omega
    have up : (j + 1).val = j.val + 1 := Fin.val_add_one_of_lt h
    have lt : j < j + 1 := Fin.lt_def.mpr (by omega)
    rw [← up, unroll_val]
    exact ⟨sub_nonneg.mpr (mon lt).le, rfl⟩

/-- Unit-sphere coordinates, a cyclic order and small errors on the twelve
lengths force the angular witness data. No ray hypothesis is used. -/
theorem rayData_of_feasible {n : ℕ} {x : Config n} {η : ℝ}
    (feas : Feasible x) (small : Thomson.spacing n ≤ 1 / 10) (tol : η ≤ 1 / 1000) :
    RayData x η := by
  intro i y k cycle radial consecutive _ _
  obtain ⟨u, v, θ, r, z, hu, hv, uv, pu, pv, mon, last, forms⟩ := cycle
  have F : Frame (x i) u v := ⟨feas.2 i, hu, hv, uv, pu, pv⟩
  have data (j : Fin 6) := F.components (q := x (y j)) (forms j).1 (forms j).2
  have pos := positive_spacing i
  have budget := mul_le_mul_of_nonneg_right tol pos.le
  have rays : SixRays (unroll θ) := by
    constructor
    · rfl
    · intro a ha
      let j : Fin 6 := ⟨a, ha⟩
      change 13 * π / 40 ≤ unroll θ (j.val + 1) - unroll θ j.val
      rw [unroll_val]
      obtain ⟨nonneg, angle⟩ := unroll_next mon last j
      have first := data j
      have other := data (j+1)
      have dc : inner ℝ u (proj (x i) (x (y (j+1)))) =
          ‖proj (x i) (x (y (j+1)))‖ * cos (θ (j+1)) := by
        rw [other.2.1]; exact other.2.2.1
      have ds : inner ℝ v (proj (x i) (x (y (j+1)))) =
          ‖proj (x i) (x (y (j+1)))‖ * sin (θ (j+1)) := by
        rw [other.2.1]; exact other.2.2.2
      have dot := Frame.dot first.1 first.2.1 dc ds
      rw [angle] at dot
      exact lower_gap (feas.2 i) (feas.2 (y j)) (feas.2 (y (j+1))) pos small
        ((radial j).trans budget) ((radial (j+1)).trans budget)
        ((consecutive j).trans budget) nonneg dot
  have perp : inner ℝ (x i) (proj (x i) (x k)) = 0 := by
    simp [proj, inner_sub_right, real_inner_smul_right, feas.2 i]
  obtain ⟨φ, lo, hi, c, s⟩ := F.azimuth _ (unroll θ 0) perp
  refine ⟨unroll θ, φ, rays, lo, hi, ?_⟩
  intro j
  rw [unroll_val]
  exact Frame.dot (data j).1 (data j).2.1 c s

theorem angularComparison_of_feasible {n : ℕ} {x : Config n} {η : ℝ}
    (feas : Feasible x) (small : Thomson.spacing n ≤ 1 / 10) (tol : η ≤ 1 / 1000) :
    AngularComparison x η :=
  (rayData_of_feasible feas small tol).comparison feas.2 small (by linarith)

/-- A conservative threshold giving the required bound on σ. -/
theorem spacing_small {n : ℕ} (large : 1900 ≤ n) : Thomson.spacing n ≤ 1 / 10 := by
  have nn : (1900 : ℝ) ≤ n := by exact_mod_cast large
  have np : (0 : ℝ) < n := by linarith
  have rad : 0 < √(n : ℝ) := by positivity
  have rt : (17 : ℝ) / 10 ≤ √3 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  have size : 8 * π / √3 ≤ 19 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < √3)]
    linarith [pi_le_four]
  unfold Thomson.spacing Thomson.h
  rw [← div_eq_mul_inv, div_le_iff₀ rad, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt np.le]
  linarith

/-- The closed-ball assertion for an unmarked cycle follows with no
additional angular or projection hypothesis. -/
theorem CycleAt.hexagon_of_feasible {n : ℕ} {x : Config n} {η : ℝ}
    {mesh : Fin n → List (Fin n)} {i : Fin n} {y : Fin 6 → Fin n}
    {pairs : List (Fin n × Fin n)}
    (cycle : CycleAt x η mesh i y) (feas : Feasible x) (large : 1900 ≤ n)
    (tol : η ≤ 1 / 1000) (listed : ListsShort x pairs)
    (clear : ∀ p ∈ pairs, i ∉ pairMark mesh p) :
    Hexagon x η i :=
  cycle.hexagon (by linarith)
    (angularComparison_of_feasible feas (spacing_small large) tol) listed clear

/-- The complete finite upper count from explicit mesh and budget data. -/
theorem MeshData.bound_of_feasible {n D : ℕ} {x : Config n} {η S P τ : ℝ}
    (data : MeshData x η D S P τ) (feas : Feasible x) (large : 1900 ≤ n)
    (tol : η ≤ 1 / 1000) :
    (exceptions (Hexagon x η) : ℝ) ≤ rate D S P (τ ^ 2) * Real.sqrt (n : ℝ) :=
  data.bound (angularComparison_of_feasible feas (spacing_small large) tol) (by linarith)

end Thomson.Marking
