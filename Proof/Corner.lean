module

public import FineStar
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section

/-!
# Planar angles of consecutive clean star triangles

We compare chord angles with the tangent azimuth differences. The
normal components of the chords give a positive quadratic deficit
in every central angle. Each flat face has angle sum exactly π.
-/

noncomputable section
namespace Thomson.Corner
open Real FineStar
open LocalGap (proj chord_identity)

def flat (p q z : Point) : ℝ := EuclideanGeometry.angle q p z

theorem flat_comm (p q z : Point) : flat p q z = flat p z q :=
  EuclideanGeometry.angle_comm q p z

theorem flat_sum (p q z : Point) (h : p ≠ q) :
    flat p q z + flat q z p + flat z p q = π := by
  rw [flat_comm p q z, flat_comm q z p, flat_comm z p q]
  have eq := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z h.symm
  unfold flat
  linarith only [eq]

private theorem law (p q z : Point) :
    dist q z ^ 2 = dist p q ^ 2 + dist p z ^ 2 -
      2 * dist p q * dist p z * cos (flat p q z) := by
  have eq := EuclideanGeometry.law_cos q p z
  rw [dist_comm q p, dist_comm z p] at eq
  simp only [flat, sq]
  exact eq

variable {σ ε θ : ℝ} {p q z : Point}

private theorem scales {r : ℝ} (s : 0 < σ) (b : ε ≤ 1/50)
    (hr : |r - σ| ≤ ε*σ) :
    (1-ε)*σ ≤ r ∧ r ≤ (1+ε)*σ ∧ 0 < r := by
  obtain ⟨l, u⟩ := abs_le.mp hr
  have lo : (1-ε)*σ ≤ r := by linarith only [l]
  exact ⟨lo, by linarith only [u], (mul_pos (by linarith : 0 < 1-ε) s).trans_le lo⟩

/-- A quantitative lower bound for all planar angles in a triangle with
three approximately equal sides. -/
theorem flat_lower (s : 0 < σ) (ep : 0 ≤ ε) (b : ε ≤ 1/50)
    (qr : |dist p q - σ| ≤ ε*σ) (zr : |dist p z - σ| ≤ ε*σ)
    (rim : |dist q z - σ| ≤ ε*σ) :
    π/3 - 24*ε ≤ flat p q z := by
  rcases le_total (flat p q z) (π/3) with h | h
  · have defic := deficit (show 0 ≤ flat p q z from EuclideanGeometry.angle_nonneg q p z) h
    obtain ⟨lq, uq, pq⟩ := scales s b qr
    obtain ⟨lz, uz, pz⟩ := scales s b zr
    have lr := (scales s b rim).1
    have low : 0 ≤ (1-ε)*σ := mul_nonneg (by linarith) s.le
    have prod := mul_le_mul lq lz low pq.le
    have coeff : 2*(1+ε)^2 - (1-ε)^2 ≤ 2*(1-ε)^2*(1/2+6*ε) := by
      linarith only [mul_le_mul_of_nonneg_right b ep, pow_nonneg ep 3, ep]
    have cosine : cos (flat p q z) ≤ 1/2+6*ε := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*dist p q*dist p z by positivity)
      linarith only [law p q z, pow_le_pow_left₀ pq.le uq 2, pow_le_pow_left₀ pz.le uz 2,
        pow_le_pow_left₀ low lr 2, mul_le_mul_of_nonneg_right coeff (sq_nonneg σ),
        mul_le_mul_of_nonneg_right prod (by positivity : 0 ≤ 1/2+6*ε)]
    linarith only [cosine, defic]
  · linarith only [h, ep]

/-- An angle close to π/3 at every corner follows by summing three
one-sided bounds, avoiding inverse-trigonometric estimates near π. -/
theorem flat_close (s : 0 < σ) (ep : 0 ≤ ε) (b : ε ≤ 1/50)
    (qr : |dist p q - σ| ≤ ε*σ) (zr : |dist p z - σ| ≤ ε*σ)
    (rim : |dist q z - σ| ≤ ε*σ) :
    |flat p q z - π/3| ≤ 48*ε := by
  have qp := qr
  have zp := zr
  have zq := rim
  rw [dist_comm p q] at qp
  rw [dist_comm p z] at zp
  rw [dist_comm q z] at zq
  have total := flat_sum p q z (dist_pos.mp (scales s b qr).2.2)
  rw [abs_le]
  constructor
  · linarith only [flat_lower s ep b qr zr rim, ep]
  · linarith only [total, flat_lower s ep b rim qp zp, flat_lower s ep b zp zq qr]

variable {n : ℕ} {x : Config n} {i : Fin n} {η : ℝ} {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

/-- All three planar angle errors for a consecutive triangle, in cyclic order. -/
theorem close (c : Cycle x η i y φ) (tol : η ≤ 1/100000)
    (small : spacing n ≤ 1/100) (a : Fin 6) :
    |flat (x i) (x (y a)) (x (y (a+1))) - π/3| ≤ 10000*(η+spacing n^2) ∧
    |flat (x (y a)) (x (y (a+1))) (x i) - π/3| ≤ 10000*(η+spacing n^2) ∧
    |flat (x (y (a+1))) (x i) (x (y a)) - π/3| ≤ 10000*(η+spacing n^2) := by
  have pos := Marking.positive_spacing i
  have ep := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (c.star.radii a)) pos
  have nonneg : 0 ≤ 125*(η+spacing n^2) := by positivity
  have bound : 125*(η+spacing n^2) ≤ 1/50 := by
    linarith only [tol, pow_le_pow_left₀ pos.le small 2]
  have cost : 48*(125*(η+spacing n^2)) ≤ 10000*(η+spacing n^2) := by
    linarith only [nonneg]
  obtain ⟨pq, qz⟩ := c.all_edges a
  have pz := (c.all_edges (a+1)).1
  refine ⟨(flat_close pos nonneg bound pq pz qz).trans cost, ?_⟩
  have qp := pq
  rw [dist_comm (x i) (x (y a))] at qp
  rw [dist_comm (x i) (x (y (a+1)))] at pz
  refine ⟨(flat_close pos nonneg bound qz qp pz).trans cost, ?_⟩
  rw [dist_comm (x (y a))] at qz
  exact (flat_close pos nonneg bound pz qz pq).trans cost

/-- The chord projects with relative loss at most 3σ²/20, using the
exact quadratic identity for its tangent and normal components. -/
private theorem tangent (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (s : 0 < σ)
    (small : σ ≤ 1/100) (high : dist p q ≤ (101/100)*σ) :
    (1-3*σ^2/20) * dist p q ≤ ‖proj p q‖ := by
  have id := chord_identity hp hq hq
  rw [dist_self, real_inner_self_eq_norm_sq] at id
  have coeff : (1-3*σ^2/20)^2 ≤ 1 - dist p q ^ 2 / 4 := by
    linarith only [pow_le_pow_left₀ dist_nonneg high 2,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.le small 2) (sq_nonneg σ), sq_nonneg σ]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [id, mul_le_mul_of_nonneg_right coeff (sq_nonneg (dist p q))]

private theorem radial (s : 0 < σ) (tol : η ≤ 1/100000)
    (r : |dist p q - σ| ≤ η * σ) :
    (99/100)*σ ≤ dist p q ∧ dist p q ≤ (101/100)*σ ∧ 0 < dist p q := by
  obtain ⟨l,u,pos⟩ := scales s (show η ≤ 1/50 by linarith) r
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 99/100 ≤ 1-η) s.le).trans l,
    u.trans (mul_le_mul_of_nonneg_right (by linarith) s.le), pos⟩

/-- Lowering from tangent to chord angles saves at least σ²/100.
The proof first establishes this difference in the cosines, with
the opposite direction, then uses the unit Lipschitz constant. -/
theorem flat_gap (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (s : 0 < σ) (small : σ ≤ 1/100) (tol : η ≤ 1/100000)
    (qr : |dist p q - σ| ≤ η * σ) (zr : |dist p z - σ| ≤ η * σ)
    (low : 0 ≤ θ) (c0 : 0 ≤ cos θ) (ch : cos θ ≤ 3/5)
    (dot : inner ℝ (proj p q) (proj p z) = ‖proj p q‖ * ‖proj p z‖ * cos θ) :
    flat p q z + σ^2/100 ≤ θ := by
  obtain ⟨lq, uq, pq⟩ := radial s tol qr
  obtain ⟨lz, uz, pz⟩ := radial s tol zr
  have sig := pow_le_pow_left₀ s.le small 2
  have form : 0 ≤ 1-3*σ^2/20 := by linarith only [sig]
  have prod : (1-3*σ^2/10)*(dist p q*dist p z) ≤ ‖proj p q‖ * ‖proj p z‖ := by
    have eq := mul_le_mul (tangent hp hq s small uq) (tangent hp hz s small uz)
      (mul_nonneg form pz.le) (norm_nonneg _)
    linarith only [eq, mul_nonneg (pow_nonneg s.le 4) (mul_nonneg pq.le pz.le)]
  have innerLow : (cos θ - 9*σ^2/50) * (dist p q*dist p z) ≤
      inner ℝ (proj p q) (proj p z) := by
    rw [dot]
    linarith only [mul_le_mul_of_nonneg_right prod c0,
      mul_le_mul_of_nonneg_right ch (mul_nonneg (sq_nonneg σ) (mul_nonneg pq.le pz.le))]
  have normal := mul_le_mul_of_nonneg_right (mul_le_mul lq lz (by positivity) pq.le)
      (mul_nonneg pq.le pz.le)
  have step : cos θ + σ^2/100 ≤ cos (flat p q z) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*dist p q*dist p z by positivity)
    linarith only [innerLow, normal, law p q z, chord_identity hp hq hz,
      mul_nonneg (sq_nonneg σ) (mul_nonneg pq.le pz.le)]
  have le : flat p q z ≤ θ := by
    by_contra! lt
    have top : flat p q z ≤ π := EuclideanGeometry.angle_le_pi q p z
    linarith only [cos_lt_cos_of_nonneg_of_le_pi low top lt, step, sq_nonneg σ]
  have lip := abs_cos_sub_cos_le (flat p q z) θ
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at lip
  linarith only [(abs_le.mp lip).2, step]

/-- The central angle of every consecutive flat star triangle is
strictly smaller than its azimuth opening by a uniform quadratic amount. -/
theorem gap (c : Cycle x η i y φ) (unit : ∀ j, ‖x j‖ = 1)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100) (a : Fin 6) :
    flat (x i) (x (y a)) (x (y (a+1))) + spacing n ^ 2 / 100 ≤ turn φ a := by
  have pos := Marking.positive_spacing i
  have sig := pow_le_pow_left₀ pos.le small 2
  obtain ⟨l, u⟩ := c.turns a
  have abs : |turn φ a - π/3| ≤ 1/10 := by
    rw [abs_le]
    constructor <;> linarith only [tol, sig, l, u]
  have cs := (abs_cos_sub_cos_le _ _).trans abs
  rw [cos_pi_div_three, abs_le] at cs
  have lo : 0 ≤ turn φ a := by linarith only [l, sig, tol, two_le_pi]
  have dot := c.angles a (a+1)
  have same : cos (φ a - φ (a+1)) = cos (turn φ a) := by
    rw [← cos_neg, neg_sub, turn]
    split
    · rw [cos_add_two_pi]
    · rw [add_zero]
  rw [same] at dot
  exact flat_gap (unit _) (unit _) (unit _) pos small tol (c.star.radii a)
    (c.star.radii (a+1)) lo (by linarith only [cs.1]) (by linarith only [cs.2]) dot

/-- Summing at one unmarked vertex gives a flat curvature lower bound. -/
theorem star_gap (c : Cycle x η i y φ) (unit : ∀ j, ‖x j‖ = 1)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100) :
    (∑ a : Fin 6, flat (x i) (x (y a)) (x (y (a+1)))) + 6 * spacing n ^ 2 / 100 ≤ 2 * π := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => gap c unit tol small a)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, turn_sum] at h
  norm_num at h
  linarith only [h]

end Thomson.Corner
