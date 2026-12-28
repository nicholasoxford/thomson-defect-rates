module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compatible orientations on a dyadic cylinder grid

Children are selected by the two bits of a quadrant. A horizontal shift
of the center contributes the parent's height times that shift to the
child's angle. At every descendant the difference from the ancestor's
affine angle is quadratic in the ancestor's side length. This stays true
on the whole common edge and a collar as wide as the smaller leaf.
-/
noncomputable section
namespace Thomson.Competitor

structure DyadicSquare where
  x : ℝ
  y : ℝ
  side : ℝ
  angle : ℝ
  pos : 0 < side

namespace DyadicSquare

abbrev Path := List (Bool × Bool)

def offset (t : ℝ) (b : Bool) : ℝ := if b then t/4 else -(t/4)

theorem abs_offset {t : ℝ} (ht : 0 < t) (b : Bool) : |offset t b| = t/4 := by
  unfold offset
  split <;> simp [abs_of_pos (show 0 < t/4 by linarith)]

variable (a : DyadicSquare)

def child (q : Bool × Bool) : DyadicSquare where
  x := a.x + offset a.side q.1
  y := a.y + offset a.side q.2
  side := a.side/2
  angle := a.angle + a.y * offset a.side q.1
  pos := half_pos a.pos

def leaf (r : DyadicSquare) : Path → DyadicSquare
  | [] => r
  | q :: p => leaf (r.child q) p

theorem leaf_append (p q : Path) : a.leaf (p ++ q) = (a.leaf p).leaf q := by
  induction p generalizing a with
  | nil => rfl
  | cons i p ih => exact ih (a.child i)

theorem leaf_side (p : Path) : (a.leaf p).side = a.side / 2^p.length := by
  induction p generalizing a with
  | nil => simp [leaf]
  | cons q p ih =>
    rw [leaf, ih, List.length_cons, pow_succ', ← div_div]
    rfl

theorem child_x (q : Bool × Bool) : |(a.child q).x - a.x| = a.side/4 := by
  rw [child, add_sub_cancel_left, abs_offset a.pos]

theorem child_y (q : Bool × Bool) : |(a.child q).y - a.y| = a.side/4 := by
  rw [child, add_sub_cancel_left, abs_offset a.pos]

theorem fits (p : Path) :
    |(a.leaf p).x - a.x| ≤ (a.side - (a.leaf p).side)/2 ∧
    |(a.leaf p).y - a.y| ≤ (a.side - (a.leaf p).side)/2 := by
  induction p generalizing a with
  | nil => simp [leaf]
  | cons q p ih =>
    rw [leaf]
    obtain ⟨hx,hy⟩ := ih (a.child q)
    have half : (a.child q).side = a.side/2 := rfl
    constructor
    · refine (abs_sub_le _ (a.child q).x _).trans ?_
      linarith only [hx, a.child_x q, half]
    · refine (abs_sub_le _ (a.child q).y _).trans ?_
      linarith only [hy, a.child_y q, half]

theorem side_le (p : Path) : (a.leaf p).side ≤ a.side := by
  linarith only [(a.fits p).1, abs_nonneg ((a.leaf p).x - a.x)]

/-- Initializing the angle at zero keeps all angles small in a grid contained
in the cylinder's height interval. -/
theorem angle_size (p : Path) (h : |a.y| + a.side/2 ≤ 1) :
    |(a.leaf p).angle - a.angle| ≤ (a.side - (a.leaf p).side)/2 := by
  induction p generalizing a with
  | nil => simp [leaf]
  | cons q p ih =>
    have half : (a.child q).side = a.side/2 := rfl
    have sub : |(a.child q).y| + (a.child q).side/2 ≤ 1 := by
      have tri := abs_add_le ((a.child q).y - a.y) a.y
      rw [sub_add_cancel, a.child_y q] at tri
      linarith only [tri, h, half]
    have step : |(a.child q).angle - a.angle| ≤ a.side / 4 := by
      change |a.angle + a.y * offset a.side q.1 - a.angle| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_offset a.pos]
      exact mul_le_of_le_one_left (by linarith [a.pos]) (by linarith [a.pos])
    rw [leaf]
    refine (abs_sub_le _ (a.child q).angle _).trans ?_
    linarith only [ih (a.child q) sub, step, half]

def affine (u : ℝ) := a.angle + a.y*(u-a.x)

theorem child_affine (q : Bool × Bool) (u : ℝ) :
    (a.child q).affine u - a.affine u =
      ((a.child q).y - a.y)*(u - (a.child q).x) := by
  unfold affine child
  dsimp
  ring

/-- Sharper than the collar estimate at the center. The change in the slope
is charged only to the remaining horizontal displacement. -/
theorem center_error (p : Path) :
    |(a.leaf p).angle - a.affine (a.leaf p).x| ≤
      (a.side - (a.leaf p).side)^2/8 := by
  induction p generalizing a with
  | nil => simp [leaf, affine]
  | cons q p ih =>
    rw [leaf]
    let b := a.child q
    have half : b.side = a.side/2 := rfl
    have diff : |b.affine (b.leaf p).x - a.affine (b.leaf p).x| ≤
        a.side/4 * ((b.side - (b.leaf p).side)/2) := by
      rw [a.child_affine q, abs_mul, a.child_y]
      exact mul_le_mul_of_nonneg_left (b.fits p).1 (by linarith [a.pos])
    refine (abs_sub_le _ (b.affine (b.leaf p).x) _).trans
      ((add_le_add (ih b) diff).trans ?_)
    rw [half]
    linarith only [sq_nonneg a.side]

theorem affine_error (p : Path) (u : ℝ) :
    |(a.leaf p).affine u - a.affine u| ≤
      (a.side - (a.leaf p).side)^2/8 + (a.side - (a.leaf p).side)/2 * |u - (a.leaf p).x| := by
  have eq : (a.leaf p).affine u - a.affine u =
      ((a.leaf p).angle - a.affine (a.leaf p).x) +
        ((a.leaf p).y - a.y)*(u - (a.leaf p).x) := by unfold affine; ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add (a.center_error p) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (a.fits p).2 (abs_nonneg _)

theorem collar_error (p : Path) {u : ℝ} (near : |u - (a.leaf p).x| ≤ 3*(a.leaf p).side/2) :
    |(a.leaf p).affine u - a.affine u| ≤ a.side^2/4 := by
  refine (a.affine_error p u).trans ?_
  have bound := mul_le_mul_of_nonneg_left near
    (show 0 ≤ (a.side - (a.leaf p).side)/2 by linarith [a.side_le p])
  linarith only [bound, sq_nonneg (a.side - 2*(a.leaf p).side), sq_nonneg (a.leaf p).side]

/-- An arbitrary common ancestor suffices. The branch lengths may differ. -/
theorem mismatch (p q : Path) {u : ℝ}
    (hp : |u - (a.leaf p).x| ≤ 3*(a.leaf p).side/2)
    (hq : |u - (a.leaf q).x| ≤ 3*(a.leaf q).side/2) :
    |(a.leaf p).affine u - (a.leaf q).affine u| ≤ a.side^2/2 := by
  refine (abs_sub_le _ (a.affine u) _).trans ?_
  rw [abs_sub_comm (a.affine u)]
  linarith only [a.collar_error p hp, a.collar_error q hq]

def box : Set (ℝ × ℝ) :=
  {z | |z.1 - a.x| ≤ a.side/2 ∧ |z.2 - a.y| ≤ a.side/2}

/-- A point of the physical grid is in the collar of a common edge when
it lies in an axis-aligned square of radius w around a point of the edge.
The endpoints are included. -/
def SharedCollar (b : DyadicSquare) (w : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ v ∈ a.box ∩ b.box, |z.1 - v.1| ≤ w ∧ |z.2 - v.2| ≤ w

theorem shared_mismatch (p q : Path) {w : ℝ} {z : ℝ × ℝ}
    (hw : w ≤ min (a.leaf p).side (a.leaf q).side)
    (hz : (a.leaf p).SharedCollar (a.leaf q) w z) :
    |(a.leaf p).affine z.1 - (a.leaf q).affine z.1| ≤ a.side^2/2 := by
  obtain ⟨v,⟨hp,hq⟩,hx,_⟩ := hz
  apply a.mismatch
  · refine (abs_sub_le _ v.1 _).trans ?_
    linarith only [hp.1, hx, le_min_iff.mp hw |>.1]
  · refine (abs_sub_le _ v.1 _).trans ?_
    linarith only [hq.1, hx, le_min_iff.mp hw |>.2]

/-- At a prefix of depth k the mismatch decays as 4⁻ᵏ. -/
theorem prefix_mismatch (root p q : Path) {w : ℝ} {z : ℝ × ℝ}
    (hw : w ≤ min (a.leaf (root ++ p)).side (a.leaf (root ++ q)).side)
    (hz : (a.leaf (root ++ p)).SharedCollar (a.leaf (root ++ q)) w z) :
    |(a.leaf (root ++ p)).affine z.1 - (a.leaf (root ++ q)).affine z.1| ≤
      a.side^2 / (2 * 4^root.length) := by
  rw [a.leaf_append, a.leaf_append] at hw hz ⊢
  refine ((a.leaf root).shared_mismatch p q hw hz).trans_eq ?_
  rw [leaf_side, div_pow, ← pow_mul, Nat.mul_comm, pow_mul, div_div]
  norm_num [mul_comm]

/-- A level k in the seam network has width h·4^k when its common
ancestor has side 2⁻ᵏ. The estimate holds on any fixed multiple of
this width as soon as C times each leaf side is at most one. -/
theorem seam_mismatch (p q : Path) {h C : ℝ} {k : ℕ} {z : ℝ × ℝ}
    (level : a.side = 1/2^k) (hc : 0 ≤ C)
    (hp : h ≤ (a.leaf p).side^4) (hq : h ≤ (a.leaf q).side^4)
    (cp : C*(a.leaf p).side ≤ 1) (cq : C*(a.leaf q).side ≤ 1)
    (hz : (a.leaf p).SharedCollar (a.leaf q) (C*h*4^k) z) :
    |(a.leaf p).affine z.1 - (a.leaf q).affine z.1| ≤ 1 / (2 * 4^k) := by
  have sq : a.side^2 = 1 / 4^k := by
    rw [level, div_pow, one_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have width (s : Path) (hs : h ≤ (a.leaf s).side^4) (cs : C*(a.leaf s).side ≤ 1) :
      C*h*4^k ≤ (a.leaf s).side := by
    have pos := (a.leaf s).pos
    have hp4 : 0 < (4:ℝ)^k := pow_pos (by norm_num) _
    rw [← le_div_iff₀ hp4, ← mul_one_div, ← sq]
    calc
      _ ≤ C*(a.leaf s).side^4 := mul_le_mul_of_nonneg_left hs hc
      _ = C*(a.leaf s).side * (a.leaf s).side^3 := by ring
      _ ≤ (a.leaf s).side^3 := mul_le_of_le_one_left (pow_pos pos 3).le cs
      _ = (a.leaf s).side * (a.leaf s).side^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le (a.side_le s) 2) pos.le
  refine (a.shared_mismatch p q (le_min (width p hp cp) (width q hq cq)) hz).trans_eq ?_
  rw [sq,div_div,mul_comm ((4:ℝ)^k)]

end DyadicSquare
end Thomson.Competitor
