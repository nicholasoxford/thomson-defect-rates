module

public import AtlasGlobeMesh

@[expose] public section

/-!
# A finite rectangular cover in each of two cylinder frames

Both frames use [0,8] × [-3/4,3/4]. The portion beyond 2π is
discarded for labels but its cuts may be retained. The longitude
branch at zero and the frame-change circles are already root edges.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe
open Real Set

abbrev Part (m : ℕ) := Bool × Fin (16*m+16) × Fin (3*m+3)

variable {m n : ℕ} {p : Grid}

def root (a : Part m) : DyadicSquare :=
  ⟨a.2.1.val*spacing m+spacing m/2,
    -3/4+a.2.2.val*spacing m+spacing m/2,spacing m,0,spacing_pos m⟩

theorem full_x (m : ℕ) : ((16*m+16:ℕ):ℝ)*spacing m = 8 := by
  push_cast
  rw [spacing]
  field_simp
  ring

theorem full_y (m : ℕ) : ((3*m+3:ℕ):ℝ)*spacing m = 3/2 := by
  push_cast
  rw [spacing]
  field_simp

theorem root_bounds (a : Part m) :
    (0 ≤ (root a).x-spacing m/2 ∧ (root a).x+spacing m/2 ≤ 8) ∧
    (-3/4 ≤ (root a).y-spacing m/2 ∧ (root a).y+spacing m/2 ≤ 3/4) := by
  have x : (a.2.1.val:ℝ)+1 ≤ ((16*m+16:ℕ):ℝ) := by exact_mod_cast a.2.1.isLt
  have y : (a.2.2.val:ℝ)+1 ≤ ((3*m+3:ℕ):ℝ) := by exact_mod_cast a.2.2.isLt
  have hs := (spacing_pos m).le
  simp only [root]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [mul_nonneg (Nat.cast_nonneg a.2.1.val) hs]
  · linarith only [mul_le_mul_of_nonneg_right x hs,full_x m]
  · linarith only [mul_nonneg (Nat.cast_nonneg a.2.2.val) hs]
  · linarith only [mul_le_mul_of_nonneg_right y hs,full_y m]

theorem regular (a : Part m) : (root a).Regular := by
  constructor
  · rw [←le_sub_iff_add_le,abs_le]
    change -(_ - spacing m/2) ≤ _ ∧ _ ≤ _ - spacing m/2
    constructor <;> linarith only [(root_bounds a).2]
  · change |(0:ℝ)| + spacing m/2 ≤ 1/4
    rw [abs_zero]
    linarith only [spacing_small m]

theorem in_rect {a : Part m} (h : p ∈ (root a).box) :
    p.1 ∈ Icc 0 (8:ℝ) ∧ |p.2| ≤ 3/4 := by
  have u : |p.1-(root a).x| ≤ spacing m/2 := h.1
  have v : |p.2-(root a).y| ≤ spacing m/2 := h.2
  rw [mem_Icc,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [abs_le.mp u,abs_le.mp v,root_bounds a]

private theorem interval_pick (N : ℕ) (pos : 0 < N) {s x : ℝ}
    (hs : 0 < s) (lo : 0 ≤ x) (hi : x ≤ N*s) :
    ∃ i : Fin N, i.val*s ≤ x ∧ x ≤ (i.val+1)*s := by
  by_cases last : x = N*s
  · let i : Fin N := ⟨N-1,by omega⟩
    have eq : (i.val:ℝ)+1 = N := by exact_mod_cast (show i.val+1 = N by unfold i; simp; omega)
    exact ⟨i,by linarith only [mul_le_mul_of_nonneg_right (le_of_eq eq) hs.le,hs,last],
      by rw [eq,last]⟩
  have lt := (div_lt_iff₀ hs).mpr (lt_of_le_of_ne hi last)
  have ii : ⌊x/s⌋₊ < N := (Nat.floor_lt (by positivity : 0 ≤ x/s)).mpr lt
  exact ⟨⟨⌊x/s⌋₊,ii⟩,(le_div_iff₀ hs).mp (Nat.floor_le (by positivity)),
    ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (x/s))).le⟩

theorem cover (m : ℕ) (v : Bool) (hx : p.1 ∈ Icc 0 (8:ℝ)) (hy : |p.2| ≤ 3/4) :
    ∃ a : Part m, a.1 = v ∧ p ∈ (root a).box := by
  obtain ⟨i,l,u⟩ := interval_pick (16*m+16) (by omega) (spacing_pos m)
    hx.1 (hx.2.trans_eq (full_x m).symm)
  obtain ⟨j,r,t⟩ := interval_pick (3*m+3) (by omega) (x := p.2+3/4) (spacing_pos m)
    (by linarith only [abs_le.mp hy]) (by rw [full_y]; linarith only [abs_le.mp hy])
  refine ⟨(v,i,j),rfl,?_⟩
  change |p.1-(i.val*spacing m+spacing m/2)| ≤ spacing m/2 ∧
    |p.2-(-3/4+j.val*spacing m+spacing m/2)| ≤ spacing m/2
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [l,u,r,t]

namespace Mesh
variable (g : Mesh m n)

def grid (a : Part m) := g.levelAt (root a) (regular a) rfl

end Mesh
end Thomson.Competitor.Cylinder.Globe
