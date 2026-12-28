module

public import AtlasLeafDisk

@[expose] public section

/-!
# Counting the actual sides in a regularized dyadic level

At depth k the normal coordinate of a seam is fixed by one of 2^k
midlines, and the tangential coordinate by one fine grid interval.
This gives the required growth rate even when every seam is recorded
separately as a full leaf edge.
-/
noncomputable section
namespace Thomson.Competitor.DyadicSquare

theorem index_exists (a : DyadicSquare) (p : Path) (v : Bool) (n : ℕ)
    (len : p.length = n) :
    ∃ k : Fin (2^n), (a.leaf p).axis v - (a.leaf p).side/2 =
      a.axis v - a.side/2 + (k.val:ℝ)*(a.leaf p).side := by
  obtain ⟨k,hk⟩ := a.lower_index p v
  have upper : |(a.leaf p).axis v - a.axis v| ≤ (a.side - (a.leaf p).side)/2 := by
    cases v
    · exact (a.fits p).2
    · exact (a.fits p).1
  have full : (2:ℝ)^n * (a.leaf p).side = a.side := by
    rw [leaf_side,len,mul_div_cancel₀ _ (by positivity)]
  have small : (k:ℝ) < 2^n := by
    apply lt_of_mul_lt_mul_right _ (a.leaf p).pos.le
    linarith only [(abs_le.mp upper).2,hk,full,(a.leaf p).pos]
  exact ⟨⟨k,by exact_mod_cast small⟩,hk⟩

def index (a : DyadicSquare) (p : Path) (v : Bool) {n : ℕ}
    (len : p.length = n) := (a.index_exists p v n len).choose

theorem index_eq {a : DyadicSquare} {p q : Path} {v : Bool} {n : ℕ}
    {hp : p.length = n} {hq : q.length = n} (eq : a.index p v hp = a.index q v hq) :
    (a.leaf p).axis v = (a.leaf q).axis v := by
  have u := (a.index_exists p v n hp).choose_spec
  have r := (a.index_exists q v n hq).choose_spec
  unfold index at eq
  have same : (a.leaf p).side = (a.leaf q).side := by rw [leaf_side,leaf_side,hp,hq]
  rw [eq,same] at u
  linarith only [u,r]

theorem index_eq_axis {a : DyadicSquare} {p q : Path} {v u : Bool} {n : ℕ}
    {hp : p.length = n} {hq : q.length = n} (vu : v = u)
    (eq : a.index p v hp = a.index q u hq) :
    (a.leaf p).axis v = (a.leaf q).axis u := by
  subst u
  exact index_eq eq

end Thomson.Competitor.DyadicSquare

namespace Thomson.Competitor.Cylinder.DyadicLevel
open DyadicSquare

structure Wire (A : DyadicLevel) where
  i : A.Node
  j : A.Node
  v : Bool
  edge : A.Adj i j v

variable {A : DyadicLevel} {k : ℕ}

namespace Wire

theorem ext {a b : A.Wire} (eq : a.v = b.v)
    (norm : (A.tile a.i).axis a.v = (A.tile b.i).axis b.v)
    (along : (A.tile a.i).axis (!a.v) = (A.tile b.i).axis (!b.v)) : a = b := by
  rcases a with ⟨i,j,v,e⟩
  rcases b with ⟨u,z,w,f⟩
  change v = w at eq
  subst w
  have same : i = u := by
    apply Subtype.ext
    cases v
    · exact center_injective (a := A.root) (i.property.trans u.property.symm) along norm
    · exact center_injective (a := A.root) (i.property.trans u.property.symm) norm along
  subst u
  have equal := successor_unique e f
  subst z
  rfl

def code (a : A.Wire) : Bool × Fin (2^A.level) × Fin (2^A.level) :=
  (a.v,A.root.index a.i.val a.v a.i.property,A.root.index a.i.val (!a.v) a.i.property)

theorem injective : Function.Injective (code (A := A)) := by
  intro a b e
  simp only [code,Prod.mk.injEq] at e
  apply ext e.1
  · have x := e.2.1
    rw [e.1] at x ⊢
    exact index_eq x
  · have x := e.2.2
    rw [e.1] at x ⊢
    exact index_eq x

instance finite : Fintype A.Wire := Fintype.ofInjective code injective

theorem count (A : DyadicLevel) :
    (Fintype.card A.Wire : ℝ) ≤ 2*((2:ℝ)^A.level * 2^A.level) := by
  have h := Fintype.card_le_of_injective (code (A := A)) injective
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  exact_mod_cast h

def depth (a : A.Wire) := (fork a.edge).stem.length

theorem lt (a : A.Wire) : a.depth < A.level := depth_lt a.edge

abbrev At (A : DyadicLevel) (k : ℕ) := {a : A.Wire // a.depth = k}

def key (a : At A k) : Bool × Fin (2^k) × Fin (2^A.level) :=
  (a.val.v,A.root.index (fork a.val.edge).stem a.val.v a.property,
    A.root.index a.val.i.val (!a.val.v) a.val.i.property)

theorem key_injective : Function.Injective (key (A := A) (k := k)) := by
  intro a b e
  simp only [key,Prod.mk.injEq] at e
  apply Subtype.ext
  apply ext e.1
  · exact add_right_cancel ((midline a.val.edge).trans
      ((index_eq_axis e.1 e.2.1).trans (midline b.val.edge).symm))
  · have x := e.2.2
    rw [e.1] at x ⊢
    exact index_eq x

theorem level_count (A : DyadicLevel) (k : ℕ) :
    (Fintype.card (At A k) : ℝ) ≤ 2*((2:ℝ)^k * 2^A.level) := by
  have h := Fintype.card_le_of_injective (key (A := A) (k := k)) key_injective
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  exact_mod_cast h

end Wire
end Thomson.Competitor.Cylinder.DyadicLevel
