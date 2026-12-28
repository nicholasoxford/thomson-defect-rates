module

public import Init

@[expose] public section

/-!
# Finite counting for the local hexagon criterion

Pages 26–27 of Thomson-square-root.tex. Geometric and packing inputs are
explicit hypotheses. No independence, disjointness, or choice of a tie-breaking
rule for the six neighbors is assumed. See Marking.md for the correspondence.
-/

namespace Thomson.Marking

variable {V E : Type}

/-- The sites in each count occur only once. The covering list may repeat them. -/
theorem countCovered {sites marks : List V} {fails : V → Bool}
    (unique : sites.Nodup)
    (cover : ∀ x ∈ sites, fails x = true → x ∈ marks) :
    (sites.filter fails).length ≤ marks.length := by
  apply List.Nodup.length_le_of_subset (unique.sublist List.filter_sublist)
  intro x hx
  obtain ⟨member, failed⟩ := List.mem_filter.mp hx
  exact cover x member failed

theorem countMarks (events : List E) (mark : E → List V) (cap : Nat)
    (capacity : ∀ e ∈ events, (mark e).length ≤ cap) :
    (events.flatMap mark).length ≤ cap * events.length := by
  induction events with
  | nil => simp
  | cons e es ih =>
    have head := capacity e (List.mem_cons.mpr (.inl rfl))
    have tail := ih (fun i hi => capacity i (List.mem_cons.mpr (.inr hi)))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add tail head

/-- Only a passing site needs to contribute to its chosen neighbor's
reverse list. The packing hypothesis is needed only at failing sites. -/
def incoming [DecidableEq V] (sites : List V) (radialFail : V → Bool)
    (chosen : V → List V) (y : V) : List V :=
  sites.filter fun x => (!radialFail x) && decide (y ∈ chosen x)

def irregular (mesh : V → List V) (x : V) : Bool :=
  decide ((mesh x).length ≠ 6)

/-- Lower bound in the form m ≤ (R + 1) K. Chosen neighbors may be asymmetric. -/
theorem radialLower [DecidableEq V] {sites : List V} {chosen mesh : V → List V}
    {radialFail : V → Bool} {R : Nat}
    (unique : sites.Nodup)
    (valid : ∀ x ∈ sites, radialFail x = false → ∀ y ∈ chosen x, y ∈ sites)
    (packing : ∀ y ∈ sites, radialFail y = true →
      (incoming sites radialFail chosen y).length ≤ R)
    (cleanDegree : ∀ x ∈ sites, radialFail x = false →
      (∀ y ∈ chosen x, radialFail y = false) → (mesh x).length = 6) :
    (sites.filter (irregular mesh)).length ≤ (R + 1) * (sites.filter radialFail).length := by
  let mark := fun y => y :: incoming sites radialFail chosen y
  have capacity : ∀ y ∈ sites.filter radialFail, (mark y).length ≤ R + 1 := by
    intro y hy
    obtain ⟨mem, fail⟩ := List.mem_filter.mp hy
    exact Nat.succ_le_succ (packing y mem fail)
  apply Nat.le_trans _ (countMarks _ mark _ capacity)
  apply countCovered unique
  intro x hx hxFail
  apply List.mem_flatMap.mpr
  cases h : radialFail x with
  | true => exact ⟨x, List.mem_filter.mpr ⟨hx, h⟩, List.mem_cons.mpr (.inl rfl)⟩
  | false =>
    apply Classical.byContradiction
    intro noMark
    have allPass : ∀ y ∈ chosen x, radialFail y = false := by
      intro y hy
      apply Bool.eq_false_iff.mpr
      intro hyFail
      apply noMark
      refine ⟨y, List.mem_filter.mpr ⟨valid x hx h y hy, hyFail⟩, List.mem_cons.mpr (.inr ?_)⟩
      exact List.mem_filter.mpr ⟨hx, by simp [h, hy]⟩
    exact (of_decide_eq_true hxFail : (mesh x).length ≠ 6) (cleanDegree x hx h allPass)

/-- The two endpoints of an edge and the opposite vertices in its two faces. -/
structure Edge (V : Type) where
  first : V
  second : V
  left : V
  right : V

def corners (e : Edge V) : List V := [e.first, e.second, e.left, e.right]

def pairMark (mesh : V → List V) (p : V × V) : List V :=
  (p.1 :: mesh p.1) ++ (p.2 :: mesh p.2)

/-- All sites unmarked by either rule satisfy the full test.
This is the geometric implication needed in the counting argument. -/
def PassesOffMarks (sites : List V) (mesh : V → List V) (edges : List (Edge V))
    (bad : Edge V → Bool) (shortPairs : List (V × V)) (hexFail : V → Bool) : Prop :=
  ∀ x ∈ sites,
    (∀ e ∈ edges, bad e = true → x ∉ corners e) →
    (∀ p ∈ shortPairs, x ∉ pairMark mesh p) → hexFail x = false

/-- Each bad edge costs at most four marks. Each short pair costs at most
two closed stars, even when they overlap other marks or one another. -/
theorem hexUpper {sites : List V} {mesh : V → List V} {edges : List (Edge V)}
    {bad : Edge V → Bool} {shortPairs : List (V × V)} {hexFail : V → Bool} {D : Nat}
    (unique : sites.Nodup)
    (degree : ∀ p ∈ shortPairs, (mesh p.1).length ≤ D ∧ (mesh p.2).length ≤ D)
    (localPass : PassesOffMarks sites mesh edges bad shortPairs hexFail) :
    (sites.filter hexFail).length ≤
      4 * (edges.filter bad).length + 2 * (D + 1) * shortPairs.length := by
  let marks := (edges.filter bad).flatMap corners ++ shortPairs.flatMap (pairMark mesh)
  have covered : ∀ x ∈ sites, hexFail x = true → x ∈ marks := by
    intro x hx fail
    apply Classical.byContradiction
    intro noMark
    have edgeClear : ∀ e ∈ edges, bad e = true → x ∉ corners e := by
      intro e he hb hit
      exact noMark (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
        ⟨e, List.mem_filter.mpr ⟨he, hb⟩, hit⟩)))
    have pairClear : ∀ p ∈ shortPairs, x ∉ pairMark mesh p := by
      intro p hp hit
      exact noMark (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p, hp, hit⟩)))
    exact Bool.eq_false_iff.mp (localPass x hx edgeClear pairClear) fail
  apply Nat.le_trans (countCovered unique covered)
  unfold marks
  rw [List.length_append]
  apply Nat.add_le_add
  · exact countMarks _ corners 4 (fun _ _ => Nat.le_refl 4)
  · apply countMarks
    intro p hp
    obtain ⟨h₁, h₂⟩ := degree p hp
    simp only [pairMark, List.length_append, List.length_cons]
    omega

/-! ## From a per-edge threshold to a total budget

We need only ordered addition. Writing the laws explicitly lets the result
apply to real costs once specialized, while keeping the checker independent
of a particular construction of the real numbers.
-/

variable {A : Type} [Zero A] [Add A] [LE A]

structure OrderLaws (A : Type) [Zero A] [Add A] [LE A] : Prop where
  refl (x : A) : x ≤ x
  trans {x y z : A} : x ≤ y → y ≤ z → x ≤ z
  zeroAdd (x : A) : 0 + x = x
  assoc (x y z : A) : (x + y) + z = x + (y + z)
  addMono {w x y z : A} : w ≤ x → y ≤ z → w + y ≤ x + z

def many (t : A) : Nat → A
  | 0 => 0
  | n + 1 => t + many t n

def total (cost : E → A) : List E → A
  | [] => 0
  | e :: es => cost e + total cost es

theorem manyAdd (laws : OrderLaws A) (t : A) (m n : Nat) :
    many t (m + n) = many t m + many t n := by
  induction m with
  | zero => rw [Nat.zero_add, many, laws.zeroAdd]
  | succ m ih =>
    rw [Nat.succ_add, many, ih]
    exact (laws.assoc _ _ _).symm

theorem manyMono (laws : OrderLaws A) {t : A} (ht : 0 ≤ t)
    {m n : Nat} (h : m ≤ n) : many t m ≤ many t n := by
  induction h with
  | refl => exact laws.refl _
  | step h ih =>
    apply laws.trans ih
    rw [many]
    exact (laws.zeroAdd _ ▸ laws.addMono ht (laws.refl _) : many t _ ≤ t + many t _)

theorem manyMul (laws : OrderLaws A) (t : A) (m n : Nat) :
    many t (m * n) = many (many t n) m := by
  induction m with
  | zero => rw [Nat.zero_mul, many, many]
  | succ m ih => rw [Nat.succ_mul, Nat.add_comm, manyAdd laws, ih, many]

theorem manyMonoCost (laws : OrderLaws A) {x y : A} (h : x ≤ y) (n : Nat) :
    many x n ≤ many y n := by
  induction n with
  | zero => exact laws.refl _
  | succ n ih => exact laws.addMono h ih

/-- An edge contributes to the filtered count only when it pays at least t.
All other edges must have nonnegative cost. -/
theorem thresholdCount (laws : OrderLaws A) {edges : List E} {bad : E → Bool}
    {cost : E → A} {t : A}
    (nonneg : ∀ e ∈ edges, 0 ≤ cost e)
    (pays : ∀ e ∈ edges, bad e = true → t ≤ cost e) :
    many t (edges.filter bad).length ≤ total cost edges := by
  induction edges with
  | nil => exact laws.refl _
  | cons e es ih =>
    have tail := ih (fun i hi => nonneg i (List.mem_cons.mpr (.inr hi)))
      (fun i hi => pays i (List.mem_cons.mpr (.inr hi)))
    have head : e ∈ e :: es := List.mem_cons.mpr (.inl rfl)
    rw [total]
    by_cases h : bad e = true
    · rw [List.filter_cons_of_pos h, List.length_cons, many]
      exact laws.addMono (pays e head h) tail
    · rw [List.filter_cons_of_neg h, ← laws.zeroAdd (many t _)]
      exact laws.addMono (nonneg e head) tail

/-- t Kη ≤ 4 S + 2 (D + 1) P t, with P the number of short pairs,
and S the sum of the edge costs. This form does not require division. -/
theorem weightedHexUpper (laws : OrderLaws A) {sites : List V} {mesh : V → List V}
    {edges : List (Edge V)} {bad : Edge V → Bool} {shortPairs : List (V × V)}
    {hexFail : V → Bool} {D : Nat} {cost : Edge V → A} {t : A}
    (unique : sites.Nodup)
    (degree : ∀ p ∈ shortPairs, (mesh p.1).length ≤ D ∧ (mesh p.2).length ≤ D)
    (localPass : PassesOffMarks sites mesh edges bad shortPairs hexFail)
    (ht : 0 ≤ t)
    (nonneg : ∀ e ∈ edges, 0 ≤ cost e)
    (pays : ∀ e ∈ edges, bad e = true → t ≤ cost e) :
    many t (sites.filter hexFail).length ≤
      many (total cost edges) 4 + many t (2 * (D + 1) * shortPairs.length) := by
  apply laws.trans (manyMono laws ht (hexUpper unique degree localPass))
  rw [manyAdd laws, manyMul laws t 4]
  exact laws.addMono (manyMonoCost laws (thresholdCount laws nonneg pays) 4) (laws.refl _)

/-- Explicit constant for one tolerance. The bad-edge bound may depend on it. -/
def upperConstant (D cB cP : Nat) :=
  (4 + 2 * (D + 1)) * (4 + 2 * (D + 1)) * max cB cP

/-- Finite version of the square-root upper bound. Take n = sites.length.
Uniformity along a family requires D, cB and cP independent of n. -/
theorem hexUpperSquare {sites : List V} {mesh : V → List V} {edges : List (Edge V)}
    {bad : Edge V → Bool} {shortPairs : List (V × V)} {hexFail : V → Bool}
    {D n cB cP : Nat}
    (unique : sites.Nodup)
    (degree : ∀ p ∈ shortPairs, (mesh p.1).length ≤ D ∧ (mesh p.2).length ≤ D)
    (localPass : PassesOffMarks sites mesh edges bad shortPairs hexFail)
    (badBound : (edges.filter bad).length * (edges.filter bad).length ≤ cB * n)
    (pairBound : shortPairs.length * shortPairs.length ≤ cP * n) :
    (sites.filter hexFail).length * (sites.filter hexFail).length ≤
      upperConstant D cB cP * n := by
  let B := (edges.filter bad).length
  let P := shortPairs.length
  let M := max B P
  let L := 4 + 2 * (D + 1)
  have hM : M * M ≤ max cB cP * n := by
    unfold M
    rcases Nat.le_total B P with h | h
    · rw [Nat.max_eq_right h]
      exact Nat.le_trans pairBound (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    · rw [Nat.max_eq_left h]
      exact Nat.le_trans badBound (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  have hK : (sites.filter hexFail).length ≤ L * M := by
    apply Nat.le_trans (hexUpper unique degree localPass)
    unfold L
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left B P))
      (Nat.mul_le_mul_left _ (Nat.le_max_right B P))
  apply Nat.le_trans (Nat.mul_le_mul hK hK)
  rw [Nat.mul_mul_mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hM) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)

/-! ## The strict distance gap on page 27

Lengths are in units of σ. The proof is over a linearly ordered commutative
ring. All numerical margins are rational and denominators are cleared.
-/
section Gap

open Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- For q = 3/a, the equation 8 π q² = 9 √3 and coarse bounds on π and √3
suffice to put q above 3/4. -/
theorem cutoffLower {q pi root : R} (hq : 0 ≤ q) (hpi : 7*pi ≤ 22) (hs : 17 ≤ 10*root)
    (h : 8*pi*(q*q) = 9*root) : 3 ≤ 4*q := by
  have p := OrderedRing.mul_nonneg (show 0 ≤ 22-7*pi by grind) (OrderedRing.mul_nonneg hq hq)
  apply Classical.byContradiction
  intro lo
  have u := OrderedRing.mul_nonneg (show 0 ≤ 3-4*q by grind) (show 0 ≤ 4*q+3 by grind)
  grind

/-- A squared-distance upper bound permits an additive 1/20 error and
weakens √3 to 17/10. The factor (4r - 3)(11 - 10r) controls the interior. -/
theorem distanceGap {r d q : R} (hq : 3 ≤ 4*q) (lo : q ≤ r) (hi : 10*r ≤ 11)
    (quad : 20*(d*d) + 34*r ≤ 20*(r*r) + 21) : d < q := by
  have p := OrderedRing.mul_nonneg (show 0 ≤ 4*r-3 by grind) (show 0 ≤ 11-10*r by grind)
  apply Classical.byContradiction
  intro h
  have u := OrderedRing.mul_nonneg (show 0 ≤ 4*d-3 by grind) (show 0 ≤ 4*d+3 by grind)
  grind

/-- Two geometric inputs at the center x.
* If x passes the edge checks yet fails the hexagon test, there must be
  a further point y within 1.1 σ.
* When y is at least q σ away, angular control gives a neighbor z with
  the indicated upper bound on its squared distance to y.
The short-pair marks then rule out both possibilities for y. -/
theorem passesOffMarksOfGap {sites : List V} {mesh : V → List V}
    {edges : List (Edge V)} {bad : Edge V → Bool} {shortPairs : List (V × V)}
    {hexFail : V → Bool} {dist : V → V → R} {q : R}
    (hq : 3 ≤ 4*q)
    (adjacency : ∀ x ∈ sites, ∀ z ∈ mesh x, z ∈ sites ∧ x ∈ mesh z)
    (listed : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → dist x y < q →
      (x, y) ∈ shortPairs ∨ (y, x) ∈ shortPairs)
    (intruder : ∀ x ∈ sites, (∀ e ∈ edges, bad e = true → x ∉ corners e) →
      hexFail x = true → ∃ y ∈ sites, x ≠ y ∧ y ∉ mesh x ∧ 10 * dist x y ≤ 11)
    (chord : ∀ x ∈ sites, (∀ e ∈ edges, bad e = true → x ∉ corners e) →
      ∀ y ∈ sites, x ≠ y → y ∉ mesh x → q ≤ dist x y → 10 * dist x y ≤ 11 →
      ∃ z ∈ mesh x, 20*(dist z y * dist z y) + 34*dist x y ≤
        20*(dist x y * dist x y) + 21) :
    PassesOffMarks sites mesh edges bad shortPairs hexFail := by
  intro x hx clear noPair
  apply Bool.eq_false_iff.mpr
  intro fail
  obtain ⟨y, hy, hxy, outside, hi⟩ := intruder x hx clear fail
  have lo : q ≤ dist x y := by
    apply Classical.byContradiction
    intro h
    have close : dist x y < q := by grind
    rcases listed x hx y hy hxy close with h₁ | h₂
    · exact noPair (x,y) h₁ (List.mem_append.mpr (.inl (List.mem_cons.mpr (.inl rfl))))
    · exact noPair (y,x) h₂ (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  obtain ⟨z, hz, quad⟩ := chord x hx clear y hy hxy outside lo hi
  obtain ⟨hzSite, hzx⟩ := adjacency x hx z hz
  have hzy : z ≠ y := fun he => outside (he ▸ hz)
  have close := distanceGap hq lo hi quad
  rcases listed z hzSite y hy hzy close with h₁ | h₂
  · exact noPair (z,y) h₁ (List.mem_append.mpr (.inl (List.mem_cons.mpr (.inr hzx))))
  · exact noPair (y,z) h₂ (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hzx))))

end Gap

end Thomson.Marking
