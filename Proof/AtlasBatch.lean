module

public import AtlasCuts

@[expose] public section

/-!
# Concrete arc networks and finite disjoint unions of index sets

The geometric images may intersect. Each arc of a batch is given on
[0,b] and has speed at most four before the sphere is scaled.
-/
noncomputable section
namespace Thomson.Competitor.Network
open Set Real

variable {n : ℕ} {ι : Type} [Fintype ι] {b : ℝ}

structure Batch (ι : Type) (b : ℝ) where
  pos : 0 ≤ b
  path : ι → ℝ → Center
  speed : ∀ i, ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 b, dist (path i t) (path i s) ≤ 4*|t-s|

namespace Batch
variable (B : Batch ι b) (hn : 0 < n)

private theorem parameter (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc 0 (4*radius n*b)) : t/(4*radius n) ∈ Icc 0 b := by
  have hr := radius_pos hn
  exact ⟨div_nonneg ht.1 (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm b]; exact ht.2)⟩

def network : Network n where
  count := Fintype.card ι
  len _ := 4*radius n*b
  path i t := B.path ((Fintype.equivFin ι).symm i) (t/(4*radius n))
  nonneg _ := mul_nonneg (mul_pos (by norm_num) (radius_pos hn)).le B.pos
  speed i t ht s hs := by
    have hr := radius_pos hn
    refine (mul_le_mul_of_nonneg_left
      (B.speed ((Fintype.equivFin ι).symm i) _ (parameter hn ht) _ (parameter hn hs))
      hr.le).trans_eq ?_
    rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*radius n)]
    field_simp

theorem length :
    ∑ i, (B.network hn).len i = Fintype.card ι * (4*radius n*b) := by
  change ∑ _i : Fin (Fintype.card ι), 4*radius n*b = _
  simp

theorem contains (i : ι) (t : ℝ) (ht : t ∈ Icc 0 b) :
    B.path i t ∈ (B.network hn).near 0 := by
  have hr := radius_pos hn
  refine ⟨Fintype.equivFin ι i,4*radius n*t,⟨mul_nonneg (by positivity) ht.1,
    mul_le_mul_of_nonneg_left ht.2 (by positivity)⟩,?_⟩
  change radius n * dist (B.path ((Fintype.equivFin ι).symm (Fintype.equivFin ι i))
    (4*radius n*t/(4*radius n))) (B.path i t) ≤ 0
  rw [Equiv.symm_apply_apply,mul_div_cancel_left₀ _ (by positivity),dist_self,mul_zero]

end Batch

def combine {ι : Type} [Fintype ι] (a : ι → Network n) : Network n := by
  let J := Σ i : ι, Fin (a i).count
  let e := (Fintype.equivFin J).symm
  exact ⟨Fintype.card J,fun i => (a (e i).1).len (e i).2,
    fun i => (a (e i).1).path (e i).2,fun i => (a (e i).1).nonneg (e i).2,
    fun i => (a (e i).1).speed (e i).2⟩

theorem combine_count (a : ι → Network n) :
    ((combine a).count:ℝ) = ∑ i, ((a i).count:ℝ) := by
  change (Fintype.card (Σ i : ι, Fin (a i).count):ℝ) = _
  simp [Fintype.card_sigma]

theorem combine_length (a : ι → Network n) :
    ∑ j, (combine a).len j = ∑ i, ∑ j, (a i).len j := by
  let J := Σ i : ι, Fin (a i).count
  let f (j : J) := (a j.1).len j.2
  refine ((Fintype.equivFin J).symm.sum_comp f).trans ?_
  exact Fintype.sum_sigma f

theorem combine_near (a : ι → Network n) (i : ι) {r : ℝ} :
    (a i).near r ⊆ (combine a).near r := by
  rintro z ⟨j,t,ht,hz⟩
  let J := Σ i : ι, Fin (a i).count
  let e := Fintype.equivFin J
  let m : J := ⟨i,j⟩
  refine ⟨e m,t,?_,?_⟩
  · change t ∈ Icc 0 ((a (e.symm (e m)).1).len (e.symm (e m)).2)
    rw [Equiv.symm_apply_apply]
    exact ht
  · change radius n * dist ((a (e.symm (e m)).1).path (e.symm (e m)).2 t) z ≤ r
    rw [Equiv.symm_apply_apply]
    exact hz

def pair (a b : Network n) := combine (fun v : Bool => if v then a else b)

theorem pair_count (a b : Network n) :
    ((pair a b).count:ℝ) = a.count + (b.count:ℝ) := by
  simp [pair,combine_count]

theorem pair_length (a b : Network n) :
    ∑ j, (pair a b).len j = (∑ i, a.len i) + ∑ j, b.len j := by
  rw [pair,combine_length]
  simp

theorem pair_left (a b : Network n) {r : ℝ} : a.near r ⊆ (pair a b).near r :=
  combine_near (fun v : Bool => if v then a else b) true

theorem pair_right (a b : Network n) {r : ℝ} : b.near r ⊆ (pair a b).near r :=
  combine_near (fun v : Bool => if v then a else b) false

end Thomson.Competitor.Network
