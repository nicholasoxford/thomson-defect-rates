module

public import GeoDyadicCut

@[expose] public section

/-!
# Two families of smooth dyadic weights

The auxiliary weights used for averaging sum to one. The field weights used for
angular tensors sum to the base cutoff and vanish together near the marks. Both
systems have support margins, so terms outside the indicated active set vanish
as germs and may also be omitted from differentiated sums.
-/

noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct Set
open scoped RealInnerProductSpace

variable {d : Point → ℝ} {m : Bool} {z D : ℝ} {i k j : ℕ} {p : Center}

theorem rpos (hz : 0 < z) (i : ℕ) : 0 < radius z i := by
  unfold radius
  positivity

theorem rmono (hz : 0 < z) (hi : i ≤ j) : radius z i ≤ radius z j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) hz.le

theorem rsucc (z : ℝ) (i : ℕ) : radius z (i+1) = 2 * radius z i := by
  simp only [radius,pow_succ]
  ring

def gate (aux : Bool) (d : Point → ℝ) (z : ℝ) (i : ℕ) : Point → ℝ :=
  if aux = true ∧ i = 0 then fun _ => 1 else cut d (radius z i)

def weight (aux : Bool) (d : Point → ℝ) (z : ℝ) (j i : ℕ) : Point → ℝ :=
  if i = j then gate aux d z i else gate aux d z i - gate aux d z (i+1)

abbrev auxiliary := weight true
abbrev field := weight false

theorem weight_sum (m : Bool) (d : Point → ℝ) (z : ℝ) (j : ℕ) (x : Point) :
    (∑ i ∈ Finset.range (j+1), weight m d z j i x) = gate m d z 0 x := by
  rw [Finset.sum_range_succ]
  have e : (∑ i ∈ Finset.range j, weight m d z j i x) =
      gate m d z 0 x - gate m d z j x := by
    rw [← Finset.sum_range_sub' (fun i => gate m d z i x) j]
    apply Finset.sum_congr rfl
    intro i hi
    rw [weight,ite_eq_right (Finset.mem_range.mp hi).ne]
    rfl
  rw [e,weight,ite_eq_left rfl,sub_add_cancel]

theorem auxiliary_sum (d : Point → ℝ) (z : ℝ) (j : ℕ) (x : Point) :
    (∑ i ∈ Finset.range (j+1), auxiliary d z j i x) = 1 := by
  rw [auxiliary,weight_sum]
  simp [gate]

theorem field_sum (d : Point → ℝ) (z : ℝ) (j : ℕ) (x : Point) :
    (∑ i ∈ Finset.range (j+1), field d z j i x) = cut d z x := by
  rw [field,weight_sum]
  simp [gate,radius]

theorem gate_three (m : Bool) (hd : LipschitzWith 1 d) (hz : 0 < z)
    (i : ℕ) (p : Center) : ContDiffAt ℝ 3 (gate m d z i) p.val := by
  unfold gate
  split
  · exact contDiffAt_const
  · exact cut_three hd (rpos hz i) p

theorem weight_three (m : Bool) (hd : LipschitzWith 1 d) (hz : 0 < z)
    (j i : ℕ) (p : Center) : ContDiffAt ℝ 3 (weight m d z j i) p.val := by
  unfold weight
  split
  · exact gate_three m hd hz i p
  · exact (gate_three m hd hz i p).sub (gate_three m hd hz (i+1) p)

theorem gate_range (m : Bool) (d : Point → ℝ) (hz : 0 < z) (ht : radius z i ≤ 1)
    (p : Center) : gate m d z i p.val ∈ Icc (0:ℝ) 1 := by
  rw [gate]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact cut_range d (rpos hz _) ht p

theorem gate_off (hd : LipschitzWith 1 d) (hz : 0 < z)
    (hi : ¬(m = true ∧ i = 0)) (h : d p.val ≤ radius z i) :
    gate m d z i =ᶠ[𝓝 p.val] fun _ => 0 := by
  rw [gate,ite_eq_right hi]
  exact cut_off hd (rpos hz _) h

theorem gate_on (m : Bool) (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z i ≤ 1)
    (h : 2 * radius z i ≤ d p.val) : gate m d z i =ᶠ[𝓝 p.val] fun _ => 1 := by
  rw [gate]
  split
  · exact EventuallyEq.rfl
  · exact cut_on hd (rpos hz _) ht h

theorem weight_range (m : Bool) (hd : LipschitzWith 1 d) (hz : 0 < z)
    (ht : radius z j ≤ 1) (hi : i ≤ j) (p : Center) :
    weight m d z j i p.val ∈ Icc (0:ℝ) 1 := by
  have u := (rmono hz hi).trans ht
  have e := gate_range m d hz u p
  rw [weight]
  split
  · exact e
  rename_i ne
  have f := gate_range m d hz ((rmono hz (show i+1 ≤ j by omega)).trans ht) p
  rw [Pi.sub_apply]
  refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ f.1).trans e.2⟩
  rcases le_total (d p.val) (radius z (i+1)) with h|h
  · rw [(gate_off (m := m) hd hz (by simp) h).eq_of_nhds]
    exact e.1
  · rw [rsucc] at h
    rw [(gate_on m hd hz u h).eq_of_nhds]
    exact f.2

/-- The same active set contains nonzero values and all nonzero derivatives. -/
def Active (m : Bool) (z : ℝ) (j : ℕ) (D : ℝ) (i : ℕ) : Prop :=
  i ≤ j ∧ ((m = true ∧ i = 0) ∨ radius z i < D) ∧ (i = j ∨ D < 4 * radius z i)

def indices (m : Bool) (z : ℝ) (j : ℕ) (D : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (j+1)).filter (Active m z j D)

theorem mem_indices : i ∈ indices m z j D ↔ Active m z j D i := by
  classical
  rw [indices, Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1), h⟩⟩

theorem inactive (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (hi : i ≤ j) (ho : ¬Active m z j (d p.val) i) :
    weight m d z j i =ᶠ[𝓝 p.val] fun _ => 0 := by
  have rp := rpos hz i
  by_cases lo : (m = true ∧ i = 0) ∨ radius z i < d p.val
  · have h : ¬(i = j ∨ d p.val < 4 * radius z i) := fun b => ho ⟨hi,lo,b⟩
    obtain ⟨ne,up⟩ := not_or.mp h
    have h₁ := gate_on m hd hz ((rmono hz hi).trans ht)
      (show 2 * radius z i ≤ d p.val by linarith only [up,rp])
    have h₂ := gate_on m hd hz ((rmono hz (show i+1 ≤ j by omega)).trans ht)
      (show 2 * radius z (i+1) ≤ d p.val by rw [rsucc]; linarith only [up])
    rw [weight,ite_eq_right ne]
    filter_upwards [h₁,h₂] with x a b
    rw [Pi.sub_apply,a,b,sub_self]
  · obtain ⟨ne,low⟩ := not_or.mp lo
    have h₁ := gate_off hd hz ne (not_lt.mp low)
    rw [weight]
    split
    · exact h₁
    have h₂ := gate_off (m := m) hd hz (by simp : ¬(m = true ∧ i+1 = 0))
      (show d p.val ≤ radius z (i+1) by rw [rsucc];linarith only [low,rp])
    filter_upwards [h₁,h₂] with x a b
    rw [Pi.sub_apply,a,b,sub_self]

theorem Active.aux (h : Active m z j D i) : Active true z j D i :=
  ⟨h.1,h.2.1.imp (fun a => ⟨rfl,a.2⟩) id,h.2.2⟩

theorem Active.near (hi : Active m z j D i) {m' : Bool} (hk : Active m' z j D k)
    (hz : 0 < z) : k ≤ i+1 := by
  by_contra! h
  have hk' : radius z k < D :=
    hk.2.1.resolve_left (fun h₀ => by have := h₀.2; omega)
  have hi' := hi.2.2.resolve_left (show i ≠ j by have := hk.1; omega)
  have b := rmono hz (show i+1+1 ≤ k by omega)
  rw [rsucc,rsucc] at b
  linarith only [b,hi',hk']

theorem Active.ratio (hi : Active m z j D i) {m' : Bool} (hk : Active m' z j D k)
    (hz : 0 < z) : radius z i / 2 ≤ radius z k ∧ radius z k ≤ 2 * radius z i := by
  have a := rmono hz (hi.near hk hz)
  have b := rmono hz (hk.near hi hz)
  rw [rsucc] at a b
  exact ⟨by linarith only [b],a⟩

theorem indices_card (m : Bool) (hz : 0 < z) (j : ℕ) (D : ℝ) :
    (indices m z j D).card ≤ 2 := by
  let s := indices m z j D
  rcases s.eq_empty_or_nonempty with h|h
  · change s.card ≤ 2
    rw [h,Finset.card_empty]
    omega
  let a := s.min' h
  have ha : Active m z j D a := mem_indices.mp (s.min'_mem h)
  have sub : s ⊆ ({a,a+1} : Finset ℕ) := by
    intro k hk
    have low : a ≤ k := s.min'_le k hk
    have high := ha.near (mem_indices.mp hk) hz
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  exact (Finset.card_le_card sub).trans Finset.card_le_two

theorem Active.scale (h : Active m z j D i) (hz : 0 < z) (hd : z/2 < D) :
    radius z i ≤ 2 * min D (radius z j) ∧ min D (radius z j) ≤ 4 * radius z i := by
  have rp := rpos hz i
  have up := rmono hz h.1
  constructor
  · have a : radius z i ≤ 2*D := by
      rcases h.2.1 with u|u
      · rw [u.2,radius,pow_zero,one_mul]
        linarith
      · linarith only [u,rp]
    rcases min_choice D (radius z j) with b|b <;> rw [b] <;> linarith
  · rcases h.2.2 with u|u
    · rw [← u]
      linarith only [min_le_right D (radius z i),rp]
    · exact (min_le_left _ _).trans u.le

theorem field_scale (h : Active false z j D i) (hz : 0 < z) :
    radius z i < D ∧ radius z i ≤ min D (radius z j) := by
  have a := h.2.1.resolve_left (by simp)
  exact ⟨a, le_min a.le (rmono hz h.1)⟩

theorem eventually_inactive (m : Bool) (hd : LipschitzWith 1 d)
    (hz : 0 < z) (ht : radius z j ≤ 1) (p : Center) :
    ∀ᶠ x in 𝓝 p.val, ∀ i ∈ Finset.range (j+1), i ∉ indices m z j (d p.val) →
      weight m d z j i x = 0 := by
  rw [eventually_all_finset]
  intro i hi
  by_cases u : i ∈ indices m z j (d p.val)
  · exact Eventually.of_forall fun _ h => False.elim (h u)
  have a := inactive hd hz ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (mt mem_indices.mpr u)
  exact a.mono fun _ e _ => e

theorem sum_active {E : Type*} [AddCommMonoid E] [SMulWithZero ℝ E]
    (m : Bool) (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (p : Center) (F : ℕ → Point → E) :
    (fun x => ∑ i ∈ Finset.range (j+1), weight m d z j i x • F i x) =ᶠ[𝓝 p.val]
      fun x => ∑ i ∈ indices m z j (d p.val), weight m d z j i x • F i x := by
  filter_upwards [eventually_inactive m hd hz ht p] with x hx
  symm
  apply Finset.sum_subset
  · exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_indices.mp hi).1)
  · intro i hi hu
    rw [hx i hi hu,zero_smul]

theorem active_sum (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (p : Center) :
    (fun x => ∑ i ∈ indices true z j (d p.val), auxiliary d z j i x) =ᶠ[𝓝 p.val] fun _ => 1 := by
  filter_upwards [sum_active true hd hz ht p (fun _ _ => (1:ℝ))] with x hx
  simp only [smul_eq_mul,mul_one] at hx
  exact hx.symm.trans (auxiliary_sum d z j x)

theorem weight_radial (m : Bool) (d : Point → ℝ) (z : ℝ) (j i : ℕ) (p : Center)
    {s : ℝ} (hs : 0 < s) :
    weight m d z j i (s • p.val) = weight m d z j i p.val := by
  have e : normalizeRay (s • p.val) = normalizeRay p.val := by
    simp only [normalizeRay,norm_smul,p.property,mul_one,Real.norm_of_nonneg hs.le,
      smul_smul,inv_mul_cancel₀ hs.ne',inv_one]
  have g (k : ℕ) : gate m d z k (s • p.val) = gate m d z k p.val := by
    unfold gate
    split
    · rfl
    · rw [cut,Function.comp_apply,Function.comp_apply,e]
  unfold weight
  split <;> simp only [Pi.sub_apply,g]

end Thomson.DyadicGeo.ShellMix

