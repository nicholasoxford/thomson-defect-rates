module

public import AtlasNear
public import AtlasRemote

@[expose] public section

/-!
# Near pairs in a spherical chart

The distance test uses the smaller of the two distances to compare the
two inverse kernels. If one distance vanishes then both do, which covers
the atom at the center of the self cell. All other lattice atoms have a
uniform lower distance bound. The three averaged errors are controlled
by the heat estimate, including cells that share a boundary.
-/

noncomputable section
namespace Thomson.Competitor
open Planar Real MeasureTheory
attribute [local instance] sphereMeas sphereBorel

variable {n k : ℕ} {D S L E : ℝ} {q : Cells n k D S}
  {i j : Fin k} {g : Strain} {A : Vec →ₗ[ℝ] Point} {v : Index}

def nearPair (a : Param q L) (i j : Fin k) (A : Vec →ₗ[ℝ] Point)
    (v : Index) (E : ℝ) (x y : Vec) : Prop :=
  let r := ‖scaledPoint n (a.map i x) - scaledPoint n (a.map j y)‖
  let s := ‖A x - (A (node v) + A y)‖
  |r-s| ≤ E * min r s

def NearMetric (a : Param q L) (i j : Fin k) (A : Vec →ₗ[ℝ] Point)
    (v : Index) (E : ℝ) : Prop :=
  nearPair a i j A v E 0 0 ∧
  (∀ᵐ y ∂centered, nearPair a i j A v E 0 y) ∧
  (∀ᵐ x ∂centered, nearPair a i j A v E x 0) ∧
  (∀ᵐ z ∂centered.prod centered, nearPair a i j A v E z.1 z.2)

theorem relative_inverse {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (h : |r-s| ≤ E * min r s) : |r⁻¹-s⁻¹| ≤ E*s⁻¹ := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    rw [min_eq_left hs,mul_zero,zero_sub,abs_neg,abs_of_nonneg hs] at h
    simp [le_antisymm h hs]
  rcases hs.eq_or_lt with hs | hs
  · subst s
    rw [min_eq_right hr.le,mul_zero,sub_zero,abs_of_pos hr] at h
    exact (hr.not_ge h).elim
  have e : r⁻¹ - s⁻¹ = (s-r)/(r*s) := by field_simp
  rw [e,abs_div,abs_of_pos (mul_pos hr hs),abs_sub_comm,div_le_iff₀ (mul_pos hr hs)]
  exact (h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hE)).trans_eq (by field_simp)

theorem nearPair.price {a : Param q L} {x y : Vec}
    (h : nearPair a i j A v E x y) (realize : ∀ x, ‖A x‖^2 = quad g x) (hE : 0 ≤ E) :
    |a.price i j x y - planeKernel g v x y| ≤ E * planeKernel g v x y := by
  rw [Param.price,patch_norm q.size,planeKernel_realized A realize]
  exact relative_inverse (norm_nonneg _) (norm_nonneg _) hE h

theorem nodeRadius_one (hv : v ≠ (0,0)) : 1 ≤ nodeRadius v := by
  have sc : 1 ≤ (2:ℝ)/√3 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (sqrt_le_left (by norm_num)).mpr (by norm_num)
  apply (sq_le_sq₀ zero_le_one (nodeRadius_nonneg _)).mp
  rw [one_pow,nodeRadius_sq]
  exact one_le_mul_of_one_le_of_one_le sc (Triangle.form_one hv)

theorem plane_atom_bound (A : Vec →ₗ[ℝ] Point) (realize : ∀ x, ‖A x‖^2 = quad g x)
    (hg : g.norm2 ≤ 1/16) (v : Index) : planeKernel g v 0 0 ≤ 2 := by
  rw [planeKernel_realized A realize,map_zero,add_zero,zero_sub,norm_neg]
  by_cases hv : v = (0,0)
  · subst v
    rw [show node (0,0) = 0 by simp [node,site]]
    norm_num
  have lo : 1/2 ≤ ‖A (node v)‖ := by
    linarith only [nodeRadius_one hv,(planar_node_bounds A realize hg v).1]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) lo).trans_eq (by norm_num)

def nearFactor (L : ℝ) := 26*|12*L|^3

theorem nearFactor_nn (L : ℝ) : 0 ≤ nearFactor L := by
  unfold nearFactor
  positivity

theorem near_weight (hL : 1 ≤ L) (close : nodeRadius v ≤ 12*L) :
    1 ≤ |12*L|^3 * chargeWeight v := by
  rw [abs_of_nonneg (by linarith only [hL] : 0 ≤ 12*L)]
  by_cases hv : v = (0,0)
  · subst v
    have h : 1 ≤ chargeWeight (0,0) := by
      rw [chargeWeight,ite_eq_left rfl]
      exact le_add_of_nonneg_left (by unfold kernel; positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hL])) h
  rw [chargeWeight,ite_eq_right hv,add_zero]
  change 1 ≤ (12*L)^3 * ((nodeRadius v)⁻¹)^3
  rw [← mul_pow,← div_eq_mul_inv]
  apply one_le_pow₀
  exact (one_le_div (zero_lt_one.trans_le (nodeRadius_one hv))).mpr close

theorem Param.near_entry (a : Param q L)
    (realize : ∀ x, ‖A x‖^2 = quad g x) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (hL : 1 ≤ L) (hE : 0 ≤ E) (close : nodeRadius v ≤ 12*L)
    (h : NearMetric a i j A v E) :
    |entry q i j - term centered g (node v)| ≤ nearFactor L * (E*chargeWeight v) := by
  obtain ⟨hi,eq⟩ := a.integral i j
  obtain ⟨p,r,l,b⟩ := h
  have point : |a.price i j 0 0 - planeKernel g v 0 0| ≤ E*2 :=
    (p.price realize hE).trans (mul_le_mul_of_nonneg_left (plane_atom_bound A realize hg v) hE)
  have big (x y : Vec) (m : nearPair a i j A v E x y) :
      |a.price i j x y - planeKernel g v x y| ≤ E*2*planeKernel g v x y :=
    (m.price realize hE).trans (mul_le_mul_of_nonneg_right (by linarith only [hE])
      (by unfold planeKernel kernel; positivity))
  rw [← eq]
  refine (neutral_near hg hd v hi (by positivity) point
    (r.mono fun y hy => big 0 y hy) (l.mono fun x hx => big x 0 hx)
    (b.mono fun z hz => big z.1 z.2 hz)).trans ?_
  unfold nearFactor
  linarith only [mul_le_mul_of_nonneg_left (near_weight hL close) hE]

end Thomson.Competitor
