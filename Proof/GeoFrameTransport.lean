module

public import GeoFrameAxes

@[expose] public section

/-!
# A tangent frame with zero covariant derivative at its base point

Transport x along the shorter great-circle segment from p to q. This
preserves all inner products of tangent vectors, and the first variation
at q = p is purely normal.
-/
noncomputable section
namespace Thomson.DyadicGeo.Frame
open Filter Topology Spherical RoundCenter
open scoped RealInnerProductSpace

variable {p q : Center} {x y : Point}

def carry (p : Center) (x q : Point) :=
  x - (⟪x,q⟫ / (1 + ⟪p.val,q⟫)) • (p.val + q)

theorem carry_self (hx : ⟪x,p.val⟫ = 0) : carry p x p.val = x := by
  rw [carry,hx,zero_div,zero_smul,sub_zero]

theorem carry_tangent (h : 0 < 1 + ⟪p.val,q.val⟫) (x : Point) :
    ⟪carry p x q.val,q.val⟫ = 0 := by
  rw [carry,inner_sub_left,real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,
    q.property,one_pow,add_comm _ (1:ℝ),div_mul_cancel₀ _ h.ne',sub_self]

theorem carry_inner (h : 0 < 1 + ⟪p.val,q.val⟫) (hx : ⟪x,p.val⟫ = 0)
    (hy : ⟪y,p.val⟫ = 0) : ⟪carry p x q.val,carry p y q.val⟫ = ⟪x,y⟫ := by
  have a : ⟪p.val + q.val,p.val + q.val⟫ = 2*(1 + ⟪p.val,q.val⟫) := by
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm q.val p.val,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,p.property,q.property]
    ring
  rw [carry,carry,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,a,
    inner_add_right,real_inner_comm y (p.val+q.val),inner_add_right,hx,hy]
  field_simp
  ring

theorem carry_basis (h : 0 < 1 + ⟪p.val,q.val⟫) (b : TangentBasis p x y) :
    TangentBasis q (carry p x q.val) (carry p y q.val) :=
  ⟨(carry_inner h b.xp b.xp).trans b.xx, (carry_inner h b.yp b.yp).trans b.yy,
    (carry_inner h b.yp b.xp).trans b.yx, carry_tangent h _, carry_tangent h _⟩

theorem carry_deriv {u : ℝ → Point} {v : Point} (hu : u 0 = p.val)
    (du : HasDerivAt u v 0) (hx : ⟪x,p.val⟫ = 0) :
    HasDerivAt (fun t => carry p x (u t)) (-⟪x,v⟫ • p.val) 0 := by
  have pp : ⟪p.val,p.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,p.property,one_pow]
  have a := (hasDerivAt_const (0:ℝ) x).inner ℝ du
  have b := ((hasDerivAt_const (0:ℝ) p.val).inner ℝ du).const_add 1
  have nn : 1 + ⟪p.val,u 0⟫ ≠ 0 := by rw [hu,pp]; norm_num
  have d := (a.div b nn).smul (du.const_add p.val)
  unfold carry
  refine ((hasDerivAt_const (0:ℝ) x).sub d).congr_deriv ?_
  simp only [Pi.div_apply,hu,pp,hx,inner_zero_left,add_zero,zero_div,zero_smul,zero_mul,sub_zero,
    zero_add,zero_sub,neg_smul,← two_smul ℝ p.val,smul_smul]
  congr 2
  ring

theorem carry_near {u : ℝ → Center} (hu : u 0 = p) (c : ContinuousAt u 0)
    (b : TangentBasis p x y) :
    ∀ᶠ t in 𝓝 0, TangentBasis (u t) (carry p x (u t).val) (carry p y (u t).val) := by
  have pos : 0 < 1 + ⟪p.val,(u 0).val⟫ := by
    rw [hu,real_inner_self_eq_norm_sq,p.property]
    norm_num
  have k : ContinuousAt (fun t => 1 + ⟪p.val,(u t).val⟫) 0 :=
    continuousAt_const.add (continuousAt_const.inner (continuous_subtype_val.continuousAt.comp c))
  filter_upwards [k.eventually (lt_mem_nhds pos)] with t ht
  exact carry_basis ht b

end Thomson.DyadicGeo.Frame
