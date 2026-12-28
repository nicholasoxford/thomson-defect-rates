module

public import AtlasGlobeArea
public import AtlasInverseCost
public import AtlasInverseDerivative
public import AtlasChartDeriv
public import AtlasPaths

@[expose] public section

/-!
# Local mixed coordinates of the spherical inverse
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Real Planar Blend

variable {m n : ℕ} (g : Mesh m n) {y : Center} {v : Grid}

def localPot (y : Center) := ((g.grid (owner m y)).chart (g.leaf y)).potential
def localJet (y : Center) := ((g.grid (owner m y)).reg (g.leaf y)).jet
def localBase (y : Center) := ((g.grid (owner m y)).tile (g.leaf y)).x

theorem jet_range (y : Center) : (g.localJet y).Range :=
  ((g.grid (owner m y)).reg (g.leaf y)).range

theorem patch_eq (y : Center) :
    g.patch y = (g.localPot y).patch (g.localBase y) (g.jet_range y) le_rfl := rfl

def mixed (y : Center) (v : Grid) := (g.patch y).fromLabel (g.shift y v)

theorem mixed_mem (deep : g.Deep y) (fit : g.Fits y v) :
    g.mixed y v ∈ (g.patch y).Q := ((g.patch y).fromLabel_spec (g.target deep fit)).1

theorem mixed_eq (deep : g.Deep y) (fit : g.Fits y v) :
    (g.patch y).fromGrid (g.inverse y v) = g.mixed y v :=
  (g.patch y).fromGrid_grid (g.mixed_mem deep fit)

theorem mixed_height (y : Center) (v : Grid) :
    (g.inverse y v).2 = (g.mixed y v).2 + (g.localJet y).z := rfl

theorem mixed_bounds (deep : g.Deep y) (fit : g.Fits y v) :
    |(g.mixed y v).1| ≤ 15*g.s ∧ |(g.mixed y v).2| ≤ 15*g.s := by
  let F := (g.grid (owner m y)).chart (g.leaf y)
  have width : edgeCost*g.h ≤ g.s/2 := by
    have bud : 16*edgeCost*g.h ≤ (g.grid (owner m y)).γ := F.budget
    linarith only [bud,deep.threshold (owner m y),g.depth_side y,g.side]
  have a := F.center_room (g.leaf_mem y) width
  let q := (g.patch y).fromGrid (point y)
  have u : |q.1| ≤ 14*g.s := a.1
  have w : |q.2| ≤ g.s := a.2
  have base : (g.patch y).fromLabel (g.label y) = q :=
    (g.patch y).fromLabel_label ((g.patch y).fromGrid_spec (g.center_source deep)).1
  have b := (g.patch y).fromLabel_bound (g.target deep fit) (g.center_target deep)
  rw [base] at b
  have diff : dist (g.mixed y v) q ≤ g.s :=
    b.trans (by linarith only [g.shift_size fit,g.depth_side y,g.side])
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at diff
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp diff.1,abs_le.mp u]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp diff.2,abs_le.mp w,g.side]

theorem inverse_height (deep : g.Deep y) (fit : g.Fits y v) :
    |(g.inverse y v).2| ≤ 19/20 := by
  have near := g.inverse_near deep fit
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at near
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp near.2,abs_le.mp (point_height y),g.width_bound y]

theorem jet_low (deep : g.Deep y) (fit : g.Fits y v) :
    1/20 ≤ (g.localJet y).P (g.mixed y v).2 := by
  have sq := pow_le_pow_left₀ (abs_nonneg _) (g.inverse_height deep fit) 2
  rw [sq_abs,g.mixed_height,add_comm] at sq
  rw [Jet.P]
  linarith only [sq]

theorem mixed_control (deep : g.Deep y) (fit : g.Fits y v) :
    ‖iteratedFDeriv ℝ 2 (g.localPot y).H (g.mixed y v)‖ ≤ 8*edgeCost*g.h/g.depth y ∧
    ‖iteratedFDeriv ℝ 3 (g.localPot y).H (g.mixed y v)‖ ≤ 64*edgeCost*g.h/(g.depth y)^2 := by
  rw [←g.mixed_eq deep fit]
  exact (g.disk_control deep (g.inverse_near deep fit)).2.2

theorem depth_pos {g : Mesh m n} (deep : g.Deep y) : 0 < g.cuts.d y :=
  (mul_pos (by norm_num) CommonSide.edgeFactor_pos).trans_le deep

theorem mesh_depth (_deep : g.Deep y) : g.h * (g.cuts.d y)^2 ≤ 1 := by
  have sq := pow_le_pow_left₀ (g.depth_nonneg y) (g.depth_cap y) 2
  rw [depth,mul_pow,sq_sqrt g.pos.le] at sq
  exact le_of_mul_le_mul_left (by linarith only [sq]) g.pos

theorem bulk_depth (deep : g.Deep y) : g.s^2 * g.cuts.d y ≤ 4 := by
  have sq := g.mesh_depth deep
  have hd := depth_pos deep
  have b : √g.h*g.cuts.d y ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rwa [mul_pow,sq_sqrt g.pos.le,one_pow]
  linarith only [mul_le_mul_of_nonneg_right g.bulk hd.le,b]

end Thomson.Competitor.Cylinder.Globe.Mesh

end

/-!
# Cost of the actual spherical inverse

On the full fitted disk the varying mixed coordinate is within 15 leaf
widths of the center. The quadratic Taylor residual there and the Hessian
of the interpolating potential are both bounded by a universal multiple
of the inverse scaled depth.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Planar Real Blend

def strainConstant := 10^9*((10:ℝ)^9+208*edgeCost)^2

theorem strainConstant_pos : 0 < strainConstant := by
  have e := edgeCost_pos
  unfold strainConstant
  positivity

variable {m n : ℕ} (g : Mesh m n) {y : Center} {v : Grid}

def strain (y : Center) (v : Grid) : Strain :=
  let q := g.mixed y v
  let j := g.localJet y
  let c := (g.localPot y).correction
  metric (j.P q.2) (c.a j q) (c.b j q) (c.d j q)

theorem mixed_positive (deep : g.Deep y) (fit : g.Fits y v) :
    0 < (g.localPot y).correction.a (g.localJet y) (g.mixed y v) :=
  (by norm_num : (0:ℝ) < 1/4).trans_le ((g.localPot y).correction.mixed_lower
    (g.localBase y) (g.jet_range y) (g.localPot y).pos le_rfl (g.mixed_mem deep fit))

theorem strain_det (deep : g.Deep y) (fit : g.Fits y v) :
    (g.strain y v).det = 1 :=
  determinant ((by norm_num : (0:ℝ) < 1/20).trans_le (g.jet_low deep fit))
    (g.mixed_positive deep fit) _ _

private theorem strain_arith {H s d e : ℝ} (hp : 0 < d) (hn : 0 ≤ H)
    (hs : s^2*d ≤ 4) (hh : H ≤ 8*e/d) :
    10^9*(10^6*(15*s)^2+26*H)^2 ≤ 10^9*(10^9+208*e)^2/d^2 := by
  rw [le_div_iff₀ (by positivity),mul_assoc,←mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
  linarith only [hs,(le_div_iff₀ hp).mp hh]

theorem strain_cost (deep : g.Deep y) (fit : g.Fits y v) :
    (g.strain y v).norm2 ≤ strainConstant / (g.cuts.d y)^2 := by
  have box := g.mixed_mem deep fit
  have small := (g.localPot y).small _ _ box.1.le box.2.le
  obtain ⟨u,w⟩ := g.mixed_bounds deep fit
  have h := (g.localPot y).corrected_cost (q := g.mixed y v) (r := 15*g.s) (g.jet_range y) (by linarith only [g.tiny])
    (mul_pos (by norm_num) g.side) u w (g.jet_low deep fit) small
  apply h.trans
  apply strain_arith (depth_pos deep) (norm_nonneg _) (g.bulk_depth deep)
  apply (g.mixed_control deep fit).1.trans_eq
  rw [depth]
  have pos := g.pos
  have hd := depth_pos deep
  field_simp

end Thomson.Competitor.Cylinder.Globe.Mesh

end

/-!
# Differential of the scaled spherical inverse

The factor from scaling the ambient sphere cancels the label step exactly.
The spherical metric on the scaled map is the inverse mixed quadratic form.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Filter Topology Planar Real
variable {m n : ℕ} (g : Mesh m n) {y : Center} {v : Grid}

def scaled (y : Center) (v : Grid) := scaledPoint n (g.sphere y v)

def linear (y : Center) := fderiv ℝ (g.scaled y)

def chain (y : Center) (v : Grid) :=
  (fderiv ℝ (chartVal (pole (select y))) (g.inverse y v)).comp
    (fderiv ℝ (g.patch y).backward (g.shift y v))

theorem backward_diff (inside : g.shift y v ∈ (g.patch y).target) :
    DifferentiableAt ℝ (g.patch y).backward (g.shift y v) :=
  ((g.localPot y).backward_deriv (g.localBase y) (g.jet_range y) le_rfl inside).differentiableAt

theorem backward_bound (inside : g.shift y v ∈ (g.patch y).target) :
    ‖fderiv ℝ (g.patch y).backward (g.shift y v)‖ ≤ 448 := by
  simpa using norm_fderiv_le_of_lipschitzOn ℝ ((g.patch y).open_target.mem_nhds inside)
    (g.patch y).backward_lipschitz

theorem inverse_rule (inside : g.shift y v ∈ (g.patch y).target) :
    HasFDerivAt (g.inverse y)
      ((fderiv ℝ (g.patch y).backward (g.shift y v)).comp
        (g.h • ContinuousLinearMap.id ℝ Grid)) v :=
  (g.backward_diff inside).hasFDerivAt.comp v (g.shift_deriv y v)

theorem chain_rule (inside : g.shift y v ∈ (g.patch y).target)
    (chart : DifferentiableAt ℝ (chartVal (pole (select y))) (g.inverse y v)) :
    HasFDerivAt (g.scaled y) (g.chain y v) v := by
  have d := chart.hasFDerivAt.comp v (g.inverse_rule inside)
  refine (d.const_smul (radius n)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp only [chain,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_smul,mul_comm (radius n) g.h,g.scale,one_smul]

theorem scaled_deriv (deep : g.Deep y) (fit : g.Fits y v) :
    HasFDerivAt (g.scaled y) (g.linear y v) v :=
  (g.chain_rule (g.target deep fit)
    ((chartVal_two _ (g.inverse_height deep fit)).differentiableAt
      (by norm_num))).differentiableAt.hasFDerivAt

theorem linear_chain (deep : g.Deep y) (fit : g.Fits y v) :
    g.linear y =ᶠ[𝓝 v] g.chain y := by
  have hs := (g.shift_deriv y v).continuousAt
  have hi := (g.inverse_rule (g.target deep fit)).continuousAt
  have hc := chartVal_two (pole (select y)) (g.inverse_height deep fit)
  filter_upwards [hs.eventually ((g.patch y).open_target.eventually_mem (g.target deep fit)),
    hi.eventually (hc.eventually (by norm_num))] with w a b
  exact (g.chain_rule a (b.differentiableAt (by norm_num))).fderiv

theorem linear_bound (deep : g.Deep y) (fit : g.Fits y v) : ‖g.linear y v‖ ≤ 5000 := by
  rw [(g.linear_chain deep fit).eq_of_nhds,chain]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (chartVal_bound _ (g.inverse_height deep fit))
      (g.backward_bound (g.target deep fit)) (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem strain_metric (deep : g.Deep y) (fit : g.Fits y v) (w : Grid) :
    ‖g.linear y v w‖ ^ 2 = quad (g.strain y v) w := by
  let q := g.mixed y v
  let j := g.localJet y
  let c := (g.localPot y).correction
  let a := c.a j q
  let b := c.b j q
  let d := c.d j q
  have dh : fderiv ℝ (g.patch y).backward (g.shift y v) =
      MixedBox.mat ((a^2-b*d)/a) (d/a) (-b/a) (1/a) :=
    ((g.localPot y).backward_deriv (g.localBase y) (g.jet_range y) le_rfl
      (g.target deep fit)).fderiv
  have e : 1-(g.inverse y v).2^2 = j.P q.2 := by
    rw [g.mixed_height,Jet.P]
    exact congrArg (fun z : ℝ => 1-z^2) (add_comm _ _)
  have hp : 0 < j.P q.2 := (by norm_num : (0:ℝ) < 1/20).trans_le (g.jet_low deep fit)
  rw [(g.linear_chain deep fit).eq_of_nhds,chain,ContinuousLinearMap.comp_apply,dh,
    Correction.backward_eval,chartVal_deriv _ (g.inverse_height deep fit),e]
  exact Cylinder.length hp (g.mixed_positive deep fit) w

end Thomson.Competitor.Cylinder.Globe.Mesh

end

/-!
# Second derivative of the inverse grid map

The inverse mixed matrix is evaluated at the preimage under the triangular
label map. The latter is Lipschitz with constant 32. No second derivatives
of inverse functions are assumed.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open ContinuousLinearMap Filter Topology

private theorem affine_slope (c a b : ℝ) {q : Grid}
    (bound : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |a*x+b*y| ≤ 600) :
    ChangesAt (fun p => c + (a*p.1+b*p.2)) q 600 := by
  let T := a • fst ℝ ℝ ℝ + b • snd ℝ ℝ ℝ
  have d : HasFDerivAt (fun p : Grid => c + (a*p.1+b*p.2)) T q :=
    T.hasFDerivAt.const_add c
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv]
  apply opNorm_le_bound _ (by norm_num)
  intro w
  have unit (z : Grid) (h : ‖z‖ ≤ 1) : ‖T z‖ ≤ 600 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
    rw [Real.norm_eq_abs]
    exact bound _ _ h.1 h.2
  by_cases hz : w = 0
  · simp [hz]
  have pos := norm_pos_iff.mpr hz
  have e := unit (‖w‖⁻¹ • w) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ pos.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ pos] at e
  exact e.trans_eq (mul_comm _ _)

variable {q : Grid} {r : ℝ} {j : Jet}

private theorem entry_bound {f g : Grid → ℝ} {u : ℝ}
    (a : ChangesAt f q 600) (b : ChangesAt g q u) (hf : |f q| ≤ 6) (hg : |g q| ≤ 1/4) :
    ScalarAt (fun p => f p+g p) q 7 (600+u) :=
  ⟨(a.add b).diff,(abs_add_le _ _).trans ((add_le_add hf hg).trans (by norm_num)),(a.add b).slope⟩

namespace Potential
variable (P : Potential r) (x : ℝ) (h : j.Range) (hr : r ≤ 1/10000)

def matrix (P : Potential r) (j : Jet) (u : Grid) :=
  MixedBox.inverseMat (P.correction.a j u) (P.correction.b j u) (P.correction.d j u)

theorem matrix_slope (hq : q ∈ (P.patch x h hr).Q) :
    ChangesAt (P.matrix j) q (2000*(600+‖iteratedFDeriv ℝ 3 P.H q‖)) := by
  have box := h.mixed_box (hq.1.le.trans hr) (hq.2.le.trans hr)
  have a : ChangesAt (fun p => j.A p.1 p.2) q 600 :=
    affine_slope j.a j.m j.n fun _ _ hu hv => (h.coefficients hu hv).1
  have b : ChangesAt (fun p => j.B p.1 p.2) q 600 :=
    affine_slope j.b j.l j.m fun _ _ hu hv => (h.coefficients hu hv).2.1
  have c : ChangesAt (fun p => j.C p.1 p.2) q 600 :=
    affine_slope j.c j.n j.o fun _ _ hu hv => (h.coefficients hu hv).2.2
  obtain ⟨da,db,dc⟩ := P.third q
  obtain ⟨sa,sb,sc⟩ := P.correction.small q.1 q.2 hq.1.le hq.2.le
  have A : ChangesAt (P.dd ex ey) q ‖iteratedFDeriv ℝ 3 P.H q‖ :=
    ⟨(P.smooth_dd _ _).differentiable (by norm_num) q,da⟩
  have B : ChangesAt (P.dd ex ex) q ‖iteratedFDeriv ℝ 3 P.H q‖ :=
    ⟨(P.smooth_dd _ _).differentiable (by norm_num) q,db⟩
  have C : ChangesAt (P.dd ey ey) q ‖iteratedFDeriv ℝ 3 P.H q‖ :=
    ⟨(P.smooth_dd _ _).differentiable (by norm_num) q,dc⟩
  exact MixedBox.inverse_changes (entry_bound a A box.2.2.1 sa)
    (entry_bound b B (box.2.2.2.1.trans (by norm_num)) sb)
    (entry_bound c C box.2.2.2.2 sc)
    (P.correction.mixed_lower x h P.pos hr hq)

theorem label_slope (hq : q ∈ (P.patch x h hr).target) :
    ChangesAt (P.patch x h hr).fromLabel q 32 := by
  let M := P.patch x h hr
  have inside := (M.fromLabel_spec hq).1
  have lo := P.correction.mixed_lower x h P.pos hr inside
  have d := M.fromLabel_deriv hq (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) lo)
    (P.correction.label_deriv x h P.pos hr inside (P.mixed_differentiable x h hr _).2)
  have lip : LipschitzOnWith 32 M.fromLabel M.target :=
    LipschitzOnWith.of_dist_le_mul fun _ hu _ hv => by simpa using M.fromLabel_bound hu hv
  refine ⟨d.differentiableAt,?_⟩
  simpa using norm_fderiv_le_of_lipschitzOn ℝ (M.open_target.mem_nhds hq) lip

theorem backward_slope (hq : q ∈ (P.patch x h hr).target) :
    ChangesAt (fderiv ℝ (P.patch x h hr).backward) q
      (64000*(600+‖iteratedFDeriv ℝ 3 P.H ((P.patch x h hr).fromLabel q)‖)) := by
  let M := P.patch x h hr
  have u := (P.matrix_slope x h hr (M.fromLabel_spec hq).1).comp (P.label_slope x h hr hq)
  apply (u.mono (le_of_eq (by unfold M; ring))).congr
  filter_upwards [M.open_target.mem_nhds hq] with p hp
  exact (P.backward_deriv x h hr hp).fderiv

end Potential
end Thomson.Competitor.Cylinder

end

/-!
# Hessian on the spherical label disk

The depth cap converts the ordinary curvature of the sphere into the
same inverse square cost as the third derivatives of the scalar correction.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open ContinuousLinearMap Real Planar Blend

theorem ChangesAt.clm_comp {f : Grid → Grid →L[ℝ] Point} {g : Grid → Grid →L[ℝ] Grid}
    {q : Grid} {a b c d : ℝ} (u : ChangesAt f q a) (v : ChangesAt g q b)
    (h : ‖f q‖ ≤ c) (k : ‖g q‖ ≤ d) :
    ChangesAt (fun p => (f p).comp (g p)) q (c*b + d*a) := by
  refine ⟨u.diff.clm_comp v.diff,?_⟩
  rw [fderiv_clm_comp u.diff v.diff]
  let C := compL ℝ Grid Grid Point
  have j : ‖C (f q)‖ ≤ c := by
    apply opNorm_le_bound _ ((norm_nonneg _).trans h)
    intro L
    exact (opNorm_comp_le (f q) L).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have l : ‖C.flip (g q)‖ ≤ d := by
    apply opNorm_le_bound _ ((norm_nonneg _).trans k)
    intro L
    exact (opNorm_comp_le L (g q)).trans
      ((mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact (norm_add_le _ _).trans (add_le_add
    ((opNorm_comp_le _ _).trans (mul_le_mul j v.slope (norm_nonneg _) ((norm_nonneg _).trans h)))
    ((opNorm_comp_le _ _).trans (mul_le_mul l u.slope (norm_nonneg _) ((norm_nonneg _).trans k))))

namespace Globe.Mesh

def hessianConstant := 10*(64000*(600+64*edgeCost))+448*(chartHessian*448)+1

theorem hessianConstant_pos : 0 < hessianConstant := by
  have h := chartHessian_nonneg
  have b := edgeCost_pos
  unfold hessianConstant
  positivity

private theorem scale_bound {d h H : ℝ} (hh : 0 < h) (hd : 0 < d) (a : h*d^2 ≤ 1)
    (u : H ≤ 64*edgeCost*h/(h*d)^2) :
    10*(64000*(600+H)*h) + 448*(chartHessian*(448*h)) ≤ hessianConstant / d^2 := by
  have b : H*h*d^2 ≤ 64*edgeCost := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u hh.le) (sq_nonneg d)).trans_eq
    field_simp
  rw [le_div_iff₀ (by positivity),hessianConstant]
  linarith only [a,b,mul_le_mul_of_nonneg_left a chartHessian_nonneg]

variable {m n : ℕ} (g : Mesh m n) {y : Center} {v : Grid}

theorem shift_changes (y : Center) (v : Grid) : ChangesAt (g.shift y) v g.h := by
  have d := g.shift_deriv y v
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv,norm_smul,Real.norm_of_nonneg g.pos.le,norm_id,mul_one]

theorem linear_deriv (deep : g.Deep y) (fit : g.Fits y v) :
    DifferentiableAt ℝ (g.linear y) v ∧
      ‖fderiv ℝ (g.linear y) v‖ ≤ hessianConstant / (g.cuts.d y)^2 := by
  have inside := g.target deep fit
  have s := g.shift_changes y v
  have b : ChangesAt (g.patch y).backward (g.shift y v) 448 :=
    ⟨g.backward_diff inside,g.backward_bound inside⟩
  have grid : ChangesAt (g.inverse y) v (448*g.h) := b.comp s
  have back : ChangesAt (fderiv ℝ (g.patch y).backward) (g.shift y v)
      (64000*(600+‖iteratedFDeriv ℝ 3 (g.localPot y).H (g.mixed y v)‖)) :=
    (g.localPot y).backward_slope (g.localBase y) (g.jet_range y) le_rfl inside
  have low := g.inverse_height deep fit
  have f : ChangesAt (fderiv ℝ (chartVal (pole (select y)))) (g.inverse y v) chartHessian :=
    ⟨((chartVal_two _ low).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num),chartVal_hessian _ low⟩
  have est := (f.comp grid).clm_comp (back.comp s) (chartVal_bound _ low) b.slope
  have d : ChangesAt (g.linear y) v (hessianConstant / (g.cuts.d y)^2) :=
    (est.mono (scale_bound g.pos (depth_pos deep) (g.mesh_depth deep)
      (g.mixed_control deep fit).2)).congr (g.linear_chain deep fit)
  exact ⟨d.diff,d.slope⟩

end Globe.Mesh
end Thomson.Competitor.Cylinder

end

/-!
# Paths from the retained sites to every point of the reference tile
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Set Real Planar

def speedConstant := 10000 + 4*hessianConstant

theorem speedConstant_pos : 0 < speedConstant := by
  have h := hessianConstant_pos
  unfold speedConstant
  positivity

variable {m n : ℕ} (g : Mesh m n) {y : Center} {u : Grid} {L : ℝ}

theorem paths (deep : g.Deep y) (room : 131072 ≤ g.cuts.d y) (hL : speedConstant ≤ L)
    (hu : u ∈ tile) :
    Nonempty (PathData (ray n (g.sphere y) u) L (g.cuts.d y ^ 2)⁻¹) := by
  have nu := tile_norm hu
  have fit (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : g.Fits y (t • u) := by
    rw [Fits,norm_smul,Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ht)).trans nu).trans
      (by linarith only [room])
  have dx (t : ℝ) : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const u
  refine ⟨⟨fun t => g.linear y (t • u) u,
    fun t => fderiv ℝ (g.linear y) (t • u) u u,?_,?_,?_,?_⟩⟩
  · intro t ht
    exact (g.scaled_deriv deep (fit t ht)).comp_hasDerivAt t (dx t)
  · intro t ht
    have d := (g.linear_deriv deep (fit t ht)).1.hasFDerivAt.comp_hasDerivAt t (dx t)
    exact (d.clm_apply (hasDerivAt_const t u)).congr_deriv (by simp)
  · intro t ht
    apply ((g.linear y (t • u)).le_opNorm u).trans
    apply (mul_le_mul (g.linear_bound deep (fit t ht)) nu (norm_nonneg _) (by norm_num)).trans
    unfold speedConstant at hL
    linarith only [hL,hessianConstant_pos]
  · intro t ht
    let F := fderiv ℝ (g.linear y) (t • u)
    have e : ‖F‖ ≤ hessianConstant / (g.cuts.d y)^2 := (g.linear_deriv deep (fit t ht)).2
    have h := hessianConstant_pos
    have hu' := (F.le_opNorm u).trans
      (mul_le_mul e nu (norm_nonneg _) (by positivity))
    apply ((F u).le_opNorm u).trans
    apply (mul_le_mul hu' nu (norm_nonneg _) (by positivity)).trans
    have l : 4*hessianConstant ≤ L := by unfold speedConstant at hL; linarith only [hL]
    exact (by ring : hessianConstant / (g.cuts.d y)^2 * 2 * 2 =
      4*hessianConstant * (g.cuts.d y ^ 2)⁻¹).trans_le
        (mul_le_mul_of_nonneg_right l (by positivity))

end Thomson.Competitor.Cylinder.Globe.Mesh
