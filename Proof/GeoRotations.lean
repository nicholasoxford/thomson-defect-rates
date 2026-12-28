module

public import ZonalDistinct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

-- GeoSpan
/-!
# The harmonic modes are spanned by zonal functions of the same degree

A linear functional annihilating all the zonals annihilates each row of
the addition kernel. Orthonormality recovers every coefficient of that
finite row expansion. No continuity of the linear functional is required.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def zonalSpan (j : ℕ) : Submodule ℝ (Center → ℝ) :=
  Submodule.span ℝ (Set.range (fun p : Center => fun x : Center =>
    Legendre.L j (Spherical.height p x)))

theorem mode_span (A : Spherical.Modes ℕ) (i : ℕ) :
    A.Y i ∈ zonalSpan (A.degree i) := by
  by_contra outside
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem outside
  let j := A.degree i
  let c (k : ℕ) := f (A.Y k)
  have vanish (p : Center) : A.combination (A.level j) c p = 0 := by
    have eq : (∑ k ∈ A.level j, A.Y k p • A.Y k) =
        (2*(j:ℝ)+1) • (fun x => Legendre.L j (height p x)) := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact A.addition j p x
    have mem : (∑ k ∈ A.level j, A.Y k p • A.Y k) ∈ zonalSpan j := by
      rw [eq]
      exact (zonalSpan j).smul_mem _ (Submodule.subset_span ⟨p,rfl⟩)
    have e := LinearMap.mem_ker.mp (ker mem)
    rw [map_sum] at e
    simp only [map_smul,smul_eq_mul] at e
    exact (Finset.sum_congr rfl (fun k _ => mul_comm (c k) (A.Y k p))).trans e
  have recover := A.combination_mode (A.level j) c i
  have mem : i ∈ A.level j := (A.mem i j).mpr rfl
  simp only [vanish,zero_mul,integral_zero,ite_eq_left mem] at recover
  exact ne recover.symm

end Thomson.DyadicGeo

end

-- GeoSpin
/-! Rotation derivatives on finite spherical harmonic sums. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set Spherical Spherical.Zonal RoundCenter Legendre
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def spin (i : Fin 3) (t : ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  ![Zonal.R (a:=0) (b:=1) (by decide) t, Zonal.R (a:=1) (b:=2) (by decide) t,
    Zonal.R (a:=2) (b:=0) (by decide) t] i

def rotD (i : Fin 3) (f : Center → ℝ) (x : Center) :=
  deriv (fun t => f (act (spin i t) x)) 0

def Regular (f : Center → ℝ) : Prop :=
  ∀ i : Fin 3, Sep (fun t x => f (act (spin i t) x))

theorem spin_zero (i : Fin 3) (x : Center) : act (spin i 0) x = x := by
  fin_cases i
  · exact act_zero (a := 0) (b := 1) (by decide) x
  · exact act_zero (a := 1) (b := 2) (by decide) x
  · exact act_zero (a := 2) (b := 0) (by decide) x

theorem sep_diff {f : ℝ → Center → ℝ} (s : Sep f) (x : Center) :
    DifferentiableAt ℝ (fun t => f t x) 0 := by
  induction s with
  | term u v h _ => exact h.mul_const _
  | add _ _ ih jh => exact ih.add jh

variable {f g : Center → ℝ} {j : ℕ}

theorem Regular.cont (h : Regular f) : Continuous f := by
  simpa only [spin_zero] using (h 0).cont 0

theorem Regular.deriv (hf : Regular f) (i : Fin 3) (x : Center) :
    HasDerivAt (fun t => f (act (spin i t) x)) (rotD i f x) 0 :=
  (sep_diff (hf i) x).hasDerivAt

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (f + g) :=
  fun i => (hf i).add (hg i)

theorem Regular.smul (hf : Regular f) (a : ℝ) : Regular (a • f) :=
  fun i => (Sep.const a).mul (hf i)

theorem regular_zero : Regular 0 := fun _ => Sep.const 0

theorem regular_zonal (j : ℕ) (p : Center) :
    Regular (fun x => L j (height p x)) := by
  intro i
  fin_cases i
  · exact (height_sep (a := 0) (b := 1) (by decide) p).leg j
  · exact (height_sep (a := 1) (b := 2) (by decide) p).leg j
  · exact (height_sep (a := 2) (b := 0) (by decide) p).leg j

theorem regular_span (h : f ∈ zonalSpan j) : Regular f := by
  change f ∈ Submodule.span ℝ _ at h
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨p,rfl⟩ := hx; exact regular_zonal j p
  | zero => exact regular_zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.smul c

theorem rotD_add (i : Fin 3) (hf : Regular f) (hg : Regular g) :
    rotD i (f + g) = rotD i f + rotD i g := by
  funext x
  exact ((hf.deriv i x).add (hg.deriv i x)).deriv

theorem rotD_smul (i : Fin 3) (hf : Regular f) (c : ℝ) :
    rotD i (c • f) = c • rotD i f := by
  funext x
  exact ((hf.deriv i x).const_mul c).deriv

theorem rotD_zero (i : Fin 3) : rotD i 0 = 0 := by
  funext x
  exact (hasDerivAt_const 0 (0:ℝ)).deriv

theorem rotD_sum {ι : Type} (i : Fin 3) (s : Finset ι) (F : ι → Center → ℝ)
    (hf : ∀ a ∈ s, Regular (F a)) :
    rotD i (∑ a ∈ s, F a) = ∑ a ∈ s, rotD i (F a) := by
  funext x
  simp only [rotD,Finset.sum_apply]
  exact (HasDerivAt.fun_sum (u := s)
    (A := fun a t => F a (act (spin i t) x))
    (fun a ha => (hf a ha).deriv i x)).deriv

end Thomson.DyadicGeo

end

-- GeoParts
/-! Integration by parts along one-parameter rotations. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set Spherical Spherical.Zonal RoundCenter
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem sep_cont_deriv {F : ℝ → Center → ℝ} (h : Sep F) :
    Continuous (fun x => deriv (fun t => F t x) 0) := by
  induction h with
  | term u v hu hv =>
    have d (x : Center) := (hu.hasDerivAt.mul_const (v x)).deriv
    simp_rw [d]
    exact continuous_const.mul hv
  | @add f g hf hg ih jh =>
    have d (x : Center) := (((sep_diff hf x).hasDerivAt).add
      (sep_diff hg x).hasDerivAt).deriv

    have e : (fun x => deriv (fun t => f t x + g t x) 0) =
        (fun x => deriv (fun t => f t x) 0 + deriv (fun t => g t x) 0) := funext d
    rw [e]
    exact ih.add jh

variable {f g : Center → ℝ}

theorem Regular.cont_rotD (hf : Regular f) (i : Fin 3) :
    Continuous (rotD i f) := sep_cont_deriv (hf i)

theorem rotD_pair (hf : Regular f) (hg : Regular g) (i : Fin 3) :
    (∫ p, rotD i f p * g p ∂round) = -(∫ p, f p * rotD i g p ∂round) := by
  apply eq_neg_of_add_eq_zero_left
  have ia : Integrable (fun p => rotD i f p * g p) round :=
    integrable ((hf.cont_rotD i).mul hg.cont)
  have ib : Integrable (fun p => f p * rotD i g p) round :=
    integrable (hf.cont.mul (hg.cont_rotD i))
  rw [← integral_add ia ib]
  apply ((hf i).mul (hg i)).stationary
  · intro x
    have d := (hf.deriv i x).mul (hg.deriv i x)
    simp only [spin_zero] at d
    exact d
  · intro t
    have inv := invariant (spin i t)
    have c : Continuous (fun p => f p * g p) := hf.cont.mul hg.cont
    simp only [spin_zero]
    rw [← integral_map inv.measurable.aemeasurable c.aestronglyMeasurable,inv.map_eq]

end Thomson.DyadicGeo

end

-- GeoStable
/-!
# Rotations preserve each harmonic degree

Changing the rotating argument of a zonal function to its pole changes
the sign of the derivative. Applying this to the finite addition formula
expresses the derivative as a linear combination of modes of equal degree.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real Spherical Spherical.Zonal RoundCenter Legendre

private theorem pole_swap {a b : Fin 3} (h : a ≠ b) (j : ℕ) (p x : Center) :
    deriv (fun t => L j (height p (act (Zonal.R h t) x))) 0 =
    -deriv (fun t => L j (height x (act (Zonal.R h t) p))) 0 := by
  rw [(rot_L j p h x).deriv,(rot_L j x h p).deriv]
  unfold Zonal.first Zonal.B height
  rw [real_inner_comm p.val x.val]
  ring

theorem rotD_zonal_swap (i : Fin 3) (j : ℕ) (p x : Center) :
    rotD i (fun y => L j (height p y)) x =
    -rotD i (fun y => L j (height x y)) p := by
  fin_cases i
  · exact pole_swap (a := 0) (b := 1) (by decide) j p x
  · exact pole_swap (a := 1) (b := 2) (by decide) j p x
  · exact pole_swap (a := 2) (b := 0) (by decide) j p x

private theorem rotD_zonal (A : Modes ℕ) (i : Fin 3) (j : ℕ) (p : Center) :
    rotD i (fun x => L j (height p x)) ∈ zonalSpan j := by
  have reg (k : ℕ) : Regular (A.Y k) := regular_span (mode_span A k)
  have eq : (2*(j:ℝ)+1) • rotD i (fun x => L j (height p x)) =
      -(∑ k ∈ A.level j, rotD i (A.Y k) p • A.Y k) := by
    funext x
    have add : (∑ k ∈ A.level j, A.Y k x • A.Y k) =
        (2*(j:ℝ)+1) • (fun y => L j (height x y)) := by
      funext y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact A.addition j x y
    have d := congrArg (rotD i) add
    rw [rotD_sum i (A.level j) (fun k => A.Y k x • A.Y k)
          (fun k _ => (reg k).smul _),rotD_smul i (regular_zonal j x)] at d
    have e := congrFun d p
    simp only [rotD_smul i (reg _),Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
    simp only [Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Finset.sum_apply]
    rw [rotD_zonal_swap,mul_neg,← e]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  apply ((zonalSpan j).smul_mem_iff (show 2*(j:ℝ)+1 ≠ 0 by positivity)).mp
  rw [eq]
  apply (zonalSpan j).neg_mem
  apply (zonalSpan j).sum_mem
  intro k hk
  apply (zonalSpan j).smul_mem
  exact ((A.mem k j).mp hk) ▸ mode_span A k

theorem rotD_span (A : Spherical.Modes ℕ) (i : Fin 3) {j : ℕ} {f : Center → ℝ}
    (hf : f ∈ zonalSpan j) : rotD i f ∈ zonalSpan j := by
  change f ∈ Submodule.span ℝ _ at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    exact rotD_zonal A i j p
  | zero =>
    rw [rotD_zero]
    exact (zonalSpan j).zero_mem
  | add x y hx hy dx dy =>
    rw [rotD_add i (regular_span (j := j) hx) (regular_span (j := j) hy)]
    exact (zonalSpan j).add_mem dx dy
  | smul c x hx dx =>
    rw [rotD_smul i (regular_span (j := j) hx)]
    exact (zonalSpan j).smul_mem c dx

end Thomson.DyadicGeo

end

-- GeoLaplace
/-! The sum of second rotation derivatives on a single harmonic degree.
Only regularity along the same axis is needed for the second derivative,
so the calculation does not require a choice of harmonic basis. -/
noncomputable section
namespace Thomson.DyadicGeo
open Real Spherical Spherical.Zonal RoundCenter Legendre

private theorem next_axis (i : Fin 3) : i ≠ i+1 := by
  fin_cases i <;> decide

private theorem spin_axis (i : Fin 3) (t : ℝ) :
    spin i t = Zonal.R (next_axis i) t := by
  fin_cases i <;> rfl

private theorem first_zonal (j : ℕ) (p : Center) (i : Fin 3) :
    rotD i (fun x => L j (height p x)) = first i (i+1) j p := by
  funext x
  simp only [rotD,spin_axis]
  exact (rot_L j p (next_axis i) x).deriv

private theorem second_zonal (j : ℕ) (p : Center) (i : Fin 3) :
    rotD i (rotD i (fun x => L j (height p x))) = second i (i+1) j p := by
  rw [first_zonal]
  funext x
  simp only [rotD,spin_axis]
  exact (rot_first j p (next_axis i) x).deriv

variable {j : ℕ} {f : Center → ℝ}

theorem rotD_same_axis (hf : f ∈ zonalSpan j) (i : Fin 3) :
    Sep (fun t x => rotD i f (act (spin i t) x)) := by
  change f ∈ Submodule.span ℝ _ at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨p,rfl⟩ := hg
    simp only [first_zonal,spin_axis]
    exact ((height_sep (next_axis i) p).legD j).mul (B_sep (next_axis i) p)
  | zero =>
    rw [rotD_zero]
    exact Sep.const 0
  | add g u hg hu a b =>
    rw [rotD_add i (regular_span hg) (regular_span hu)]
    exact a.add b
  | smul c g hg a =>
    rw [rotD_smul i (regular_span hg)]
    exact (Sep.const c).mul a

theorem rotD_second_deriv (hf : f ∈ zonalSpan j) (i : Fin 3) (x : Center) :
    HasDerivAt (fun t => rotD i f (act (spin i t) x)) (rotD i (rotD i f) x) 0 :=
  (sep_diff (rotD_same_axis hf i) x).hasDerivAt

theorem rotD_laplace (hf : f ∈ zonalSpan j) (x : Center) :
    (∑ a : Fin 3, rotD a (rotD a f) x) = - (j:ℝ)*((j:ℝ)+1)*f x := by
  change f ∈ Submodule.span ℝ _ at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨p,rfl⟩ := hg
    simp only [second_zonal, Fin.sum_univ_three]
    exact laplacian j p x
  | zero => simp [rotD_zero]
  | add g u hg hu a b =>
    have lin (i : Fin 3) : rotD i (rotD i (g+u)) x =
        rotD i (rotD i g) x + rotD i (rotD i u) x := by
      rw [rotD_add i (regular_span hg) (regular_span hu)]
      exact ((rotD_second_deriv hg i x).add (rotD_second_deriv hu i x)).deriv
    simp only [lin, Finset.sum_add_distrib, a, b, Pi.add_apply, mul_add]
  | smul c g hg a =>
    have lin (i : Fin 3) : rotD i (rotD i (c • g)) x = c * rotD i (rotD i g) x := by
      rw [rotD_smul i (regular_span hg)]
      exact ((rotD_second_deriv hg i x).const_mul c).deriv
    simp only [lin, ← Finset.mul_sum, a, Pi.smul_apply, smul_eq_mul]
    ring

end Thomson.DyadicGeo

end

-- GeoSeries
/-! Differentiation of finite angular expansions in the two orders used below. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def spinGrad (f : Center → ℝ) (a : Fin 3) := rotD a f
def spinHess (f : Center → ℝ) (a : Fin 3 × Fin 3) := rotD a.2 (rotD a.1 f)

theorem regular_sum (s : Finset ℕ) (F : ℕ → Center → ℝ)
    (hf : ∀ i, Regular (F i)) : Regular (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using regular_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a).add ih

theorem rotD_series (s : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → Center → ℝ)
    (hf : ∀ i, Regular (F i)) (a : Fin 3) :
    rotD a (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • rotD a (F i) := by
  rw [rotD_sum a s _ (fun i _ => (hf i).smul (c i))]
  exact Finset.sum_congr rfl fun i _ => rotD_smul a (hf i) (c i)

variable (A : Spherical.Modes ℕ) (s : Finset ℕ) (c : ℕ → ℝ)

theorem combo_repr : A.combination s c = ∑ i ∈ s, c i • A.Y i := by
  funext p
  simp only [Modes.combination,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem mode_regular (i : ℕ) : Regular (A.Y i) :=
  regular_span (mode_span A i)

theorem mode_grad_regular (a : Fin 3) (i : ℕ) : Regular (rotD a (A.Y i)) :=
  regular_span (rotD_span A a (mode_span A i))

theorem combo_regular : Regular (A.combination s c) := by
  rw [combo_repr]
  exact regular_sum _ _ fun i => (mode_regular A i).smul _

theorem combo_grad_regular (a : Fin 3) : Regular (rotD a (A.combination s c)) := by
  rw [combo_repr,rotD_series s c A.Y (mode_regular A)]
  exact regular_sum _ _ fun i => (mode_grad_regular A a i).smul _

theorem spinGrad_combo : spinGrad (A.combination s c) =
    fun a p => ∑ i ∈ s, c i * spinGrad (A.Y i) a p := by
  funext a p
  rw [spinGrad, combo_repr, rotD_series s c A.Y (mode_regular A)]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spinGrad]

theorem spinHess_combo : spinHess (A.combination s c) =
    fun a p => ∑ i ∈ s, c i * spinHess (A.Y i) a p := by
  funext a p
  rw [spinHess, combo_repr, rotD_series s c A.Y (mode_regular A),
    rotD_series s c _ (mode_grad_regular A a.1)]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spinHess]

end Thomson.DyadicGeo

end

-- GeoSpinLip
/-! Chord control for each coordinate rotation and its effect on a Lipschitz test. -/
noncomputable section
namespace Thomson.DyadicGeo
open Real Spherical Spherical.Zonal RoundCenter Filter

private theorem plane_sq_le_one {a b : Fin 3} (h : a ≠ b) (p : Center) :
    A a b p p ≤ 1 := by
  have eq := height_self p
  simp only [height, PiLp.inner_apply, Real.inner_apply] at eq
  calc
    A a b p p = ∑ i ∈ ({a,b} : Finset (Fin 3)), p.val i * p.val i := by
      simp [A, h]
    _ ≤ ∑ i : Fin 3, p.val i * p.val i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_self_nonneg _)
    _ = 1 := eq

private theorem rotation_chord {a b : Fin 3} (h : a ≠ b) (t : ℝ) (p : Center) :
    dist (act (Zonal.R h t) p).val p.val ≤ |t| := by
  have eq : dist p.val (act (Zonal.R h t) p).val ^ 2 =
      2 - 2 * height p (act (Zonal.R h t) p) := by
    rw [dist_eq_norm, norm_sub_sq_real, p.property, (act (Zonal.R h t) p).property, height]
    ring
  have bz : B a b p p = 0 := by unfold B; ring
  rw [rotate_height, height_self, bz, mul_zero, add_zero] at eq
  rw [dist_comm, ← abs_of_nonneg (dist_nonneg : 0 ≤ dist p.val (act (Zonal.R h t) p).val)]
  apply sq_le_sq.mp
  rw [eq]
  have plane := mul_le_mul_of_nonpos_left (plane_sq_le_one h p)
    (sub_nonpos.mpr (Real.cos_le_one t))
  linarith only [plane, Real.one_sub_sq_div_two_le_cos (x := t)]

theorem spin_chord (a : Fin 3) (t : ℝ) (p : Center) :
    dist (act (spin a t) p).val p.val ≤ |t| := by
  fin_cases a
  · exact rotation_chord (a := 0) (b := 1) (by decide) t p
  · exact rotation_chord (a := 1) (b := 2) (by decide) t p
  · exact rotation_chord (a := 2) (b := 0) (by decide) t p

theorem rotD_lip {f : Center → ℝ} {α : ℝ} (hf : Regular f) (ha : 0 ≤ α)
    (lip : ∀ p q : Center, |f p - f q| ≤ α * dist p.val q.val)
    (a : Fin 3) (p : Center) : |rotD a f p| ≤ α := by
  rw [← Real.norm_eq_abs]
  apply (hf.deriv a p).le_of_lip' ha
  filter_upwards with t
  simp only [spin_zero, sub_zero, Real.norm_eq_abs]
  exact (lip (act (spin a t) p) p).trans
    (mul_le_mul_of_nonneg_left (spin_chord a t p) ha)

end Thomson.DyadicGeo

end

-- GeoC1
/-! Integration by parts for functions with continuous angular
derivatives, without a finite spherical expansion. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set Spherical Spherical.Zonal RoundCenter Filter Topology
attribute [local instance] Spherical.sphMeas Spherical.sphBor

structure SpinC1 (f : Center → ℝ) : Prop where
  cont : Continuous f
  cont_rotD : ∀ i, Continuous (rotD i f)
  deriv : ∀ i x, HasDerivAt (fun t => f (act (spin i t) x)) (rotD i f x) 0

private theorem rot_add {a b : Fin 3} (h : a ≠ b) (u t : ℝ) (x : Center) :
    act (Zonal.R h (u+t)) x = act (Zonal.R h u) (act (Zonal.R h t) x) := by
  apply Subtype.ext
  simp only [val_rot,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    axis_self,axis_other h,axis_other h.symm,cos_add,sin_add]
  module

theorem spin_add (i : Fin 3) (u t : ℝ) (x : Center) :
    act (spin i (u+t)) x = act (spin i u) (act (spin i t) x) := by
  fin_cases i
  · exact rot_add (a := 0) (b := 1) (by decide) u t x
  · exact rot_add (a := 1) (b := 2) (by decide) u t x
  · exact rot_add (a := 2) (b := 0) (by decide) u t x

variable {f g : Center → ℝ}

theorem SpinC1.deriv_at (hf : SpinC1 f) (i : Fin 3) (x : Center) (t : ℝ) :
    HasDerivAt (fun s => f (act (spin i s) x)) (rotD i f (act (spin i t) x)) t := by
  have d : HasDerivAt (fun s => f (act (spin i s) (act (spin i t) x)))
      (rotD i f (act (spin i t) x)) (t-t) := by
    rw [sub_self]
    exact hf.deriv i _
  simpa only [Function.comp_def, ← spin_add, sub_add_cancel, mul_one] using
    d.comp (h := fun s => s - t) t ((hasDerivAt_id' t).sub_const t)

private theorem spin_stationary (i : Fin 3) (cf : Continuous f) (cg : Continuous g)
    (d : ∀ x t, HasDerivAt (fun s => f (act (spin i s) x)) (g (act (spin i t) x)) t) :
    (∫ x, g x ∂round) = 0 := by
  let : CompactSpace Center := compact_sphere
  obtain ⟨B,bd⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  have c (t : ℝ) : Continuous (act (spin i t)) :=
    ((spin i t).continuous.comp continuous_subtype_val).subtype_mk _
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := round) (x₀ := (0:ℝ)) (s := univ) (bound := fun _ => B)
    (F := fun t x => f (act (spin i t) x))
    (F' := fun t x => g (act (spin i t) x)) univ_mem
    (Eventually.of_forall fun t => (cf.comp (c t)).aestronglyMeasurable)
    (Spherical.integrable (cf.comp (c 0))) (cg.comp (c 0)).aestronglyMeasurable
    (ae_of_all _ fun x t _ => bd _ (mem_univ _)) (integrable_const B)
    (ae_of_all _ fun x t _ => d x t)).2
  have eq (t : ℝ) : (∫ x, f (act (spin i t) x) ∂round) = ∫ x, f x ∂round := by
    have inv := invariant (spin i t)
    rw [← integral_map inv.measurable.aemeasurable cf.aestronglyMeasurable,inv.map_eq]
  simp only [eq, spin_zero] at der
  exact der.unique (hasDerivAt_const _ _)

theorem SpinC1.pair (hf : SpinC1 f) (hg : SpinC1 g) (i : Fin 3) :
    (∫ p, rotD i f p * g p ∂round) = -(∫ p, f p * rotD i g p ∂round) := by
  apply eq_neg_of_add_eq_zero_left
  have ca : Continuous (fun p => rotD i f p * g p) := (hf.cont_rotD i).mul hg.cont
  have cb : Continuous (fun p => f p * rotD i g p) := hf.cont.mul (hg.cont_rotD i)
  rw [← integral_add (integrable ca) (integrable cb)]
  exact spin_stationary i (hf.cont.mul hg.cont) (ca.add cb) fun x t =>
    (hf.deriv_at i x t).mul (hg.deriv_at i x t)

end Thomson.DyadicGeo

end
