module

public import GeoWeakTests
public import Mathlib.Algebra.QuadraticDiscriminant
public import GeoRotations

@[expose] public section

-- GeoPair
/-! Finite component pairings in the round probability measure. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def vecPair {ι : Type} [Fintype ι] (M V : ι → Center → ℝ) :=
  ∑ a, ∫ p, M a p * V a p ∂round

variable {ι : Type} [Fintype ι]

theorem vecPair_nonneg (M : ι → Center → ℝ) : 0 ≤ vecPair M M :=
  Finset.sum_nonneg fun a _ => integral_nonneg fun p => mul_self_nonneg (M a p)

theorem vecPair_sum_right {M : ι → Center → ℝ} {V : ℕ → ι → Center → ℝ}
    (s : Finset ℕ) (c : ℕ → ℝ) (cm : ∀ a, Continuous (M a))
    (cv : ∀ i a, Continuous (V i a)) :
    vecPair M (fun a p => ∑ i ∈ s, c i * V i a p) =
      ∑ i ∈ s, c i * vecPair M (V i) := by
  unfold vecPair
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have swap (i : ℕ) (p : Center) : M a p * (c i * V i a p) =
      c i * (M a p * V i a p) := mul_left_comm _ _ _
  simp only [swap]
  have int (i : ℕ) : Integrable (fun p => M a p * V i a p) round :=
    integrable ((cm a).mul (cv i a))
  rw [integral_finsetSum s (fun i _ => (int i).const_mul (c i))]
  simp only [integral_const_mul]

/-- Cauchy–Schwarz, including the case of a vanishing component norm. -/
theorem vec_cs {M V : ι → Center → ℝ} (cm : ∀ a, Continuous (M a))
    (cv : ∀ a, Continuous (V a)) :
    (vecPair M V)^2 ≤ vecPair M M * vecPair V V := by
  have pos (t : ℝ) : 0 ≤ vecPair M M * (t*t) + (2 * vecPair M V)*t + vecPair V V := by
    have entry (a : ι) (_ : a ∈ (Finset.univ : Finset ι)) :
        0 ≤ (∫ p, M a p * M a p ∂round) * (t*t) +
          (2 * (∫ p, M a p * V a p ∂round))*t + (∫ p, V a p * V a p ∂round) := by
      have ia : Integrable (fun p => M a p * M a p) round :=
        integrable ((cm a).mul (cm a))
      have ib : Integrable (fun p => M a p * V a p) round :=
        integrable ((cm a).mul (cv a))
      have ic : Integrable (fun p => V a p * V a p) round :=
        integrable ((cv a).mul (cv a))
      have iab : Integrable (fun p => M a p * M a p * (t*t) +
          2 * (M a p * V a p)*t) round :=
        (ia.mul_const (t*t)).add ((ib.const_mul 2).mul_const t)
      rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
        ← integral_add (ia.mul_const (t*t)) ((ib.const_mul 2).mul_const t),
        ← integral_add iab ic]
      apply integral_nonneg
      intro p
      change 0 ≤ M a p * M a p * (t*t) + 2 * (M a p * V a p)*t + V a p * V a p
      linarith only [sq_nonneg (t * M a p + V a p)]
    have h := Finset.sum_nonneg entry
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
    exact h
  have h := discrim_le_zero pos
  unfold discrim at h
  linarith only [h]

end Thomson.DyadicGeo

end

-- GeoAngular
/-! Exact first and second angular derivative energies.
In the second derivative sum all nine ordered pairs of rotations occur.
The rotations do not have to commute. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def eigenVal (j : ℕ) := (j:ℝ) * ((j:ℝ)+1)

variable (A : Spherical.Modes ℕ)
variable {j : ℕ} {f g : Center → ℝ}

include A in
theorem spinGrad_pair (hf : Regular f) (hg : g ∈ zonalSpan j) :
    vecPair (spinGrad f) (spinGrad g) =
      eigenVal j * ∫ p, f p * g p ∂round := by
  have rg (a : Fin 3) := regular_span (rotD_span A a hg)
  have ei (a : Fin 3) : Integrable (fun p => f p * rotD a (rotD a g) p) round :=
    integrable (hf.cont.mul ((rg a).cont_rotD a))
  unfold vecPair spinGrad
  simp_rw [fun a => rotD_pair hf (rg a) a, Finset.sum_neg_distrib]
  rw [← integral_finsetSum Finset.univ (fun a _ => ei a)]
  simp_rw [← Finset.mul_sum,rotD_laplace hg]
  rw [← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold eigenVal
  ring

include A in
theorem spinHess_pair (hf : Regular f) (df : ∀ a, Regular (rotD a f))
    (hg : g ∈ zonalSpan j) :
    vecPair (spinHess f) (spinHess g) =
      eigenVal j ^ 2 * ∫ p, f p * g p ∂round := by
  have h (a : Fin 3) := spinGrad_pair A (df a) (rotD_span A a hg)
  rw [sq, mul_assoc, ← spinGrad_pair A hf hg]
  unfold vecPair spinHess
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => h a

variable (s : Finset ℕ) (c : ℕ → ℝ)

theorem grad_pair_combo {V : Fin 3 → Center → ℝ} (cv : ∀ a, Continuous (V a)) :
    vecPair V (spinGrad (A.combination s c)) =
      ∑ i ∈ s, c i * vecPair V (spinGrad (A.Y i)) := by
  rw [spinGrad_combo]
  exact vecPair_sum_right (V := fun i => spinGrad (A.Y i)) s c cv
    (fun i a => (mode_regular A i).cont_rotD a)

theorem hess_pair_combo {V : Fin 3 × Fin 3 → Center → ℝ} (cv : ∀ a, Continuous (V a)) :
    vecPair V (spinHess (A.combination s c)) =
      ∑ i ∈ s, c i * vecPair V (spinHess (A.Y i)) := by
  rw [spinHess_combo]
  exact vecPair_sum_right (V := fun i => spinHess (A.Y i)) s c cv
    (fun i a => (mode_grad_regular A a.1 i).cont_rotD a.2)


theorem grad_energy :
    vecPair (spinGrad (A.combination s c)) (spinGrad (A.combination s c)) =
      ∑ i ∈ s, eigenVal (A.degree i) * c i ^ 2 := by
  rw [grad_pair_combo A s c (V := spinGrad (A.combination s c)) (fun a => (combo_regular A s c).cont_rotD a)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [spinGrad_pair A (combo_regular A s c) (mode_span A i), A.combination_mode,ite_eq_left hi]
  ring

theorem hess_energy :
    vecPair (spinHess (A.combination s c)) (spinHess (A.combination s c)) =
      ∑ i ∈ s, (eigenVal (A.degree i) * c i) ^ 2 := by
  rw [hess_pair_combo A s c (V := spinHess (A.combination s c)) (fun a => (combo_grad_regular A s c a.1).cont_rotD a.2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [spinHess_pair A (combo_regular A s c) (combo_grad_regular A s c) (mode_span A i),
    A.combination_mode,ite_eq_left hi]
  ring

theorem grad_bound :
    vecPair (spinGrad (A.combination s c)) (spinGrad (A.combination s c)) ≤
      ∑ i ∈ s, freq A i * c i ^ 2 := by
  rw [grad_energy]
  refine Finset.sum_le_sum fun i _ => ?_
  change _ ≤ (1 + eigenVal (A.degree i)) * c i ^ 2
  rw [add_mul, one_mul]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem hess_grad_bound :
    vecPair (spinHess (A.combination s c)) (spinHess (A.combination s c)) +
      vecPair (spinGrad (A.combination s c)) (spinGrad (A.combination s c)) ≤
      ∑ i ∈ s, (freq A i * c i) ^ 2 := by
  rw [hess_energy,grad_energy, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change _ ≤ ((1 + eigenVal (A.degree i)) * c i) ^ 2
  have nn : 0 ≤ (1 + eigenVal (A.degree i)) * c i ^ 2 := by unfold eigenVal; positivity
  linarith only [nn]

end Thomson.DyadicGeo

end

-- GeoTest
/-! Angular derivative inequalities for a scalar functional of divergence form. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

abbrev AngularVector := Fin 3 → Center → ℝ
abbrev AngularTensor := Fin 3 × Fin 3 → Center → ℝ

def testPair (V : AngularVector) (f : Center → ℝ) := vecPair V (spinGrad f)

variable {M : AngularTensor} {W V : AngularVector}

theorem joint_cs {N : AngularTensor} {U : AngularVector}
    (cm : ∀ a, Continuous (M a)) (cw : ∀ a, Continuous (W a))
    (cn : ∀ a, Continuous (N a)) (cu : ∀ a, Continuous (U a)) :
    (vecPair M N + vecPair W U)^2 ≤
      (vecPair M M + vecPair W W) * (vecPair N N + vecPair U U) := by
  have h := vec_cs (M := Sum.elim M W) (V := Sum.elim N U)
    (Sum.rec (fun a => cm a) (fun a => cw a))
    (Sum.rec (fun a => cn a) (fun a => cu a))
  simpa only [vecPair,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using h

theorem weak_of_pair (A : Spherical.Modes ℕ) {B U r : ℝ}
    (cm : ∀ a, Continuous (M a)) (cw : ∀ a, Continuous (W a)) (cv : ∀ a, Continuous (V a))
    (norm₂ : vecPair M M + vecPair W W ≤ B * U^2)
    (norm₁ : vecPair V V ≤ B * U^2 / r^2)
    (repr : ∀ s c, testPair V (A.combination s c) =
      vecPair M (spinHess (A.combination s c)) + vecPair W (spinGrad (A.combination s c))) :
    WeakBounds A (testPair V) B U r where
  expansion s c := grad_pair_combo A s c cv
  second s c := by
    rw [repr]
    apply (joint_cs cm cw
      (N := spinHess (A.combination s c)) (U := spinGrad (A.combination s c))
      (fun a => (combo_grad_regular A s c a.1).cont_rotD a.2)
      (fun a => (combo_regular A s c).cont_rotD a)).trans
    exact mul_le_mul norm₂ (hess_grad_bound A s c)
      (add_nonneg (vecPair_nonneg _) (vecPair_nonneg _))
      ((add_nonneg (vecPair_nonneg _) (vecPair_nonneg _)).trans norm₂)
  first s c := by
    apply (vec_cs cv (V := spinGrad (A.combination s c))
      (fun a => (combo_regular A s c).cont_rotD a)).trans
    exact mul_le_mul norm₁ (grad_bound A s c) (vecPair_nonneg _) ((vecPair_nonneg _).trans norm₁)

end Thomson.DyadicGeo

end

-- GeoDivergence
/-! Strong angular derivatives give both weak estimates.
No relation between a field and a list of harmonic coefficients is supplied. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem Regular.toC1 {f : Center → ℝ} (hf : Regular f) : SpinC1 f :=
  ⟨hf.cont,hf.cont_rotD,hf.deriv⟩

/-- Negative divergence in the rotation frame. -/
def negDiv (V : AngularVector) (p : Center) := -(∑ a, rotD a (V a) p)

theorem negDiv_cont {V : AngularVector} (cv : ∀ a, SpinC1 (V a)) :
    Continuous (negDiv V) :=
  (continuous_finsetSum _ fun a _ => (cv a).cont_rotD a).neg

theorem negDiv_pair {V : AngularVector} (cv : ∀ a, SpinC1 (V a))
    {f : Center → ℝ} (hf : Regular f) :
    (∫ p, negDiv V p * f p ∂round) = testPair V f := by
  have int (a : Fin 3) : Integrable (fun p => rotD a (V a) p * f p) round :=
    integrable (((cv a).cont_rotD a).mul hf.cont)
  simp only [negDiv,neg_mul,Finset.sum_mul,integral_neg]
  rw [integral_finsetSum _ (fun a _ => int a), ← Finset.sum_neg_distrib]
  unfold testPair vecPair
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(cv a).pair hf.toC1 a, neg_neg]
  rfl

def driver (M : AngularTensor) (W : AngularVector) : AngularVector :=
  fun a p => negDiv (fun b => M (a,b)) p + W a p

variable {M : AngularTensor} {W : AngularVector}

theorem driver_cont (cm : ∀ a, SpinC1 (M a)) (cw : ∀ a, Continuous (W a))
    (a : Fin 3) : Continuous (driver M W a) :=
  (negDiv_cont (V := fun b => M (a,b)) (fun b => cm (a,b))).add (cw a)

theorem driver_pair (cm : ∀ a, SpinC1 (M a)) (cw : ∀ a, Continuous (W a))
    {f : Center → ℝ} (df : ∀ a, Regular (rotD a f)) :
    testPair (driver M W) f = vecPair M (spinHess f) + vecPair W (spinGrad f) := by
  unfold testPair vecPair
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let X : AngularVector := fun b => M (a,b)
  have cx (b) : SpinC1 (X b) := cm (a,b)
  have ia : Integrable (fun p => negDiv X p * rotD a f p) round :=
    integrable ((negDiv_cont cx).mul (df a).cont)
  have ib : Integrable (fun p => W a p * rotD a f p) round :=
    integrable ((cw a).mul (df a).cont)
  change (∫ p, (negDiv X p + W a p) * rotD a f p ∂round) = _
  simp only [add_mul]
  rw [integral_add ia ib, negDiv_pair cx (df a)]
  rfl

theorem driver_weak (A : Spherical.Modes ℕ) {B U r : ℝ}
    (cm : ∀ a, SpinC1 (M a)) (cw : ∀ a, Continuous (W a))
    (norm₂ : vecPair M M + vecPair W W ≤ B * U^2)
    (norm₁ : vecPair (driver M W) (driver M W) ≤ B * U^2 / r^2) :
    WeakBounds A (testPair (driver M W)) B U r :=
  weak_of_pair A (fun a => (cm a).cont) cw (driver_cont cm cw) norm₂ norm₁
    (fun s c => driver_pair cm cw (combo_grad_regular A s c))

end Thomson.DyadicGeo

end

-- GeoResidual
/-!
# Controlling a residual vector field by its component masses

The coordinate rotations have speed at most one. Pairing a residual
with the three rotation derivatives of a Lipschitz test therefore costs
at most the Lipschitz constant times the sum of the component masses.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def vecMass (E : Fin 3 → Center → ℝ) := ∑ a, ∫ p, |E a p| ∂round

theorem vecMass_nonneg (E : Fin 3 → Center → ℝ) : 0 ≤ vecMass E :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

theorem vecMass_le {E M : Fin 3 → Center → ℝ} (ce : ∀ a, Continuous (E a))
    (mi : ∀ a, Integrable (M a) round) (bound : ∀ a p, |E a p| ≤ M a p) :
    vecMass E ≤ ∑ a, ∫ p, M a p ∂round := by
  exact Finset.sum_le_sum fun a _ =>
    integral_mono (integrable (ce a).abs) (mi a) (bound a)

theorem error_pair {E : Fin 3 → Center → ℝ} (ce : ∀ a, Continuous (E a))
    {f : Center → ℝ} {α : ℝ} (hf : Regular f) (ha : 0 ≤ α)
    (lip : ∀ p q : Center, |f p - f q| ≤ α * dist p.val q.val) :
    |vecPair E (spinGrad f)| ≤ α * vecMass E := by
  rw [vecPair,vecMass,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  have ia : Integrable (fun p => |E a p * spinGrad f a p|) round :=
    integrable ((ce a).mul (hf.cont_rotD a)).abs
  have ib : Integrable (fun p => α * |E a p|) round :=
    (integrable (μ := round) (ce a).abs).const_mul α
  apply integral_mono ia ib
  intro p
  change |E a p * spinGrad f a p| ≤ α * |E a p|
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (rotD_lip hf ha lip a p) (abs_nonneg _)

end Thomson.DyadicGeo

end

-- GeoLocal
/-! Physical-space hypotheses for the circle argument.
The only comparison against caps is on the curvature of the whole field.
No coefficient, series convergence or weak testing estimates are assumed. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory Real StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

structure LocalFields where
  tensor : ℕ → AngularTensor
  lower : ℕ → AngularVector
  err : AngularVector

namespace LocalFields

def line (F : LocalFields) (i : ℕ) := driver (F.tensor i) (F.lower i)

def form (F : LocalFields) (j : ℕ) : AngularVector :=
  fun a p => F.err a p + ∑ i ∈ Finset.range (j+1), F.line i a p

def curvature (F : LocalFields) (j : ℕ) := negDiv (F.form j)

variable {n : ℕ}

structure Control (F : LocalFields) (x : Ground n) (t z : ℝ) (j : ℕ) (B : ℝ) : Prop where
  tensor_c1 : ∀ i ≤ j, ∀ a, SpinC1 (F.tensor i a)
  lower_cont : ∀ i ≤ j, ∀ a, Continuous (F.lower i a)
  err_cont : ∀ a, Continuous (F.err a)
  form_c1 : ∀ a, SpinC1 (F.form j a)
  second : ∀ i ≤ j, vecPair (F.tensor i) (F.tensor i) + vecPair (F.lower i) (F.lower i) ≤
    B * (size x t z j i)^2
  first : ∀ i ≤ j, vecPair (F.line i) (F.line i) ≤ B * (size x t z j i)^2 / (radius z i)^2
  residual : vecMass F.err ≤ B * ∑ i ∈ Finset.range (j+1), (part x t z j i)^2

variable {F : LocalFields} {x : Ground n} {t z B α : ℝ} {j : ℕ}

theorem Control.test (h : F.Control x t z j B) {f : Center → ℝ} (hf : Regular f) :
    (∫ p, f p * F.curvature j p ∂round) =
      testPair F.err f + ∑ i ∈ Finset.range (j+1), testPair (F.line i) f := by
  simp_rw [mul_comm (f _),curvature]
  rw [negDiv_pair h.form_c1 hf]
  unfold testPair vecPair
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ia : Integrable (fun p => F.err a p * spinGrad f a p) round :=
    integrable ((h.err_cont a).mul (hf.cont_rotD a))
  have ib (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
      Integrable (fun p => F.line i a p * spinGrad f a p) round := by
    have le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact integrable ((driver_cont (h.tensor_c1 i le) (h.lower_cont i le) a).mul
      (hf.cont_rotD a))
  simp only [form, add_mul, Finset.sum_mul]
  rw [integral_add ia (integrable_finsetSum _ ib),integral_finsetSum _ ib]

theorem Control.weak (h : F.Control x t z j B) (A : Spherical.Modes ℕ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) :
    WeakResolution A x t z j B α (F.curvature j) := by
  refine ⟨fun i => testPair (F.line i), ?_, ?_⟩
  · intro i hi
    exact driver_weak A (h.tensor_c1 i hi) (h.lower_cont i hi) (h.second i hi) (h.first i hi)
  · intro s c
    dsimp only
    intro lip
    have hf := combo_regular A s c
    rw [h.test hf, add_sub_cancel_right]
    exact (error_pair h.err_cont hf ha lip).trans
      ((mul_le_of_le_one_left (vecMass_nonneg _) ha').trans h.residual)

end LocalFields
end Thomson.DyadicGeo

end

-- GeoDensity
/-! Local squared-error density giving exactly the dyadic shell sizes. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter MeasureTheory Real StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} (x : Ground n) (t z : ℝ) (j i : ℕ)

def density (p : Center) :=
  if i = j then aver x t (radius z i) p
  else (band x t (radius z i)).indicator (aver x t (radius z i)) p

theorem density_int : Integrable (density x t z j i) round := by
  by_cases e : i = j
  · unfold density
    simp only [ite_eq_left e]
    exact aver_int x t _
  · unfold density
    simp only [ite_eq_right e]
    exact (aver_int x t _).indicator (band_meas x t _)

theorem density_size : (∫ p, density x t z j i p ∂round) = (size x t z j i)^2 := by
  by_cases e : i = j
  · simp only [density,size,ite_eq_left e,bulkSize]
    exact (Real.sq_sqrt (integral_nonneg (aver_nonneg x t _))).symm
  · simp only [density,size,ite_eq_right e,innerSize]
    rw [integral_indicator (band_meas x t _)]
    exact (Real.sq_sqrt (integral_nonneg (aver_nonneg x t _))).symm

theorem density_part (hz : 0 ≤ z) :
    (∫ p, density x t z j i p / radius z i ∂round) = (part x t z j i)^2 := by
  have hp : 0 ≤ radius z i := by unfold radius; positivity
  rw [integral_div, density_size,part,div_pow,Real.sq_sqrt hp]

variable {ι : Type} [Fintype ι]

def componentSq (V : ι → Center → ℝ) (p : Center) := ∑ a, (V a p)^2

theorem componentSq_int {V : ι → Center → ℝ} (cv : ∀ a, Continuous (V a)) :
    Integrable (componentSq V) round :=
  integrable (continuous_finsetSum _ fun a _ => (cv a).pow 2)

theorem componentSq_pair {V : ι → Center → ℝ} (cv : ∀ a, Continuous (V a)) :
    (∫ p, componentSq V p ∂round) = vecPair V V := by
  unfold componentSq vecPair
  have ia (a : ι) : Integrable (fun p => (V a p)^2) round := integrable ((cv a).pow 2)
  rw [integral_finsetSum _ (fun a _ => ia a)]
  simp only [sq]

end Thomson.DyadicGeo

end

-- GeoPointwise
/-! A pointwise sufficient criterion. The shell support and bounded-overlap
cost can be verified directly on the local fields. -/
noncomputable section
namespace Thomson.DyadicGeo.LocalFields
open Spherical RoundCenter MeasureTheory Real StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ}

structure Pointwise (F : LocalFields) (x : Ground n) (t z : ℝ) (j : ℕ) (B : ℝ) : Prop where
  tensor_c1 : ∀ i ≤ j, ∀ a, SpinC1 (F.tensor i a)
  lower_cont : ∀ i ≤ j, ∀ a, Continuous (F.lower i a)
  err_cont : ∀ a, Continuous (F.err a)
  form_c1 : ∀ a, SpinC1 (F.form j a)
  field : ∀ i ≤ j, ∀ p, componentSq (F.tensor i) p + componentSq (F.lower i) p ≤
    B * density x t z j i p
  derivative : ∀ i ≤ j, ∀ p, componentSq (F.line i) p ≤
    B * density x t z j i p / (radius z i)^2
  remainder : ∀ p, (∑ a, |F.err a p|) ≤
    B * ∑ i ∈ Finset.range (j+1), density x t z j i p / radius z i

variable {F : LocalFields} {x : Ground n} {t z B : ℝ} {j : ℕ}

theorem Pointwise.control (h : F.Pointwise x t z j B) (hz : 0 ≤ z) :
    F.Control x t z j B := by
  refine ⟨h.tensor_c1,h.lower_cont,h.err_cont,h.form_c1,?_,?_,?_⟩
  · intro i hi
    have cm (a) := (h.tensor_c1 i hi a).cont
    have cw := h.lower_cont i hi
    have main := integral_mono
      ((componentSq_int cm).add (componentSq_int cw))
      ((density_int x t z j i).const_mul B) (h.field i hi)
    simp only [Pi.add_apply] at main
    rw [integral_add (componentSq_int cm) (componentSq_int cw),componentSq_pair cm,
      componentSq_pair cw,integral_const_mul,density_size] at main
    exact main
  · intro i hi
    have cv : ∀ a, Continuous (F.line i a) :=
      driver_cont (h.tensor_c1 i hi) (h.lower_cont i hi)
    have main := integral_mono (componentSq_int cv)
      (((density_int x t z j i).const_mul B).div_const ((radius z i)^2)) (h.derivative i hi)
    rw [componentSq_pair cv,integral_div,integral_const_mul,density_size] at main
    exact main
  · have ia (a : Fin 3) : Integrable (fun p => |F.err a p|) round :=
      integrable (h.err_cont a).abs
    have ib (i : ℕ) : Integrable (fun p => density x t z j i p / radius z i) round :=
      (density_int x t z j i).div_const _
    have main := integral_mono (integrable_finsetSum Finset.univ (fun a _ => ia a))
      ((integrable_finsetSum (Finset.range (j+1)) (fun i _ => ib i)).const_mul B) h.remainder
    rw [integral_finsetSum _ (fun a _ => ia a),integral_const_mul,
      integral_finsetSum _ (fun i _ => ib i)] at main
    simp_rw [fun i => density_part x t z j i hz] at main
    exact main

end Thomson.DyadicGeo.LocalFields

end
