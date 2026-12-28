module

public import GeoBasis
public import GeoSmooth
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Tangential derivatives from local ambient extensions

A local ambient C² extension at every point suffices for two continuous
angular derivatives. The extensions need not agree off the sphere.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology Real Spherical Spherical.Zonal RoundCenter
open scoped RealInnerProductSpace

theorem generator_formula (a : Fin 3) (p : Point) :
    generator a p = (-p (a+1)) • axis a + (p a) • axis (a+1) := by
  ext i
  fin_cases a <;> fin_cases i <;> norm_num [generator,axis,Fin.reduceFinMk] <;> rfl

theorem generator_smooth (a : Fin 3) {n : WithTop ℕ∞} : ContDiff ℝ n (generator a) := by
  have h (i : Fin 3) : ContDiff ℝ n (fun p : Point => p i) := by
    simp_rw [← axis_l]
    exact contDiff_const.inner ℝ contDiff_id
  simp_rw [funext (generator_formula a)]
  exact ((h _).neg.smul contDiff_const).add ((h _).smul contDiff_const)

theorem generator_norm (a : Fin 3) (p : Center) : ‖generator a p.val‖ ≤ 1 := by
  have h := p.property
  have e : ‖p.val‖^2 = (p.val 0)^2 + (p.val 1)^2 + (p.val 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs]
  rw [h,one_pow] at e
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  fin_cases a <;> simp [generator,Real.norm_eq_abs] <;>
    linarith only [e,sq_nonneg (p.val 0),sq_nonneg (p.val 1),sq_nonneg (p.val 2)]

theorem spin_formula (a : Fin 3) (t : ℝ) (x : Point) :
    spin a t x = x + ((cos t - 1)*x a - sin t*x (a+1)) • axis a +
      (sin t*x a + (cos t - 1)*x (a+1)) • axis (a+1) := by
  fin_cases a <;> rfl

theorem spin_zero_vec (a : Fin 3) (x : Point) : spin a 0 x = x := by
  simp [spin_formula]

theorem spin_hasDeriv (a : Fin 3) (x : Point) :
    HasDerivAt (fun t => spin a t x) (generator a x) 0 := by
  simp_rw [spin_formula]
  have c := (hasDerivAt_cos 0).sub_const 1
  have s := hasDerivAt_sin 0
  refine (((hasDerivAt_const 0 x).add (((c.mul_const (x a)).sub
    (s.mul_const (x (a+1)))).smul_const (axis a))).add
    (((s.mul_const (x a)).add (c.mul_const (x (a+1)))).smul_const (axis (a+1)))).congr_deriv ?_
  simp [generator_formula]

theorem spin_tendsto (a : Fin 3) (p : Center) :
    Tendsto (fun t => act (spin a t) p) (𝓝 0) (𝓝 p) := by
  rw [tendsto_subtype_rng]
  have h := (spin_hasDeriv a p.val).continuousAt.tendsto
  rw [spin_zero_vec] at h
  exact h

theorem rotD_germ {p : Center} {f g : Center → ℝ} (h : f =ᶠ[𝓝 p] g) (a : Fin 3) :
    rotD a f p = rotD a g p := (h.comp_tendsto (spin_tendsto a p)).deriv_eq

theorem rotD_ext {p : Center} {f : Point → ℝ} (h : DifferentiableAt ℝ f p.val)
    (a : Fin 3) :
    rotD a (fun q => f q.val) p = fderiv ℝ f p.val (generator a p.val) := by
  have d := spin_hasDeriv a p.val
  have h' : HasFDerivAt f (fderiv ℝ f p.val) (spin a 0 p.val) := by
    rw [spin_zero_vec]
    exact h.hasFDerivAt
  exact (h'.comp_hasDerivAt 0 d).deriv

def Ambient (n : ℕ) (f : Center → ℝ) (p : Center) :=
  ∃ F : Point → ℝ, ContDiffAt ℝ n F p.val ∧ f =ᶠ[𝓝 p] (fun q => F q.val)

namespace Ambient
variable {p : Center} {f g : Center → ℝ} {n : ℕ}

theorem of_le {m : ℕ} (h : Ambient n f p) (hm : m ≤ n) : Ambient m f p := by
  obtain ⟨F,d,e⟩ := h
  exact ⟨F,d.of_le (by exact_mod_cast hm),e⟩

theorem mul (h : Ambient n f p) (k : Ambient n g p) :
    Ambient n (fun q => f q * g q) p := by
  obtain ⟨F,d,e⟩ := h
  obtain ⟨G,d',e'⟩ := k
  exact ⟨fun x => F x * G x,d.mul d',e.mul e'⟩

theorem cont (h : Ambient n f p) : ContinuousAt f p := by
  obtain ⟨F,d,e⟩ := h
  exact (d.continuousAt.comp continuous_subtype_val.continuousAt).congr e.symm

theorem deriv (h : Ambient 1 f p) (a : Fin 3) :
    HasDerivAt (fun t => f (act (spin a t) p)) (rotD a f p) 0 := by
  obtain ⟨F,d,e⟩ := h
  have c : DifferentiableAt ℝ F (spin a 0 p.val) := by
    rw [spin_zero_vec]
    exact d.differentiableAt (by norm_num)
  have d' : DifferentiableAt ℝ (fun t => F (act (spin a t) p).val) 0 :=
    c.comp 0 (spin_hasDeriv a p.val).differentiableAt
  exact (d'.congr_of_eventuallyEq (e.comp_tendsto (spin_tendsto a p))).hasDerivAt

theorem rotate (h : Ambient (n+1) f p) (a : Fin 3) : Ambient n (rotD a f) p := by
  obtain ⟨F,d,e⟩ := h
  refine ⟨fun x => fderiv ℝ F x (generator a x),
    (d.fderiv_right (by simp)).clm_apply (generator_smooth a).contDiffAt,?_⟩
  have d' : ∀ᶠ q : Center in 𝓝 p, ContDiffAt ℝ (↑(n+1 : ℕ)) F q.val :=
    continuous_subtype_val.continuousAt.tendsto.eventually (d.eventually (by simp))
  filter_upwards [d',e.eventuallyEq_nhds] with q hq eq
  rw [rotD_germ eq]
  exact rotD_ext (hq.differentiableAt (by simp)) a

theorem smooth (h : ∀ p, Ambient 1 f p) : SpinC1 f :=
  ⟨continuous_iff_continuousAt.mpr (fun p => (h p).cont),
    fun a => continuous_iff_continuousAt.mpr fun p => ((h p).rotate (n := 0) a).cont,
    fun a p => (h p).deriv a⟩

end Ambient
end Thomson.DyadicGeo
