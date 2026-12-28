module

public import AnalyticEnergy
public import ZonalBasis

@[expose] public section

/-! Orthogonality across distinct degrees forces exact reproduction in
each degree. No completeness assumption, spectral basis or a priori
product formula is required. -/
noncomputable section
namespace Thomson.ZonalSelf
open MeasureTheory Real Set Legendre RoundCenter Spherical AnalyticEnergy
attribute [local instance] sphMeas sphBor

def Z (j : ℕ) (p x : Center) := L j (height p x)

def Orth : Prop := ∀ j k : ℕ, ∀ p q : Center, j ≠ k →
    (∫ x, Z j p x * Z k q x ∂round) = 0

theorem cont (j : ℕ) (p : Center) : Continuous (Z j p) :=
  (continuous_L j).comp (height_cont p)

theorem swap (j : ℕ) (p x : Center) : Z j p x = Z j x p := by
  unfold Z height; rw [real_inner_comm]

def cross (j : ℕ) (p : Center) (q : Point) :=
  ∫ x, Z j p x * L j (inner ℝ q x.val) ∂round

theorem cross_cont (j : ℕ) (p : Center) : Continuous (cross j p) := by
  let : CompactSpace Center := compact_sphere
  have h : Continuous (Function.uncurry
      (fun (q : Point) (x : Center) => Z j p x * L j (inner ℝ q x.val))) :=
    ((cont j p).comp continuous_snd).mul ((continuous_L j).comp
      (continuous_fst.inner (continuous_subtype_val.comp continuous_snd)))
  unfold cross
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := round) h isCompact_univ

theorem cross_same (j : ℕ) (p q r : Center) (same : height p q = height p r) :
    cross j p q.val = cross j p r.val := by
  let E := (ℝ ∙ (q.val-r.val))ᗮ.reflection
  have ep : E p.val = p.val := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm,inner_sub_right]
    exact sub_eq_zero.mpr same
  have eq : E q.val = r.val := Submodule.reflection_sub (q.property.trans r.property.symm)
  let f := fun x => Z j p x * Z j r x
  have cp : Continuous f := (cont j p).mul (cont j r)
  have ii := integral_map (μ := round) (invariant E).measurable.aemeasurable cp.aestronglyMeasurable
  rw [(invariant E).map_eq] at ii
  change _ = ∫ x, f x ∂round
  rw [ii]
  apply integral_congr_ae
  filter_upwards with x
  have a : height p (act E x) = height p x := by
    change inner ℝ p.val (E x.val) = _
    exact (congrArg (fun v => inner ℝ v (E x.val)) ep.symm).trans (E.inner_map_map _ _)
  have b : height r (act E x) = height q x := by
    change inner ℝ r.val (E x.val) = _
    exact (congrArg (fun v => inner ℝ v (E x.val)) eq.symm).trans (E.inner_map_map _ _)
  simp only [f,Z,a,b]
  rfl


theorem zonal (j : ℕ) (p : Center) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ q : Center, cross j p q.val = f (height p q) := by
  let e : Point := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by
    change ‖PiLp.single 2 (0 : Fin 3) (1 : ℝ) (β := fun _ => ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  let E := (ℝ ∙ (p.val-e))ᗮ.reflection
  have ep : E p.val = e := Submodule.reflection_sub (p.property.trans he.symm)
  let v : ℝ → Point := fun t => !₂[t, √(1-t^2), 0]
  have cv : Continuous v := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (f := fun t : ℝ => ![t, √(1-t^2), 0]) ?_
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact (continuous_const.sub (continuous_id.pow 2)).sqrt
    · exact continuous_const
  refine ⟨fun t => cross j p (E.symm (v t)),(cross_cont j p).comp
    (E.symm.continuous.comp cv),?_⟩
  intro q
  let t := height p q
  have bt : 0 ≤ 1-t^2 := by
    obtain ⟨lo,hi⟩ := height_bounds p q
    unfold t
    nlinarith
  have unit : ‖E.symm (v t)‖ = 1 := by
    rw [E.symm.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    change ‖(t:ℝ)‖^2 + ‖√(1-t^2)‖^2 + ‖(0:ℝ)‖^2 = _
    simp [Real.norm_eq_abs,sq_abs,sq_sqrt bt]
  apply cross_same j p q ⟨_,unit⟩
  change t = inner ℝ p.val (E.symm (v t))
  rw [← E.inner_map_map,ep,E.apply_symm_apply]
  simp only [e, EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl


theorem orth_cross (orth : Orth) {k j : ℕ} (ne : k ≠ j) (p : Center) :
    (∫ q : Center, Z k p q * cross j p q.val ∂round) = 0 := by
  let f := fun (q x : Center) => Z k p q * (Z j p x * Z j x q)
  have cf : Continuous (Function.uncurry f) := by
    have cc : Continuous (fun t : Center × Center => Z j t.2 t.1) :=
      (continuous_L j).comp ((continuous_subtype_val.comp continuous_snd).inner
        (continuous_subtype_val.comp continuous_fst))
    exact ((cont k p).comp continuous_fst).mul (((cont j p).comp continuous_snd).mul cc)
  let : CompactSpace Center := compact_sphere
  have hi : Integrable (Function.uncurry f) (round.prod round) :=
    integrableOn_univ.mp (cf.continuousOn.integrableOn_compact isCompact_univ)
  have left (q : Center) : Z k p q * cross j p q.val = ∫ x, f q x ∂round := by
    unfold f
    simp_rw [swap j _ q]
    rw [integral_const_mul]
    rfl
  have right (x : Center) : (∫ q, f q x ∂round) = 0 := by
    unfold f
    simp_rw [mul_left_comm (Z k p _) (Z j p x)]
    rw [integral_const_mul, orth _ _ _ _ ne,mul_zero]
  simp_rw [left]
  rw [integral_integral_swap hi]
  simp only [right,integral_zero]


theorem reproduce (orth : Orth)
    (diag : ∀ j : ℕ, ∀ p : Center, (2*(j:ℝ)+1)*(∫ x, Z j p x * Z j p x ∂round) = 1)
    (j : ℕ) (p q : Center) : (2*(j:ℝ)+1) * cross j p q.val = Z j p q := by
  obtain ⟨f,cf,rule⟩ := zonal j p
  let v : ℝ := (2*(j:ℝ)+1)*(∫ x, Z j p x * f (height p x) ∂round)
  have pure (y : Center) : cross j p y.val = v * Z j p y := by
    rw [rule]
    apply sub_eq_zero.mp
    let g : ℝ → ℝ := fun t => f t - v * L j t
    apply moments_unique (z := p) (f := g)
      (cf.sub (continuous_const.mul (continuous_L j))).continuousOn _ (height_bounds p y)
    intro k
    change (∫ x, Z k p x * (f (height p x) - v*Z j p x) ∂round) = 0
    simp_rw [mul_sub, mul_left_comm (Z k p _) v]
    have h1 : Integrable (fun x => Z k p x * f (height p x)) round :=
      integrable ((cont k p).mul (cf.comp (height_cont p)))
    have h2 : Integrable (fun x => v * (Z k p x * Z j p x)) round :=
      (integrable ((cont k p).mul (cont j p))).const_mul v
    rw [integral_sub h1 h2,integral_const_mul]
    by_cases ne : k = j
    · subst k
      unfold v
      linear_combination -(∫ x, Z j p x * f (height p x) ∂round) * diag j p
    · simp_rw [← rule,orth k j p p ne,orth_cross orth ne p,mul_zero,sub_zero]
  have eq : (2*(j:ℝ)+1)*v = 1 := by
    have base : (2*(j:ℝ)+1)*cross j p p.val = 1 := diag j p
    rwa [pure p,show Z j p p = 1 by rw [Z,height_self,L_one],mul_one] at base
  rw [pure,← mul_assoc,eq,one_mul]

theorem kernels (orth : Orth)
    (diag : ∀ j : ℕ, ∀ p : Center, (2*(j:ℝ)+1)*(∫ x, Z j p x * Z j p x ∂round) = 1) :
    ZonalBasis.Reproduces := by
  intro j k p q
  unfold ZonalBasis.kernel
  simp_rw [mul_mul_mul_comm (2*(j:ℝ)+1) _ (2*(k:ℝ)+1), integral_const_mul]
  split
  next same =>
    subst k
    rw [mul_assoc]
    exact congrArg ((2*(j:ℝ)+1)*·) (reproduce orth diag j p q)
  next ne =>
    change _ * (∫ x, Z j p x * Z k q x ∂round) = 0
    rw [orth j k p q ne,mul_zero]

end Thomson.ZonalSelf
