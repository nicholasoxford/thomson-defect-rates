module

public import AtomicGap

@[expose] public section

/-! Recover the mass and pole bound from self-duality and the constant
term at the origin. The angular average is parametrized by one turn. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def Jzero (u : ℝ) := ∫ t in (0:ℝ)..1, cos (u*cos (2*π*t))

theorem Jzero_cont : Continuous Jzero := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0:ℝ)) (s := fun _ : ℝ => (1:ℝ))
    (f := fun u t => cos (u*cos (2*π*t))) _ continuous_const
  unfold Function.uncurry
  fun_prop

theorem Jzero_zero : Jzero 0 = 1 := by simp [Jzero]

theorem Jzero_bound (u : ℝ) : ‖Jzero u‖ ≤ 1 := by
  have h : IntervalIntegrable (fun t => cos (u*cos (2*π*t))) volume 0 1 :=
    (by fun_prop : Continuous (fun t => cos (u*cos (2*π*t)))).intervalIntegrable _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have e := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      (intervalIntegrable_const (c := (-1:ℝ))) h (fun _ _ => neg_one_le_cos _)
    simpa [Jzero] using e
  · have e := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      h (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ => cos_le_one _)
    simpa [Jzero] using e

def massFinite (Φ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun r => r*Φ r) (Ioi (0:ℝ))

def hankel (Φ : ℝ → ℝ) (s : ℝ) :=
  ∫ r in Ioi (0:ℝ), Jzero (s*r)*(r*Φ r)

variable {Φ : ℝ → ℝ}

theorem massFinite.hankel_int (hf : massFinite Φ) (s : ℝ) :
    IntegrableOn (fun r => Jzero (s*r)*(r*Φ r)) (Ioi (0:ℝ)) := by
  exact Integrable.bdd_mul (c := 1) hf
    (Jzero_cont.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
    (Eventually.of_forall (fun _ => Jzero_bound _))

theorem massFinite.hankel_cont (hf : massFinite Φ) : Continuous (hankel Φ) := by
  unfold massFinite IntegrableOn at hf
  exact continuous_of_dominated (F := fun s r => Jzero (s*r)*(r*Φ r))
    (fun s => (Jzero_cont.comp (continuous_const.mul continuous_id')).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (fun s => Eventually.of_forall (fun r => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Jzero_bound _)))
    hf.norm (Eventually.of_forall (fun r =>
      (Jzero_cont.comp (continuous_id'.mul continuous_const)).mul continuous_const))

theorem massFinite.majorize (hf : massFinite Φ) (nn : ∀ r : ℝ, 0 < r → 0 ≤ Φ r) (s : ℝ) :
    hankel Φ s ≤ hankel Φ 0 := by
  apply setIntegral_mono_on (hf.hankel_int s) (hf.hankel_int 0) measurableSet_Ioi
  intro r hr
  rw [zero_mul,Jzero_zero]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (Jzero_bound _))) (mul_nonneg (le_of_lt hr) (nn r hr))

theorem hankel_sub {T Q : ℝ → ℝ} (hp : massFinite Φ) (ht : massFinite T)
    (hq : massFinite Q) (ε s : ℝ) :
    hankel (fun r => Φ r - T r - ε*Q r) s = hankel Φ s - hankel T s - ε*hankel Q s := by
  let F (f : ℝ → ℝ) := fun r => Jzero (s*r)*(r*f r)
  have hi : IntegrableOn (fun r => F Φ r - F T r) (Ioi (0:ℝ)) :=
    Integrable.sub (hp.hankel_int s) (ht.hankel_int s)
  have he : IntegrableOn (fun r => ε*F Q r) (Ioi (0:ℝ)) :=
    Integrable.const_mul (hq.hankel_int s) _
  calc
    _ = ∫ r in Ioi (0:ℝ), (F Φ r - F T r) - ε * F Q r := by
      unfold hankel
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      dsimp [F]
      ring
    _ = _ := by
      rw [integral_sub hi he,integral_sub (hp.hankel_int s) (ht.hankel_int s),
        integral_const_mul]
      rfl

structure Plane (C : ℝ) where
  Φ : ℝ → ℝ
  finite : massFinite Φ
  nn : ∀ r : ℝ, 0 < r → 0 ≤ Φ r
  origin : Tendsto (fun r : ℝ => 1/r - Φ r) (𝓝[>] 0) (𝓝 (C/2))
  dual : ∀ s : ℝ, 0 < s → 1 - s*hankel Φ s = 2*s*Φ (2*s)
  bounds : AtomicBound Φ

variable {C : ℝ}

theorem Plane.reflect (p : Plane C) (r : ℝ) (hr : 0 < r) :
    hankel p.Φ (r/2) = 2 * (1/r - p.Φ r) := by
  have ha := p.dual (r/2) (by positivity)
  rw [show (2:ℝ)*(r/2) = r by ring] at ha
  field_simp
  linarith

theorem Plane.mass (p : Plane C) : hankel p.Φ 0 = C := by
  have hl : Tendsto (fun r : ℝ => hankel p.Φ (r/2)) (𝓝[>] 0) (𝓝 (hankel p.Φ 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Function.comp_def] using ((p.finite.hankel_cont.comp
      (continuous_id'.div_const 2)).continuousAt (x := (0:ℝ))).tendsto
  have hh : Tendsto (fun r : ℝ => hankel p.Φ (r/2)) (𝓝[>] 0) (𝓝 C) := by
    have eq : C = 2*(C/2) := by ring
    apply (show Tendsto (fun r : ℝ => 2*(1/r-p.Φ r)) (𝓝[>] 0) (𝓝 C) from
      by simpa only [← eq] using p.origin.const_mul 2).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (p.reflect r hr).symm
  exact tendsto_nhds_unique hl hh

theorem Plane.maximal (p : Plane C) (s : ℝ) : hankel p.Φ s ≤ C :=
  (p.finite.majorize p.nn s).trans p.mass.le

theorem Plane.pole (p : Plane C) (r : ℝ) (hr : 0 < r) :
    1/r - C/2 ≤ p.Φ r := by
  linarith only [p.reflect r hr,p.maximal (r/2)]

theorem Plane.deficit (p : Plane C) : ∃ P : Deficit C, P.Φ = p.Φ := by
  obtain ⟨β,bp,quad⟩ := atomic_gap p.bounds
  exact ⟨⟨p.Φ,β,bp,p.nn,p.pole,quad⟩,rfl⟩

end Thomson.Email
