module

public import HankelPlane

@[expose] public section

/-! Averaging the cosine transform over directions by Fubini. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

theorem average_swap (s : ℝ) (f : ℝ × ℝ → ℝ) (hf : Integrable f) :
    (∫ t in (0:ℝ)..1, ∫ p : ℝ × ℝ,
      f p * cos ((s*cos (2*π*t))*p.1 + (s*sin (2*π*t))*p.2)) =
    ∫ p : ℝ × ℝ, f p * (∫ t in (0:ℝ)..1,
      cos ((s*cos (2*π*t))*p.1 + (s*sin (2*π*t))*p.2)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let : IsFiniteMeasure μ := by
    constructor
    simp [μ,Real.volume_Ioc]
  let G (t : ℝ) (p : ℝ × ℝ) :=
    cos ((s*cos (2*π*t))*p.1 + (s*sin (2*π*t))*p.2)
  have c : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    fun_prop
  have i : Integrable (Function.uncurry fun t p => f p * G t p) (μ.prod volume) := by
    have hm := (hf.comp_snd μ).bdd_mul (c := 1) c.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
    change Integrable (fun z : ℝ × ℝ × ℝ => f z.2 * G z.1 z.2) (μ.prod volume)
    simpa only [Function.uncurry, mul_comm] using hm
  rw [intervalIntegral.integral_of_le zero_le_one,integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards with p
  rw [intervalIntegral.integral_of_le zero_le_one,integral_const_mul]

end Thomson.Email
