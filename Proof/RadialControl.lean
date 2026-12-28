module

public import RadialWeight
public import RadialDisk
public import RadialAssembly

@[expose] public section

/-! The normalized radial difference from an entire function
of the squared radius. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set Filter Topology

def rayFamily (K : ℝ → ℂ → ℂ) (q u : ℝ) (z : ℂ) :=
  (waveWeight q (max 1 u) : ℂ) * K u (profileSquare z)

structure RayEnvelope (D : ℝ → ℝ → ℝ) (K : ℝ → ℂ → ℂ) (q : ℝ) : Prop where
  joint : Continuous (Function.uncurry K)
  entire : ∀ u : ℝ, 1 < u → Differentiable ℂ (K u)
  realPart : ∀ u r : ℝ, (rayFamily K q u r).re = D u r
  uniform : ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧ ∀ u : ℝ, 1 < u → ∀ s : ℂ, 0 ≤ s.re →
    ‖K u s‖ ≤ M * exp (-s.re + C * |s.im|)

theorem clamped_weight_cont {q : ℝ} (hq : 0 < q) :
    Continuous (fun u => waveWeight q (max 1 u)) := by
  have ge (u : ℝ) : 1 ≤ (max 1 u)^2 := one_le_pow₀ (le_max_left _ _)
  have z (u : ℝ) := waveZ_pos (ge u)
  have cz : Continuous (fun u : ℝ => waveZ ((max 1 u)^2)) := by
    unfold waveZ
    exact continuous_const.div (by fun_prop) (fun u => (waveZ_den_pos (ge u)).ne')
  have ci : Continuous (fun u : ℝ => 1 / waveZ ((max 1 u)^2)) :=
    continuous_const.div cz (fun u => (z u).ne')
  have ce : Continuous (fun u : ℝ => exp (1 / waveZ ((max 1 u)^2))) :=
    Real.continuous_exp.comp ci
  exact ((continuous_const.mul cz).mul ce).inv₀
    (fun u => (mul_pos (mul_pos hq (z u)) (exp_pos _)).ne')

namespace RayEnvelope
variable {D : ℝ → ℝ → ℝ} {K : ℝ → ℂ → ℂ} {q : ℝ}
  (E : RayEnvelope D K q) (hq : 0 < q)
include E hq

theorem ray_cont : Continuous (Function.uncurry (rayFamily K q)) := by
  have cont : Continuous profileSquare := by unfold profileSquare; fun_prop
  exact (Complex.continuous_ofReal.comp ((clamped_weight_cont hq).comp continuous_fst)).mul
    (E.joint.comp (continuous_fst.prodMk (cont.comp continuous_snd)))

set_option maxHeartbeats 650000 in
theorem spatial : SpatialData D := by
  obtain ⟨M,C,_,_,b⟩ := E.uniform
  refine ⟨?_,fun u => waveWeight q u * M, profileRate, profileRate_pos,
    (waveWeight_int hq).mul_const M,?_⟩
  · have eq : Function.uncurry D =
        fun p : ℝ × ℝ => (rayFamily K q p.1 p.2).re := by
      funext p
      exact (E.realPart _ _).symm
    rw [eq]
    have c : Continuous (fun p : ℝ × ℝ => (p.1, (p.2:ℂ))) :=
      continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
    have h := Complex.continuous_re.comp ((E.ray_cont hq).comp c)
    exact h
  intro u hu r _
  have nn : 0 ≤ radialSquared r := sq_nonneg _
  have key := b u hu (radialSquared r) nn
  simp only [Complex.ofReal_re,Complex.ofReal_im,abs_zero,mul_zero,add_zero] at key
  have rate : radialSquared r = profileRate * r^2 := by
    rw [← rescale_radial,scaled_norm,profileRate]
    ring
  rw [← E.realPart]
  apply (Complex.abs_re_le_norm _).trans
  rw [rayFamily,max_eq_right hu.le,profileSquare_real,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (waveWeight_pos hq hu),← rate,mul_assoc]
  exact mul_le_mul_of_nonneg_left key (waveWeight_pos hq hu).le

theorem analytic : HolomorphicData D := by
  obtain ⟨M,C,hm,hc,b⟩ := E.uniform
  refine ⟨rayFamily K q,fun u => waveWeight q u * M, profileRate / 2,
    half_pos profileRate_pos,(waveWeight_int hq).mul_const M,?_,?_,?_⟩
  · intro z
    exact ((E.ray_cont hq).comp (continuous_id'.prodMk (continuous_const (y := z)))).measurable
  · intro u hu
    have hd : Differentiable ℂ profileSquare := by unfold profileSquare; fun_prop
    exact ((E.entire u hu).comp hd).const_mul _
  filter_upwards [profileSquare_disk hc] with r bound
  intro u hu
  refine ⟨E.realPart _ _,?_⟩
  intro z hz
  obtain ⟨nn,ineq⟩ := bound z hz
  rw [rayFamily,max_eq_right hu.le,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (waveWeight_pos hq hu),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (waveWeight_pos hq hu).le
  exact (b _ hu _ nn).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ineq) hm.le)

end RayEnvelope

def Interpolant.assembled {f g : ℝ → XY → ℝ} {q : ℝ} (I : Interpolant f g q)
    {K : ℝ → ℂ → ℂ} (envelope : RayEnvelope (profiled f g) K q) : AtomicProfile :=
  I.profile (envelope.spatial I.q_pos) (envelope.analytic I.q_pos)

end Thomson.Email

