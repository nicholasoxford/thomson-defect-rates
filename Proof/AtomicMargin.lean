module

public import AtomicProfile

@[expose] public section

/-! # Integrating the short-shell margin over the Gaussian parameter
A common lower bound on 1 < u ≤ √2 gives a factor (√2-1)/√π.
Contributions from larger parameters are kept nonnegative. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set Filter Topology

theorem mass_add {f g : ℝ → ℝ} (a : massFinite f) (b : massFinite g) :
    massFinite (fun r => f r + g r) := by
  unfold massFinite
  simp_rw [mul_add]
  exact Integrable.add a b

theorem hankel_add {f g : ℝ → ℝ} (a : massFinite f) (b : massFinite g) (s : ℝ) :
    hankel (fun r => f r + g r) s = hankel f s + hankel g s := by
  unfold hankel
  simp_rw [mul_add]
  exact integral_add (a.hankel_int _) (b.hankel_int _)

namespace AtomicProfile
variable (A : AtomicProfile) {r : ℝ}

theorem integrated (hr : 0 < r) (hi : IntegrableOn (fun u => A.D u r) (Ioi 1)) :
    A.deficiency r = (1/√π) * ∫ u in Ioi (1:ℝ), perWave A.D u r := by
  unfold deficiency core perturb perWave gaussian
  rw [integral_add (core_integrable hr) hi,mul_add]

theorem nonnegative (hr : 0 < r) (hi : IntegrableOn (fun u => A.D u r) (Ioi 1)) :
    0 ≤ A.deficiency r := by
  rw [A.integrated hr hi]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
    (fun u hu => A.positive u hu r hr))

theorem localized (hr : 0 < r) (hi : IntegrableOn (fun u => A.D u r) (Ioi 1))
    {b : ℝ} (low : ∀ u ∈ Ioc (1:ℝ) (√2), b ≤ perWave A.D u r) :
    (1/√π) * ((√2-1)*b) ≤ A.deficiency r := by
  have hw : IntegrableOn (fun u => perWave A.D u r) (Ioi 1) :=
    Integrable.add (core_integrable hr) hi
  have h : 0 < √(2:ℝ)-1 := sub_pos.mpr ((lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by norm_num))
  rw [A.integrated hr hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bound := setIntegral_mono_on ((continuous_const (y := b)).integrableOn_Icc.mono_set (show Ioc (1:ℝ) (√2) ⊆ Icc 1 (√2) from Ioc_subset_Icc_self))
    (hw.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc low
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left h.le,smul_eq_mul] at bound
  refine bound.trans (setIntegral_mono_set hw ?_ (Eventually.of_forall fun _ h => h.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact A.positive u hu r hr

theorem margins (hi : ∀ r : ℝ, 0 < r → IntegrableOn (fun u => A.D u r) (Ioi 1)) :
    AtomicBound A.deficiency := by
  obtain ⟨k,hk,lower⟩ := A.margin
  have h : 0 < √(2:ℝ)-1 := sub_pos.mpr ((lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by norm_num))
  refine ⟨(1/√π) * ((√2-1)*k),by positivity,?_⟩
  intro r hr top
  have get (z w : ℝ) (hz : ∀ u ∈ Ioc (1:ℝ) (√2), k*z*w^2 ≤ perWave A.D u r) :
      1/√π*((√2-1)*k)*z*w^2 ≤ A.deficiency r := by
    convert A.localized hr (hi _ hr) hz using 1
    ring
  refine ⟨fun lo => get _ _ (fun u hu => (lower u hu r hr top).1 lo),
    fun lo up => get _ _ (fun u hu => (lower u hu r hr top).2.1 lo up),
    fun lo up => get _ _ (fun u hu => (lower u hu r hr top).2.2 lo up)⟩

end AtomicProfile
end Thomson.Email
