module

public import GeoStretchWeights

@[expose] public section

/-!
# Quantitative shell bounds

The total divergence is estimated by differentiating the sum as a single
cutoff. When that cutoff varies on an active shell its radius is comparable
to the radius of that shell.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellField
open Real StrainProduct Spherical RoundCenter ShellMix Topology Filter

def Gates (K : ℝ) := ∀ {d : Point → ℝ}, LipschitzWith 1 d →
    ∀ {z : ℝ}, 0 < z → ∀ {j : ℕ}, radius z j ≤ 1 →
    ∀ {p : Center} {i : ℕ}, Active false z j (d p.val) i →
    (∀ b, radius z i * |fderiv ℝ (field d z j i) p.val (generator b p.val)| ≤ K) ∧
    (∀ b, radius z i * |fderiv ℝ (cut d z) p.val (generator b p.val)| ≤ K)

theorem gates : ∃ K, 0 < K ∧ Gates K := by
  obtain ⟨C,hc,g⟩ := weight_bound
  obtain ⟨D,hd,u⟩ := cut_bound
  refine ⟨C+2*D,by positivity,?_⟩
  intro d lip z hz j top p i hi
  have r := rpos hz i
  have ht := first_radius hz top
  constructor
  · intro b
    have x := (g lip hz top false i hi.1 p _ _ (generator_norm b p) (generator_norm b p)
      (generator_perp b _) (generator_perp b _)).1
    rw [mul_comm]
    exact ((le_div_iff₀ r).mp x).trans (by linarith only [hd])
  intro b
  by_cases on : 2*z ≤ d p.val
  · rw [(cut_on lip hz ht on).fderiv_eq,fderiv_const_apply]
    simp only [zero_apply,abs_zero,mul_zero]
    positivity
  have y := (u lip hz ht p _ _ (generator_norm b p) (generator_norm b p)
    (generator_perp b _) (generator_perp b _)).1
  have lo : radius z i ≤ 2*z := (field_scale hi hz).1.le.trans (not_le.mp on).le
  apply (mul_le_mul_of_nonneg_right lo (abs_nonneg _)).trans
  linarith only [(le_div_iff₀ hz).mp y,hc]

variable {n : ℕ} {g : Ground n} {t z K B : ℝ} {j i : ℕ}
  {T : AngularTensor} {p : Center}

theorem density_eq (hz : 0 < z) (top : radius z j ≤ 1/8)
    (act : Active false z j (clearance g t p.val) i) :
    density g t z j i p = aver g t (radius z i) p := by
  unfold density
  split
  · rfl
  rename_i ne
  exact Set.indicator_of_mem ((field_band hz top act).resolve_left ne) _

def scalarBound (K B : ℝ) := 1+(18*K+120)*B

theorem scalarBound_one (hk : 0 ≤ K) (hb : 0 ≤ B) : 1 ≤ scalarBound K B :=
  le_add_of_nonneg_right (by positivity)

theorem Controlled.sizes (h : Controlled T g t z j B) (hz : 0 < z)
    (top : radius z j ≤ 1/8) (hb : 0 ≤ B) (small : Small g t z j B) (hk : 0 ≤ K)
    (der : Gates K) : Sizes (shells (clearance g t) z j T) g t z j (scalarBound K B) := by
  have hd := clearance_lip g t
  have ht : radius z j ≤ 1 := by linarith only [top]
  have nn := zero_le_one.trans (scalarBound_one hk hb)
  have raw (s : ℝ) : (18*K+120)*(B*√s) ≤ scalarBound K B * √s := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have range {i} (hi : i ≤ j) (p : Center) : |field (clearance g t) z j i p.val| ≤ 1 := by
    have e := weight_range false hd hz ht hi p
    exact (abs_of_nonneg e.1).trans_le e.2
  constructor
  · intro i hi p a
    by_cases act : Active false z j (clearance g t p.val) i
    · rw [density_eq hz top act]
      apply ((h p act).size (by positivity) (range hi p) a).trans
      exact (mul_le_mul_of_nonneg_right (by linarith only [hk] : 6 ≤ 18*K+120)
        (by positivity)).trans (raw _)
    · rw [(off_germ hd hz ht hi act T a).eq_of_nhds,abs_zero]
      positivity
  · intro i hi p a
    by_cases act : Active false z j (clearance g t p.val) i
    · rw [density_eq hz top act]
      apply ((h p act).row_le (by positivity) (rpos hz _).le hk
        (weight_three false hd hz j i p) (range hi p) (der hd hz ht act).1 a).trans
      exact raw _
    · have e (b) : rotD b (shells (clearance g t) z j T i (a,b)) p = 0 := by
        rw [rotD_germ (off_germ hd hz ht hi act T _)]
        exact (hasDerivAt_const 0 (0:ℝ)).deriv
      simp only [row,e,Finset.sum_const_zero,abs_zero,mul_zero]
      positivity
  · intro i hi p ne a
    have act : Active false z j (clearance g t p.val) i := by
      by_contra no
      obtain ⟨b,ne⟩ := ne
      exact ne (off_germ hd hz ht hi no T b).eq_of_nhds
    have v := cut_range (clearance g t) hz (first_radius hz ht) p
    rw [density_eq hz top act,divergence_sum (h.regular hz ht hb small)]
    exact ((h p act).row_le (by positivity) (rpos hz _).le hk (cut_three hd hz p)
      ((abs_of_nonneg v.1).trans_le v.2) (der hd hz ht act).2 a).trans (raw _)

def realize (T : AngularTensor) (g : Ground n) (t z : ℝ) (j : ℕ) :=
  build (shells (clearance g t) z j T) j

theorem Controlled.bounds (h : Controlled T g t z j B) (hz : 0 < z)
    (top : radius z j ≤ 1/8) (hb : 0 ≤ B) (small : Small g t z j B) (hk : 0 ≤ K)
    (der : Gates K) : (realize T g t z j).Bounds g t z j (boundConstant (scalarBound K B)) :=
  (h.regular hz (by linarith only [top]) hb small).bounds hz
    (zero_le_one.trans (scalarBound_one hk hb)) (h.sizes hz top hb small hk der)

end Thomson.DyadicGeo.ShellField
