module

public import RadialParts
public import JetRamp

@[expose] public section

/-!
# The tail estimate on a half-line
Integrate separately inside and beyond the ramp. The only boundary
terms at the internal join involve derivatives of orders zero to three.
-/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory Filter Topology
namespace Jet4
variable {a K s R : ℝ} {f : Jet4}

theorem left_flux (f : Jet4) (a s : ℝ) : (f.step a).boundary s a = 0 := by
  obtain ⟨h,i,j,k⟩ := step_left f a
  simp [boundary,flux,op,opD,h,i,j,k]

theorem right_flux (f : Jet4) (a s : ℝ) :
    (f.step a).boundary s (a+1) = f.boundary s (a+1) := by
  obtain ⟨h,i,j,k⟩ := step_right f a
  simp only [boundary,flux,op,opD,h,i,j,k]

theorem joined_bound (ha : 1 ≤ a) (hk : 0 ≤ K) (hs : 0 < s) (top : a+1 ≤ R)
    (smooth : ∀ r, a ≤ r → f.Smooth r) (bd : ∀ r, a ≤ r → f.Bound r (K/r^5)) :
    |(1+s^2)^2 * ((∫ r in a..a+1, wave s r * (r*(f.step a).v r)) +
       ∫ r in a+1..R, wave s r * (r*f.v r)) - f.boundary s R| ≤
      (100000010*K)/a^3 := by
  have le : a ≤ a+1 := le_add_of_nonneg_right zero_le_one
  have first := segment (f := f.step a) ha le (K := 10000000*K) (by positivity) hs
    (fun r hr => step_smooth (smooth r hr.1) a)
    (fun r hr => by rw [mul_div_assoc]; exact step_bound (bd r hr.1) hr.1 hr.2)
  rw [left_flux,sub_zero,right_flux] at first
  have last := segment (f := f) (ha.trans le) top hk hs
    (fun r hr => smooth r (le.trans hr.1))
    (fun r hr => bd r (le.trans hr.1))
  have ap := zero_lt_one.trans_le ha
  have cmp := div_le_div_of_nonneg_left (show 0 ≤ 10*K by positivity)
    (show 0 < a^3 by positivity) (pow_le_pow_left₀ ap.le le 3)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp first,abs_le.mp last,cmp,
    show (100000010*K)/a^3 = 10*(10000000*K)/a^3 + 10*K/a^3 by ring]

end Jet4

variable {Φ : ℝ → ℝ} {n : ℕ} {s R K : ℝ} {f : Jet4}

theorem tail_split (fin : massFinite Φ) (top : √(n:ℝ)+1 ≤ R)
    (eq : ∀ r, √(n:ℝ) ≤ r → f.v r = Φ r) (s : ℝ) :
    (∫ r in (0:ℝ)..R, wave s r * (r*tail Φ n r)) =
    (∫ r in √(n:ℝ)..√(n:ℝ)+1, wave s r * (r*(f.step √(n:ℝ)).v r)) +
       ∫ r in √(n:ℝ)+1..R, wave s r * (r*f.v r) := by
  let a := √(n:ℝ)
  let g (r : ℝ) := wave s r * (r*tail Φ n r)
  have le : a ≤ a+1 := le_add_of_nonneg_right zero_le_one
  have ap : 0 ≤ a := sqrt_nonneg _
  have hi (x y : ℝ) (hp : 0 ≤ x) (hy : x ≤ y) : IntervalIntegrable g volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (((tail_mass fin n).hankel_int s).mono_set (fun _ hr => lt_of_le_of_lt hp hr.1))
  have left : (∫ r in (0:ℝ)..a, g r) = 0 := by
    have e : (∫ r in (0:ℝ)..a, g r) = ∫ _ in (0:ℝ)..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ap] at hr
      simp [g,tail_off (n := n) hr.2]
    simpa using e
  change (∫ r in (0:ℝ)..R, g r) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl ap)
    (hi _ _ ap (le.trans top)),left,zero_add,
     ← intervalIntegral.integral_add_adjacent_intervals (hi _ _ ap le)
    (hi _ _ (ap.trans le) top)]
  congr 1
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le le] at hr
    simp only [g,tail,Jet4.step_val _ hr.1 hr.2,eq r hr.1,a]
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le top] at hr
    simp only [g,tail_eq (n := n) hr.1,eq r (le.trans hr.1)]

theorem tail_limit (fin : massFinite Φ) (hk : 0 ≤ K) (hs : 0 < s)
    (ha : 1 ≤ √(n:ℝ)) (all : ∀ r : ℝ, √(n:ℝ) ≤ r →
      f.v r = Φ r ∧ f.Smooth r ∧ f.Bound r (K/r^5)) :
    |hankel (tail Φ n) s| * (1+s^2)^2 ≤ (100000010*K) * (h n)^3 := by
  have integ : Tendsto (fun R : ℝ => ∫ r in (0:ℝ)..R, wave s r * (r*tail Φ n r))
      atTop (𝓝 (hankel (tail Φ n) s)) :=
    intervalIntegral_tendsto_integral_Ioi _ ((tail_mass fin n).hankel_int s) tendsto_id
  have flux := Jet4.boundary_zero (f := f) (K := K) hs
    ((eventually_ge_atTop (√(n:ℝ))).mono fun r hr => (all r hr).2.2)
  have lim := ((integ.const_mul ((1+s^2)^2)).sub flux).abs
  rw [sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop (√(n:ℝ)+1)] with R top
  rw [tail_split fin top (fun r h => (all r h).1),Thomson.h,inv_pow,← div_eq_mul_inv]
  exact Jet4.joined_bound ha hk hs top (fun r h => (all r h).2.1) (fun r h => (all r h).2.2)

end Thomson.Email
