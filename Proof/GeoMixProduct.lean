module

public import GeoMixTests

@[expose] public section

/-! # Pointwise bounds for all four product-rule terms at one scale -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {d : Point → ℝ} {z : ℝ} {i k j : ℕ} {p : Center} {Y : Development}

theorem bump_ceiling (r : ℝ) (x : Point) : |bump r x| ≤ 28/r^2 := by
  have h : max (1-‖x‖^2/r^2) 0 ≤ 1 :=
    max_le (sub_le_self _ (by positivity)) zero_le_one
  rw [bump,positive,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (le_max_right _ _) h)

theorem product_bound {r C A : ℝ} (hr : 0 < r) (hc : 0 < C) (ha : 0 < A)
    {a b b' c x y y' u : ℝ} (h₀ : |a| ≤ 1)
    (h₁ : |b| ≤ A/r) (h₁' : |b'| ≤ A/r) (h₂ : |c| ≤ A/r^2)
    (k₀ : |x| ≤ 28/r^2) (k₁ : |y| ≤ C/r^3) (k₁' : |y'| ≤ C/r^3) (k₂ : |u| ≤ C/r^4) :
    |a*y+b*x| ≤ (C+2*A*C+28*A)/r^3 ∧
    |a*u+b'*y+b*y'+c*x| ≤ (C+2*A*C+28*A)/r^4 := by
  have mul {s t S T : ℝ} (h : |s| ≤ S) (k : |t| ≤ T) : |s*t| ≤ S*T := by
    rw [abs_mul]
    exact mul_le_mul h k (abs_nonneg t) ((abs_nonneg s).trans h)
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add (mul h₀ k₁) (mul h₁ k₀)).trans ?_)
    field_simp
    linarith only [mul_pos ha hc]
  · have q := (abs_add_le _ _).trans (add_le_add (mul h₀ k₂) (mul h₁' k₁))
    have p' := (abs_add_le _ _).trans (add_le_add q (mul h₁ k₁'))
    refine (abs_add_le _ _).trans ((add_le_add p' (mul h₂ k₀)).trans_eq ?_)
    field_simp
    ring

theorem single_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
      ∀ {j : ℕ}, radius z j ≤ 1 → ∀ {k : ℕ}, k ≤ j → ∀ (p : Center) (w v : Point),
      ‖w‖ ≤ 1 → ‖v‖ ≤ 1 → ⟪p.val,w⟫ = 0 → ⟪p.val,v⟫ = 0 → ∀ q : Center,
      |kernelOne (auxiliary d z j k) (width z k) p.val v q| ≤ C/(width z k)^3 ∧
      |kernelTwo (auxiliary d z j k) (width z k) p.val w v q| ≤ C/(width z k)^4 := by
  obtain ⟨C,hc,kernel⟩ := tangent_bounds
  obtain ⟨A,ha,gate⟩ := weight_bound
  refine ⟨C+2*A*C+28*A,by positivity,?_⟩
  intro d hd z hz j ht k hk p w v nw nv hw hv q
  have hr := width_pos hz k
  have hs := (width_le hz hk).trans ht
  obtain ⟨kv,k2⟩ := kernel hr hs p w v nw nv q
  have kw := (kernel hr hs p v w nv nw q).1
  obtain ⟨a,b⟩ := weight_range true hd hz ht hk p
  obtain ⟨dv,dd⟩ := gate hd hz ht true k hk p w v nw nv hw hv
  have dw := (gate hd hz ht true k hk p v w nv nw hv hw).1
  have le := width_le hz (le_refl k)
  have h := div_le_div_of_nonneg_left ha.le hr le
  have t := div_le_div_of_nonneg_left ha.le (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le le 2)
  exact product_bound hr hc ha ((abs_of_nonneg a).le.trans b) (dv.trans h) (dw.trans h)
    (dd.trans t) (bump_ceiling _ (p.val-q.val)) kv kw k2

end Thomson.DyadicGeo.ShellMix

