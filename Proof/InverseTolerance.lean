module

public import EdgeAngles
public import Neighbors

@[expose] public section

/-! An unconditional lower bound for the six-nearest-distance test. -/
noncomputable section
namespace Thomson.Flux
open Real RadialStars FineStar Filter Topology
variable {n : ℕ} {x : Config n} {η : ℝ}

/-- The core finite inequality. No hypothesis of energy or triangulation. -/
theorem radial_cost (unit : ∀ l, ‖x l‖ = 1) (ep : 0 ≤ η)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100) :
    (n:ℝ) * spacing n ^ 2 ≤
      10000000 * (exceptions (Radial x η) : ℝ) * (η + spacing n ^ 2) := by
  let B := marked x η
  let S := Bᶜ
  obtain ⟨size,good⟩ := marked_cycles unit (by linarith : η ≤ 1/1000) (by linarith)
  have all (i : Fin n) : ∃ y φ, i ∈ S → Cycle x η i y φ := by
    by_cases hi : i ∈ S
    · obtain ⟨y,φ,c⟩ := good i (Finset.mem_compl.mp hi)
      exact ⟨y,φ,fun _ => c⟩
    exact ⟨fun _ => i,fun _ => 0,fun h => (hi h).elim⟩
  choose y φ c using all
  let F (i : Fin n) := edge x i (y i)
  have pairs : Partners S y F := by
    intro i hi j hj a e
    obtain ⟨b,e',pair⟩ := (c i hi).matching (c j hj) unit ep tol small a e
    exact ⟨b,e',paired e e' pair⟩
  have bd := balance unit (by linarith : η ≤ 1/1000)
    (show 0 ≤ 40000*(η + spacing n^2) by positivity)
    (fun i hi => (c i hi).star) (fun i hi => edge_upper (c i hi) tol small)
    (fun i hi => edge_lower (c i hi) unit tol small) pairs

  have sz : (Sᶜ.card:ℝ) ≤ 7 * (exceptions (Radial x η) : ℝ) := by
    simp only [S, compl_compl, B]
    exact_mod_cast size
  have hv := bd.trans (mul_le_mul_of_nonneg_right sz (by positivity))
  have p : 0 ≤ (exceptions (Radial x η) : ℝ) := by positivity
  linarith only [hv,mul_nonneg p ep,mul_nonneg p (sq_nonneg (spacing n))]

theorem normalization {n : ℕ} (hn : 0 < n) : (n:ℝ) * spacing n ^ 2 = 8 * π / √3 := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  unfold spacing h
  rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt pos.le]
  field_simp

theorem small_eventually : ∀ᶠ n in atTop, spacing n ≤ 1/100 := by
  have hs : Tendsto spacing atTop (𝓝 0) := by
    unfold spacing
    simpa only [mul_zero] using h_zero.const_mul (√(8 * π / √3))
  exact hs.eventually (ge_mem_nhds (by norm_num))


theorem scaled_cost (unit : ∀ l, ‖x l‖ = 1) (ep : 0 ≤ η)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100) (hn : 0 < n) :
    8 * π / √3 ≤ 10000000 * ((exceptions (Radial x η) : ℝ) / √(n:ℝ)) *
      (√(n:ℝ) * η + (8 * π / √3) * h n) := by
  have b := radial_cost unit ep tol small
  rw [normalization hn] at b
  apply b.trans_eq
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold spacing h
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem negligible {ε : ℕ → ℝ}
    (lim : Tendsto (fun n : ℕ => √(n:ℝ) * ε n) atTop (𝓝 0)) :
    Tendsto (fun n => |ε n|) atTop (𝓝 0) := by
  have he := lim.mul h_zero
  rw [zero_mul] at he
  suffices hε : Tendsto ε atTop (𝓝 0) by simpa using hε.abs
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold h
  field_simp

/-- Uniform divergent count on every sequence of unit point sets, for
every tolerance with √n ε(n) → 0. -/
theorem uniform {ε : ℕ → ℝ}
    (lim : Tendsto (fun n : ℕ => √(n:ℝ) * ε n) atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ (x : Config n), (∀ i, ‖x i‖ = 1) →
      M < (exceptions (Radial x |ε n|) : ℝ) / √(n:ℝ) := by
  have hε : Tendsto (fun n : ℕ => √(n:ℝ) * |ε n|) atTop (𝓝 0) := by
    simpa only [abs_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using lim.abs
  have he := (hε.add (h_zero.const_mul (8*π/√3))).const_mul (10000000*M)
  rw [mul_zero, add_zero, mul_zero] at he
  filter_upwards [small_eventually, eventually_gt_atTop 0,
    (negligible lim).eventually (ge_mem_nhds (show (0:ℝ) < 1/100000 by norm_num)),
    he.eventually (gt_mem_nhds (show 0 < 8*π/√3 by positivity))]
    with n sm hn tol cheap
  intro x unit
  by_contra! bounded
  have hp : 0 ≤ h n := by unfold h; positivity
  exact cheap.not_ge ((scaled_cost unit (abs_nonneg _) tol sm hn).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bounded (by norm_num)) (by positivity)))


theorem exempt_grows {ε : ℕ → ℝ}
    (lim : Tendsto (fun n : ℕ => √(n:ℝ) * ε n) atTop (𝓝 0))
    (x : ∀ n, Config n) (unit : ∀ n i, ‖x n i‖ = 1)
    (s : ∀ n, Finset (Fin n)) {g : ExtendedDistance}
    (pass : ∀ᶠ n in atTop, ∀ i, i ∉ s n → both g (x n) (ε n) i) :
    Tendsto (fun n => ((s n).card : ℝ) / √(n:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [uniform lim M, pass] with n large good
  have sub : exceptions (Radial (x n) |ε n|) ≤ (s n).card :=
    exempt_iff.mpr ⟨s n, le_rfl, fun i hi =>
      (good i hi).radial (abs_nonneg _) (le_abs_self _)⟩
  exact (large _ (unit n)).le.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr sub) (by positivity))

/-- The common-neighbor interpretation, now on the actual minimizing configurations. -/
theorem no_sqrt {ε : ℕ → ℝ}
    (lim : Tendsto (fun n : ℕ => √(n:ℝ) * ε n) atTop (𝓝 0))
    (x : ∀ n, Ground n) (s : ∀ n, Finset (Fin n)) {g : ExtendedDistance}
    (pass : ∀ᶠ n in atTop, ∀ i, i ∉ s n → both g (x n).val (ε n) i)
    (M : ℝ) : ¬ (∀ᶠ n in atTop, ((s n).card : ℝ) ≤ M * √(n:ℝ)) := by
  intro cap
  have div := exempt_grows lim (fun n => (x n).val) (fun n => (x n).property.1.2) s pass
  obtain ⟨n, above, below, hn⟩ :=
    ((div.eventually (eventually_gt_atTop M)).and (cap.and (eventually_gt_atTop 0))).exists
  exact not_lt_of_ge below ((lt_div_iff₀ (by positivity)).mp above)

theorem hex_grows {ε : ℕ → ℝ} (he : ∀ n, 0 ≤ ε n)
    (lim : Tendsto (fun n : ℕ => √(n:ℝ) * ε n) atTop (𝓝 0)) (x : ∀ n, Ground n) :
    Tendsto (fun n => (K n (x n) (ε n) : ℝ) / √(n:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [uniform lim M] with n large
  have bound := large _ (x n).property.1.2
  rw [abs_of_nonneg (he n)] at bound
  exact bound.le.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (radial_le_hex (x n) (he n))) (by positivity))

end Thomson.Flux
