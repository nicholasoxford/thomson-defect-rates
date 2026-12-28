module

public import Cumulative
public import StrainCounts
public import StrainFrame

@[expose] public section

/-!
# Capped radial errors and the hexagon counts

The star marking, rim estimate, and angular comparison give an upper
comparison at each fixed small tolerance. The exact tail identity uses
closedness of the radial test, including ties at its sixth distance.
-/
noncomputable section
namespace Thomson
open Filter Topology Real StrainCounts

def cappedErrors (n : ℕ) (x : Ground n) := Cumulative.error x.val

variable {n : ℕ} {t η : ℝ}

theorem radial_eq_tail (x : Ground n) (ht : 0 ≤ t) (cap : t < 1/100000) :
    D (cappedErrors n x) t = R n x t := by
  unfold D cappedErrors R
  rw [← card_failedSites]
  congr 1
  ext i
  rw [Finset.mem_filter, mem_failedSites, ← Cumulative.error_iff ht cap,
    not_le, and_iff_right (Finset.mem_univ i)]

theorem tail_le_hex (x : Ground n) (ht : 0 < t) (cap : t ≤ 1/200000) :
    D (cappedErrors n x) t ≤ K n x t := by
  rw [radial_eq_tail x ht.le (by linarith only [cap])]
  exact radial_le_hex x ht.le

private theorem cutoff_upper : LocalGap.cutoff ≤ 9/10 := by
  have pi₃ : (3:ℝ) ≤ π := by
    have sine := Real.sin_le (show 0 ≤ π/6 by positivity)
    rw [Real.sin_pi_div_six] at sine
    linarith only [sine]
  have root : √3 ≤ (2:ℝ) := by
    rw [Real.sqrt_le_iff]
    norm_num
  have den : (10:ℝ)/3 ≤ LocalGap.spacing := by
    unfold LocalGap.spacing
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    linarith only [pi₃, root]
  unfold LocalGap.cutoff
  rw [div_le_iff₀ LocalGap.spacing_pos]
  linarith only [den]

private theorem radial_cutoff {x : Config n} {i k : Fin n}
    (pass : Radial x t i) (tol : t ≤ 1/1000) (ne : k ≠ i) :
    LocalGap.cutoff ≤ dist (x i) (x k) / spacing n := by
  have pos := Marking.positive_spacing i
  rw [le_div_iff₀ pos]
  exact (mul_le_mul_of_nonneg_right (show LocalGap.cutoff ≤ 1-t by
    linarith only [cutoff_upper, tol]) pos.le).trans (pass.1 k ne)

/-- A potential seventh site need not itself pass. One of the six
passing neighbors would be strictly too close to it. -/
private theorem cycle_hex_of_cyclic {x : Config n} {i : Fin n}
    {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}
    (cycle : FineStar.Cycle x t i y φ) (feas : Feasible x)
    (cyc : Cyclic (x i) (x ∘ y)) (small : spacing n ≤ 1/10)
    (tol : t ≤ 1/1000) (rad : t ≤ η)
    (rim : 125*t + 21*spacing n^2 ≤ η) (top : η ≤ 1/1000) :
    Hexagon x η i := by
  have pos := Marking.positive_spacing i
  have edges (a : Fin 6) : |dist (x i) (x (y a)) - spacing n| ≤ η * spacing n :=
    (cycle.star.radii a).trans (mul_le_mul_of_nonneg_right rad pos.le)
  have sides (a : Fin 6) :
      |dist (x (y a)) (x (y (a+1))) - spacing n| ≤ η * spacing n :=
    (cycle.rim a).trans (mul_le_mul_of_nonneg_right rim pos.le)
  have band (a : Fin 6) :
      99/100 ≤ dist (x i) (x (y a)) / spacing n ∧
      dist (x i) (x (y a)) / spacing n ≤ 101/100 := by
    obtain ⟨lo, hi⟩ := abs_le.mp (edges a)
    rw [le_div_iff₀ pos, div_le_iff₀ pos]
    constructor <;> linarith only [lo, hi, mul_le_mul_of_nonneg_right top pos.le, pos]
  refine ⟨y, cycle.star.inj, cyc, ?_, fun j => ⟨edges j, sides j⟩⟩
  intro k
  constructor
  · rintro ⟨ne, near⟩
    by_contra missing
    have lo := radial_cutoff cycle.star.pass tol ne
    have hi := (div_le_iff₀ pos).mpr near
    obtain ⟨a, θ, θlo, θhi, chord⟩ :=
      Marking.angularComparison_of_feasible feas small top i y k cyc edges sides lo hi
    have close := LocalGap.strict_gap lo hi (band a).1 (band a).2 θlo θhi chord
    have different : k ≠ y a := fun eq => missing ⟨a, eq.symm⟩
    exact close.not_ge (radial_cutoff (cycle.star.neighbors a) tol different)
  · rintro ⟨a, rfl⟩
    exact ⟨cycle.star.other a, (div_le_iff₀ pos).mp
      ((band a).2.trans (by norm_num))⟩

/-- Finite comparison valid on any feasible configuration, with the
curvature correction displayed explicitly. -/
theorem hex_compare_finite {x : Config n} (feas : Feasible x) (ht : 0 ≤ t)
    (small : spacing n ≤ 1/10) (top : 125*t + 21*spacing n^2 ≤ 1/1000) :
    exceptions (Hexagon x (125*t + 21*spacing n^2)) ≤ 7 * exceptions (Radial x t) := by
  have rad : t ≤ 125*t + 21*spacing n^2 := by linarith only [ht, sq_nonneg (spacing n)]
  have tol := rad.trans top
  obtain ⟨size, good⟩ := FineStar.marked_cycles (x := x) feas.2 tol small
  apply exempt_iff.mpr
  refine ⟨_, size, ?_⟩
  intro i hi
  obtain ⟨y, φ, cycle⟩ := good i hi
  exact cycle_hex_of_cyclic cycle feas (cycle_cyclic cycle feas.2 tol small)
    small tol rad le_rfl top

/-- A fixed radial tolerance t allows the curvature correction to be
absorbed as soon as the squared spacing is at most t. -/
theorem hex_compare_at {x : Ground n} (ht : 0 < t) (cap : t ≤ 1/200000)
    (fine : spacing n^2 ≤ t) (le : 146*t ≤ η) :
    K n x η ≤ 7 * D (cappedErrors n x) t := by
  have small : spacing n ≤ 1/10 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [fine, cap]
  have bound : 125*t + 21*spacing n^2 ≤ 146*t := by linarith only [fine]
  rw [radial_eq_tail x ht.le (by linarith only [cap])]
  exact (K_antitone x (bound.trans le)).trans
    (hex_compare_finite x.property.1 ht.le small (by linarith only [bound, cap]))

theorem hex_compare (η : ℝ) (hp : 0 < η) (small : η / 256 ≤ 1/200000) :
    ∀ᶠ n in atTop, ∀ x : Ground n, K n x η ≤ 7 * D (cappedErrors n x) (η/256) := by
  have ht : 0 < η/256 := by positivity
  have vanish : Tendsto spacing atTop (𝓝 0) := by
    unfold spacing
    simpa only [mul_zero] using h_zero.const_mul (√(8*π/√3))
  have sq : Tendsto (fun n => spacing n ^ 2) atTop (𝓝 0) := by
    simpa using vanish.pow 2
  filter_upwards [sq.eventually (ge_mem_nhds ht)] with n fine
  exact fun x => hex_compare_at (x := x) ht small fine (by linarith only [hp])

end Thomson
