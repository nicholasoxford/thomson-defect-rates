module

public import EmailMetrics
public import GoelWitness
public import GoelDistance
public import GoelBoth

@[expose] public section

/-! Exact budget criterion for the simultaneous metric test in the v3
sphere definitions. The comparison and geometry inputs are explicit.
The chord and intrinsic tests share the same six labeled neighbors. -/

noncomputable section
namespace Thomson.Email
open Filter Topology Real Trade

def exceptionsFor (n : ℕ) (x : Ground n) (ε : ℝ) :=
  failedSites (both SCdist x.val ε)

theorem transfer {n : ℕ} (x : Ground n) {ε : ℝ} (pos : 0 < ε)
    (small : spacing n ≤ 1/100) (limit : ε + loss n ≤ 1/10) :
    (exceptionsFor n x (ε+loss n)).card ≤ K n x ε := by
  rw [exceptionsFor,card_failedSites]
  apply exceptions_mono
  intro i good
  exact both_from_hex (fun _ _ hp hq => sc_lower hp hq)
    (fun _ _ hp hq hd => (sc_upper hp hq hd).trans (ENNReal.ofReal_le_ofReal (arc_bounds hp hq).2))
    good x.property.1.2 small pos le_rfl limit

variable {C₀ : ℝ}

theorem sufficient (g : Geometry) (a : BudgetBound C₀) {b : ℕ → ℝ}
    (hb : Tendsto (fun n => b n / √(n:ℝ)) atTop atTop) :
    ∃ ε : ℕ → ℝ, Shrinks ε ∧
      (∀ᶠ n in atTop, ∀ x, ((exceptionsFor n x (ε n)).card:ℝ) ≤ b n) ∧
      ∀ x : ∀ n, Ground n, Witness (fun n => asGoel (x n)) ε
        (fun n => exceptionsFor n (x n) (ε n)) := by
  obtain ⟨δ,shr,_,fit,frac⟩ := (upper g a).sufficient hb
  let ε := fun n => δ n + loss n
  have lim : Tendsto ε atTop (𝓝 0) := by simpa using shr.2.add loss_zero
  have cmp : ∀ᶠ n in atTop, ∀ x, ((exceptionsFor n x (ε n)).card:ℝ) ≤
      (K n x (δ n):ℝ) := by
    filter_upwards [lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10)),
      Flux.small_eventually] with n sm hs
    exact fun x => Nat.cast_le.mpr (transfer x (shr.1 n) hs sm)
  refine ⟨ε,⟨fun n => add_pos_of_pos_of_nonneg (shr.1 n) (by unfold loss; positivity),
    lim⟩,?_,?_⟩
  · filter_upwards [cmp,(eventually_exempt_iff _ _).mpr fit] with n co up
    exact fun x => (co x).trans (up x)
  intro x
  refine ⟨lim,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro t ht
    filter_upwards [cmp,frac t ht] with n co few
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (co (x n)) (by positivity)).trans_lt (few (x n))
  · intro n i hi
    change both SCdist (x n).val (ε n) i
    by_contra failure
    exact hi (mem_failedSites.mpr failure)


def Admissible (x : ∀ n, Ground n) (b : ℕ → ℝ) : Prop :=
  ∃ (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n)),
    Witness (fun n => asGoel (x n)) ε E ∧
    ∀ᶠ n in atTop, ((E n).card:ℝ) ≤ b n

theorem exact_budget (g : Geometry) (a : BudgetBound C₀)
    (x : ∀ n, Ground n) (b : ℕ → ℝ) :
    Admissible x b ↔ Tendsto (fun n => b n / √(n:ℝ)) atTop atTop := by
  constructor
  · rintro ⟨ε,E,pass,le⟩
    refine tendsto_atTop_mono' atTop ?_ (witness_growth g a x pass)
    filter_upwards [le] with n h
    exact div_le_div_of_nonneg_right h (by positivity)
  · intro lim
    obtain ⟨ε,_,enough,good⟩ := sufficient g a lim
    exact ⟨ε,_,good x,enough.mono (fun n h => h (x n))⟩

theorem combined (P : Deficit Triangle.constant)
    (kernels : ∀ᶠ n in atTop, Nonempty (Transfer P n))
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) :
    Claims Triangle.constant ∧
    (∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
      1 < h n * (min (K n x ε) (geodesicCount n x ε) : ℝ) ∧
      h n * (max (K n x ε) (geodesicCount n x ε) : ℝ) ≤ B) ∧
    (∀ η, Shrinks η → ∀ M : ℝ, ∀ᶠ n in atTop, ∀ x : Ground n,
      M < h n * (min (K n x (η n)) (geodesicCount n x (η n)) : ℝ)) ∧
    (∀ (x : ∀ n, Ground n) (b : ℕ → ℝ),
      Admissible x b ↔ Tendsto (fun n => b n / √(n:ℝ)) atTop atTop) := by
  obtain ⟨_,_,cmp⟩ := comparison sphericalModes P kernels cell charts
  have g := DyadicGeo.geometry_of_field field
  exact ⟨conditional P kernels cell charts field,both_fixed g cmp.budget,
    both_vanish g cmp.budget,exact_budget g cmp.budget⟩

end Thomson.Email
