module

public import HoleExpansion
public import DyadicGeoCover
public import Competitor
public import AnalyticEnergyAssembly
public import StrainConclusion

@[expose] public section

/-!
# Joint statement for the three rates

The given planar and curved-surface estimates are hypotheses.
The proof derives the finite error penalty and the cost of a competitor
without assuming a bound on the count or the minimum-energy remainder.
-/
noncomputable section
namespace Thomson.Email
open Real Filter Topology Spherical AnalyticEnergy
open Set (Icc)
open Competitor (Cells Compared)
variable {C : ℝ}

/-- Inputs from the planar problem. -/
structure Deficit (C : ℝ) where
  Φ : ℝ → ℝ
  β : ℝ
  pos : 0 < β
  nonneg : ∀ r : ℝ, 0 < r → 0 ≤ Φ r
  pole : ∀ r : ℝ, 0 < r → 1/r - C/2 ≤ Φ r
  quad : ∀ r : ℝ, 0 < r → r ≤ 6.4 → β*(r-LocalGap.spacing)^2 ≤ Φ r

/-- Data from the compact correction and the Abel transform.
The uniform short-pair lower bound is expressed in scaled arc length. -/
structure Transfer (P : Deficit C) (n : ℕ) where
  W : ℝ → ℝ
  f : ℝ → ℝ
  H : ℝ → ℝ
  cont : ContinuousOn f (Icc (-1) 1)
  chord : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/h n)/h n
  nonneg : ∀ r : ℝ, 0 < r → 0 ≤ W r
  identity : ∀ j, transferredMoment (h n) W j = H (((j:ℝ)+1/2)*h n)
  transform : ∀ s : ℝ, 0 < s → 2*s*P.Φ (2*s) ≤ 1-s*H s
  low : H (h n / 2) ≤ C
  diagonal : f 1 ≤ (C/2+(1/1000000)*(h n)^2)/h n
  small : CircleSix.Gap n W (P.β/2)

theorem spacing_floor : 7/2 < LocalGap.spacing := by
  have lo := (CircleSix.scale_bounds (n := 1)).1
  change 38/10*h 1 ≤ LocalGap.spacing*h 1 at lo
  have := (mul_le_mul_iff_left₀ (h_pos (by decide : 0 < 1))).mp lo
  linarith

/-- Uniform penalty over actual Coulomb ground states. -/
theorem penalty (A : Modes ℕ) (P : Deficit C)
    (kernels : ∀ᶠ n in atTop, Nonempty (Transfer P n)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ x, Trade.cost n x ≤
      D*(1+h n*Trade.remainder C n x) := by
  obtain ⟨c,hc,margin⟩ := uniform_slack P.pos spacing_floor P.pole P.quad
  have hp := P.pos
  refine ⟨CircleSix.coefficient (P.β/2) c, by unfold CircleSix.coefficient; positivity,?_⟩
  filter_upwards [kernels,eventually_gt_atTop 0,
    h_zero.eventually (ge_mem_nhds (show (0:ℝ) < 1/1000 by norm_num))] with n data hn hs
  intro x
  obtain ⟨K⟩ := data
  have h : h n ≤ 1/1000 := hs
  obtain ⟨e,align⟩ := aligned_expansion A x.property.1 hn (by linarith only [h])
    K.cont K.chord K.nonneg K.identity K.transform P.nonneg hc margin K.low K.diagonal
  exact Hole.penalty A x hn (by linarith only [h,(CircleSix.scale_bounds (n := n)).2])
    e align (by positivity) K.small

def Atlas (P : Competitor.Planar.Input C) : Prop :=
  ∃ D S M T : ℝ, 0 ≤ M ∧ 0 ≤ T ∧ 0 ≤ S ∧
    ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (q : Cells n k D S), Compared P q M T

theorem comparison (A : Modes ℕ) (P : Deficit C)
    (kernels : ∀ᶠ n in atTop, Nonempty (Transfer P n))
    (cell : Competitor.Planar.Input C) (charts : Atlas cell) :
    ∃ D G : ℝ, Trade.Comparison C D G := by
  obtain ⟨_,_,_,_,hm,ht,hs,data⟩ := charts
  obtain ⟨G,_,upper⟩ := Competitor.eventual cell hm ht hs data
  obtain ⟨D,hd,p⟩ := penalty A P kernels
  refine ⟨D,G,hd,?_,p⟩
  filter_upwards [upper] with n exists_y
  intro x
  obtain ⟨y,hy,ub⟩ := exists_y
  unfold Trade.remainder
  unfold Kernel.remainder at ub
  linarith only [x.property.2 y hy, ub]


/-- The three asymptotic statements, with a common tolerance across
sites. Every eventual bound is uniform over the minimizing configurations. -/
def Claims (C : ℝ) : Prop :=
  (∃ b G : ℝ, 0 < b ∧ ∀ᶠ (n : ℕ) in atTop, ∀ x, b*(n:ℝ) ≤ Trade.remainder C n x ∧
      Trade.remainder C n x ≤ G*(n:ℝ)) ∧
  (∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → η ≤ τ →
      ∃ B : ℝ, ∀ᶠ n in atTop, ∀ x, 1 < h n * (K n x η : ℝ) ∧
        h n * (K n x η : ℝ) ≤ B) ∧
  (∀ (x : ∀ n, Ground n) (η : ℕ → ℝ), (∀ n, 0 < η n) →
      Tendsto η atTop (𝓝 0) →
      Tendsto (fun n => h n * (K n (x n) (η n) : ℝ)) atTop atTop)

theorem reduce (A : Modes ℕ) (P : Deficit C)
    (kernels : ∀ᶠ n in atTop, Nonempty (Transfer P n))
    (cell : Competitor.Planar.Input C) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : Claims C := by
  obtain ⟨D,G,data⟩ := comparison A P kernels cell charts
  obtain ⟨⟨b,pos,energy⟩,⟨τ,ht,fixed⟩,tol⟩ :=
    Trade.results (DyadicGeo.geometry_of_field field) data
  exact ⟨⟨b,G,pos,energy⟩,⟨τ,ht,fun η hp small => ⟨_,fixed η hp small⟩⟩,tol⟩

end Thomson.Email
