module

public import AtlasArea
public import AtlasScales
public import AtlasDisk

@[expose] public section

/-!
# Finite covering data for the surface atlas

At probe radius 4^j, the neighborhood of the short cuts has a cover
of order R/4^j. For the k-th family of seams, count the individual
ends at fine resolution and cover the whole edge at coarse resolution.
The better of these two covers at each scale suffices.
-/
noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory Set RoundCenter
attribute [local instance] sphereMeas sphereBorel

def SmallDepth (n : ℕ) (d : Center → ℝ) (j : ℕ) :=
  {z | d z < min (√(radius n)) ((4:ℝ)^j)}

def CoverAt (n : ℕ) (j : ℕ) (U : Set Center) (B : ℝ) : Prop :=
  ∃ s : Finset Center, s.card ≤ B ∧ U ⊆ ⋃ p ∈ s, diskAt n (4^j) p

structure TubeCover (n : ℕ) (d : Center → ℝ) (C : ℝ) (j K : ℕ) where
  cuts : Set Center
  groups : ℕ → Set Center
  subset : SmallDepth n d j ⊆ cuts ∪ ⋃ k ∈ Finset.range K, groups k
  boost : ℕ
  short : CoverAt n (j+boost) cuts ((C * radius n / 4^j)/16^boost)
  seam : ∀ k < K, CoverAt n (j+boost) (groups k)
    (min (C * radius n * (1/2:ℝ)^k) (C * radius n * 2^k / 4^j) / 16^boost)

variable {n j K : ℕ} {C B : ℝ} {U : Set Center} {d : Center → ℝ}

theorem CoverAt.area_bound (h : CoverAt n j U B) (hn : 0 < n) :
    (area n).real U ≤ B * (π*16^j) := by
  obtain ⟨s,card,cover⟩ := h
  have le := cover_mass hn (by positivity) cover
  rw [← pow_mul, Nat.mul_comm j, pow_mul, show (4:ℝ)^2 = 16 by norm_num] at le
  exact le.trans (mul_le_mul_of_nonneg_right card (by positivity))

theorem CoverAt.area_rescaled {m : ℕ} (h : CoverAt n (j+m) U (B/16^m)) (hn : 0 < n) :
    (area n).real U ≤ B * (π*16^j) := by
  refine (h.area_bound hn).trans_eq ?_
  rw [pow_add]
  field_simp

theorem TubeCover.mass (h : TubeCover n d C j K) (hn : 0 < n) (hc : 0 ≤ C) :
    (area n).real (SmallDepth n d j) ≤ 4*(π*C)*radius n*8^j := by
  let : IsFiniteMeasure (area n) := by constructor; simp [area]
  have hr := radius_pos hn
  have pow : (16:ℝ)^j = 4^j * 4^j := by rw [← mul_pow]; norm_num
  have cut : (area n).real h.cuts ≤ π*C*radius n*8^j := by
    refine (h.short.area_rescaled hn).trans ?_
    rw [pow]
    apply le_trans (b := π*C*radius n*4^j)
    · exact le_of_eq (by field_simp)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)


  have family : (∑ k ∈ Finset.range K, (area n).real (h.groups k)) ≤
      3*(π*C)*radius n*8^j := by
    apply tube_total j K (by positivity) hr.le
    · intro k hk
      refine ((h.seam k hk).area_rescaled hn).trans ?_
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ π*16^j)).trans_eq ?_
      ring
    · intro k hk
      refine ((h.seam k hk).area_rescaled hn).trans ?_
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ π*16^j)).trans_eq ?_
      rw [pow]
      field_simp
  refine (measureReal_mono h.subset).trans ((measureReal_union_le _ _).trans ?_)
  have sum := (measureReal_biUnion_finset_le (μ := area n) (Finset.range K) h.groups).trans family
  linarith only [sum,cut]

/-- Once the distance cutoff reaches √R, the set no longer changes.
In particular this asks for no disk counts at arbitrarily large radii. -/
def TubeData (n : ℕ) (d : Center → ℝ) (C : ℝ) : Prop :=
  ∀ j : ℕ, (4:ℝ)^j ≤ max 1 (4*√(radius n)) → ∃ K, Nonempty (TubeCover n d C j K)

theorem TubeData.mass (cover : TubeData n d C) (hn : 0 < n) (hc : 0 ≤ C) (j : ℕ) :
    (area n).real (SmallDepth n d j) ≤ 4*(π*C)*radius n*8^j := by
  induction j with
  | zero =>
    obtain ⟨_,h⟩ := cover 0 (by simp)
    exact h.some.mass hn hc
  | succ j ih =>
    by_cases small : (4:ℝ)^j ≤ √(radius n)
    · obtain ⟨_,h⟩ := cover (j+1)
        (le_max_of_le_right (by rw [pow_succ']; gcongr))
      exact h.some.mass hn hc
    · have prev := le_of_not_ge small
      have next : √(radius n) ≤ (4:ℝ)^(j+1) :=
        prev.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      have eq : SmallDepth n d (j+1) = SmallDepth n d j := by
        simp only [SmallDepth,min_eq_left prev,min_eq_left next]
      rw [eq]
      have hr := radius_pos hn
      exact ih.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) (by positivity))

theorem atlas_area (hn : 0 < n) (hc : 0 ≤ C) (cd : Continuous d) (nd : ∀ z, 0 ≤ d z)
    (cover : TubeData n d C) :
    (∫ z, ((1+d z)^2)⁻¹ ∂area n) ≤ (scale^2 + 16*(4*(π*C)))*radius n := by
  apply area_of_tubes hn cd nd (by positivity : 0 ≤ 4*(π*C))
  exact cover.mass hn hc

end Thomson.Competitor

