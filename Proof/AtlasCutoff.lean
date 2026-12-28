module

public import AtlasPartial
public import AtlasBlendProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Outer multiplier for a two-sided seam

X is the signed normal and Y the along-edge position on the original
grid. The two normal ramps have transition width w/8, while the two
end ramps have width L. Both ends and both signs use the same unmodified
coordinates. The derivative envelope is independent of the edge length.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Real Set Topology Filter
open scoped ContDiff

def ramp (a b : ℝ) (f : Grid → ℝ) (p : Grid) := smoothTransition (a*f p+b)

def cutoff (w L s : ℝ) (X Y : Grid → ℝ) (p : Grid) :=
  (ramp (8/w) 2 X p * ramp (-(8/w)) 2 X p) *
  (ramp (1/L) (-1) Y p * ramp (-(1/L)) (s/L-1) Y p)

variable {w L s D : ℝ} {X Y : Grid → ℝ} {p : Grid}

private theorem transition_smooth : ContDiff ℝ 3 smoothTransition :=
  @smoothTransition.contDiff 3

theorem ramp_smooth {f : Grid → ℝ} (hf : ContDiff ℝ 3 f) (a b : ℝ) :
    ContDiff ℝ 3 (ramp a b f) :=
  transition_smooth.comp ((hf.const_smul a).add contDiff_const)

theorem cutoff_smooth (hX : ContDiff ℝ 3 X) (hY : ContDiff ℝ 3 Y) (w L s : ℝ) :
    ContDiff ℝ 3 (cutoff w L s X Y) :=
  ((ramp_smooth hX _ _).mul (ramp_smooth hX _ _)).mul
    ((ramp_smooth hY _ _).mul (ramp_smooth hY _ _))

theorem cutoff_one (hw : 0 < w) (hL : 0 < L) (hX : |X p| ≤ w/8)
    (lo : 2*L ≤ Y p) (hi : Y p ≤ s-2*L) : cutoff w L s X Y p = 1 := by
  have a : 1 ≤ 8/w * X p + 2 := by
    field_simp
    linarith only [(abs_le.mp hX).1]
  have b : 1 ≤ -(8/w)*X p + 2 := by
    field_simp
    linarith only [(abs_le.mp hX).2]
  have c : 1 ≤ 1/L*Y p + -1 := by
    field_simp
    linarith only [lo]
  have d : 1 ≤ -(1/L)*Y p + (s/L-1) := by
    field_simp
    linarith only [hi]
  simp only [cutoff,ramp,smoothTransition.one_of_one_le a,smoothTransition.one_of_one_le b,
    smoothTransition.one_of_one_le c,smoothTransition.one_of_one_le d,mul_one]

theorem cutoff_support (hw : 0 < w) (hL : 0 < L) (on : cutoff w L s X Y p ≠ 0) :
    |X p| < w/4 ∧ L < Y p ∧ Y p < s-L := by
  simp only [cutoff,ramp,ne_eq,mul_eq_zero,smoothTransition.zero_iff_nonpos,not_or,not_le] at on
  obtain ⟨⟨a,b⟩,c,d⟩ := on
  field_simp at a b c d
  rw [abs_lt]
  exact ⟨⟨by linarith only [a],by linarith only [b]⟩,by linarith only [c],by linarith only [d]⟩

theorem cutoff_plateau (hX : Continuous X) (hY : Continuous Y)
    (hw : 0 < w) (hL : 0 < L) (inside : |X p| < w/8)
    (lo : 2*L < Y p) (hi : Y p < s-2*L) :
    cutoff w L s X Y =ᶠ[𝓝 p] fun _ => 1 := by
  filter_upwards [hX.abs.continuousAt.eventually (gt_mem_nhds inside),
    hY.continuousAt.eventually (lt_mem_nhds lo),hY.continuousAt.eventually (gt_mem_nhds hi)]
    with q small l u
  exact cutoff_one hw hL (le_of_lt small) (le_of_lt l) (le_of_lt u)

theorem cutoff_off (hX : Continuous X) (hY : Continuous Y)
    (hw : 0 < w) (hL : 0 < L)
    (outside : ¬ (|X p| ≤ w/4 ∧ L ≤ Y p ∧ Y p ≤ s-L)) :
    cutoff w L s X Y =ᶠ[𝓝 p] fun _ => 0 := by
  have closed : IsClosed {z : Grid | |X z| ≤ w/4 ∧ L ≤ Y z ∧ Y z ≤ s-L} :=
    (isClosed_le hX.abs continuous_const).inter
      ((isClosed_le continuous_const hY).inter (isClosed_le hY continuous_const))
  filter_upwards [closed.isOpen_compl.mem_nhds (show p ∈ _ from outside)] with q hq
  by_contra active
  obtain ⟨a,b,c⟩ := cutoff_support hw hL active
  exact hq ⟨a.le,b.le,c.le⟩

theorem cutoff_off_deriv (hX : Continuous X) (hY : Continuous Y)
    (hw : 0 < w) (hL : 0 < L)
    (outside : ¬ (|X p| ≤ w/4 ∧ L ≤ Y p ∧ Y p ≤ s-L))
    (f : Grid → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => cutoff w L s X Y z * f z) p = 0 := by
  have flat : (fun z => cutoff w L s X Y z * f z) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [cutoff_off hX hY hw hL outside] with q eq
    rw [eq,zero_mul]
  rw [(flat.iteratedFDeriv ℝ k).eq_of_nhds]
  rcases eq_or_ne k 0 with rfl|ne
  · exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero,norm_zero])
  · rw [iteratedFDeriv_const_of_ne ne,Pi.zero_apply]

private theorem transition_bounded (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ k smoothTransition y‖ ≤ C := by
  by_cases h : k = 0
  · subst k
    refine ⟨1,zero_lt_one,fun y => ?_⟩
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  have sm : ContDiff ℝ k smoothTransition := @smoothTransition.contDiff k
  obtain ⟨C,bound⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    sm.continuous_iteratedFDeriv'.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun y => ?_⟩
  have flat {a : ℝ} (eq : smoothTransition =ᶠ[𝓝 y] fun _ => a) :
      ‖iteratedFDeriv ℝ k smoothTransition y‖ ≤ max 1 C := by
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases lt_or_ge y 0 with neg|pos
  · apply flat (a := 0)
    filter_upwards [gt_mem_nhds neg] with z hz
    exact smoothTransition.zero_of_nonpos (le_of_lt hz)
  rcases lt_or_ge 1 y with big|small
  · apply flat (a := 1)
    filter_upwards [lt_mem_nhds big] with z hz
    exact smoothTransition.one_of_one_le (le_of_lt hz)
  exact (bound y ⟨pos,small⟩).trans (le_max_right _ _)

private theorem transition_three :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ 3 → ∀ y : ℝ,
      ‖iteratedFDeriv ℝ k smoothTransition y‖ ≤ C := by
  obtain ⟨A,a,ha⟩ := transition_bounded 0
  obtain ⟨B,b,hb⟩ := transition_bounded 1
  obtain ⟨C,c,hc⟩ := transition_bounded 2
  obtain ⟨D,d,hd⟩ := transition_bounded 3
  refine ⟨A+B+C+D,by positivity,fun k hk y => ?_⟩
  interval_cases k
  · exact (ha y).trans (by linarith only [b,c,d])
  · exact (hb y).trans (by linarith only [a,c,d])
  · exact (hc y).trans (by linarith only [a,b,d])
  · exact (hd y).trans (by linarith only [a,b,c])

def coord_bound (D : ℝ) (f : Grid → ℝ) (p : Grid) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f p‖ ≤ D^i

private theorem affine_bound {f : Grid → ℝ} {a : ℝ} (b : ℝ)
    (hw : 0 < w) (ws : w ≤ 1) (ha : |a| ≤ 8/w) (hf : ContDiff ℝ 3 f)
    (bound : coord_bound D f p) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (a • f + (fun _ => b)) p‖ ≤ (8*(1+|D|)/w)^i := by
  have ds : ContDiffAt ℝ i f p := hf.contDiffAt.of_le (by exact_mod_cast hi)
  have mul : ContDiffAt ℝ i (a • f) p := ds.const_smul a
  rw [iteratedFDeriv_add_apply mul contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp lo),Pi.zero_apply,add_zero,
    iteratedFDeriv_const_smul_apply ds,norm_smul,Real.norm_eq_abs,
    show 8*(1+|D|)/w = 8/w * (1+|D|) by ring,mul_pow]
  have big : 1 ≤ 8/w := (le_div_iff₀ hw).mpr (by linarith only [ws])
  have top : |a| ≤ (8/w)^i := ha.trans (by simpa using pow_le_pow_right₀ big lo)
  have rhs : D^i ≤ (1+|D|)^i := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) i
  exact mul_le_mul top ((bound i lo hi).trans rhs) (norm_nonneg _) (by positivity)

theorem ramp_bound (D : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {w a : ℝ} (b : ℝ) {f : Grid → ℝ} {p : Grid},
      0 < w → w ≤ 1 → |a| ≤ 8/w → ContDiff ℝ 3 f → coord_bound D f p →
      ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k (ramp a b f) p‖ ≤ M/w^k := by
  obtain ⟨C,hC,outer⟩ := transition_three
  refine ⟨6*C*(8*(1+|D|))^3,by positivity,?_⟩
  intro w a b f p hw ws ha hf bound k hk
  have go : ContDiff ℝ 3 (a • f + (fun _ => b)) := (hf.const_smul a).add contDiff_const
  refine (norm_iteratedFDeriv_comp_le transition_smooth go (by exact_mod_cast hk) p
    (C := C) (D := 8*(1+|D|)/w) (fun i hi => outer i (hi.trans hk) _)
    (fun i lo hi => affine_bound b hw ws ha hf bound i lo (hi.trans hk))).trans ?_
  have fac : (k.factorial:ℝ) ≤ 6 := by
    have aux : k.factorial ≤ 6 := Nat.factorial_le hk
    exact_mod_cast aux
  have sl : 1 ≤ 8*(1+|D|) := by linarith only [abs_nonneg D]
  rw [div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right fac hC.le) (pow_le_pow_right₀ sl hk)
    (by positivity) (by positivity)) (by positivity)

private theorem pair_bound {M : ℝ} {f g : Grid → ℝ} (hw : 0 < w)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (df : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f p‖ ≤ M/w^i)
    (dg : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i g p‖ ≤ M/w^i)
    (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun q => f q*g q) p‖ ≤ (8*(M*M))/w^k := by
  refine (product hf hg df dg k hk).trans ?_
  rw [←mul_div_assoc]
  have e : (2:ℝ)^k ≤ 8 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq (by norm_num)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e (mul_self_nonneg _))
    (by positivity)

theorem cutoff_bound (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w L s : ℝ} {X Y : Grid → ℝ} {p : Grid},
      0 < w → w ≤ 1 → w ≤ L → ContDiff ℝ 3 X → ContDiff ℝ 3 Y →
      coord_bound D X p → coord_bound D Y p →
      ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k (cutoff w L s X Y) p‖ ≤ C/w^k := by
  obtain ⟨M,hM,b⟩ := ramp_bound D
  refine ⟨8*((8*(M*M))*(8*(M*M))),by positivity,?_⟩
  intro w L s X Y p hw ws large hX hY x y
  have hL := hw.trans_le large
  have normal : |8/w| ≤ 8/w := (abs_of_pos (by positivity)).le
  have tangent : |1/L| ≤ 8/w := by
    rw [abs_of_pos (by positivity : 0 < 1/L),div_le_div_iff₀ hL hw]
    linarith only [large,hw]
  have nx := b 2 hw ws normal hX x
  have mx := b 2 hw ws (show |-(8/w)| ≤ 8/w by rw [abs_neg]; exact normal) hX x
  have ny := b (-1) hw ws tangent hY y
  have my := b (s/L-1) hw ws (show |-(1/L)| ≤ 8/w by rw [abs_neg]; exact tangent) hY y
  exact pair_bound hw ((ramp_smooth hX _ _).mul (ramp_smooth hX _ _))
    ((ramp_smooth hY _ _).mul (ramp_smooth hY _ _))
    (pair_bound hw (ramp_smooth hX _ _) (ramp_smooth hX _ _) nx mx)
    (pair_bound hw (ramp_smooth hY _ _) (ramp_smooth hY _ _) ny my)

end Thomson.Competitor.Cylinder.Blend

