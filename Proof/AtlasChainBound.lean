module

public import AtlasChainScale
public import AtlasSubdivision

@[expose] public section

/-!
# A full regularized edge, including outer cutoffs

The estimates are uniform in the number of intervals. Only the
neighboring polynomials and the difference at a nearby tip are needed.
The scale r can be any positive lower bound for w and all tip radii.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Filter Topology

variable {s w L h γ r D : ℝ} {V : Grid → Grid} {H : ℕ → Grid → ℝ} {p : Grid}

structure LocalData (d : Subdivision s w) (γ : ℝ) (V : Grid → Grid)
    (H : ℕ → Grid → ℝ) (p : Grid) (h : ℝ) : Prop where
  piece : ∀ j < d.count, d.start j - w/4 ≤ (V p).1 → (V p).1 ≤ d.finish j + w/4 →
    Control (H j) p (commonCost*h*(2*w)) (2*w)
  tip : ∀ j < d.count-1, |(V p).1 - d.finish j| < w/4 →
    |H (j+1) p - H j p| ≤ 2*commonCost*h*‖((V p).1-d.finish j,(V p).2,γ)‖

def edge (d : Subdivision s w) (L γ : ℝ) (V : Grid → Grid) (H : ℕ → Grid → ℝ) :=
  cutoff w L s (fun z => (V z).2) (fun z => (V z).1) *
    chain (d.count-1) d.finish γ V H

variable (d : Subdivision s w)

theorem edge_smooth (hv : ContDiff ℝ 3 V) (hg : 0 < γ)
    (sm : ∀ j, ContDiff ℝ 3 (H j)) (L : ℝ) : ContDiff ℝ 3 (edge d L γ V H) :=
  (cutoff_smooth hv.snd hv.fst _ _ _).mul (chain_smooth hv hg sm _ _)

theorem edge_support (hw : 0 < w) (hL : 0 < L) (active : edge d L γ V H p ≠ 0) :
    |(V p).2| < w/4 ∧ L < (V p).1 ∧ (V p).1 < s-L := by
  rw [edge,Pi.mul_apply] at active
  exact cutoff_support hw hL (left_ne_zero_of_mul active)

theorem edge_off (hv : Continuous V) (hw : 0 < w) (hL : 0 < L)
    (outside : ¬ (|(V p).2| ≤ w/4 ∧ L ≤ (V p).1 ∧ (V p).1 ≤ s-L)) :
    edge d L γ V H =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [cutoff_off hv.snd hv.fst hw hL outside] with q eq
  rw [edge,Pi.mul_apply,eq,zero_mul]

theorem edge_plateau (hv : Continuous V) (hw : 0 < w) (hL : 0 < L)
    (normal : |(V p).2| < w/8) (lo : 2*L < (V p).1) (hi : (V p).1 < s-2*L) :
    edge d L γ V H =ᶠ[𝓝 p] chain (d.count-1) d.finish γ V H := by
  filter_upwards [cutoff_plateau hv.snd hv.fst hw hL normal lo hi] with q eq
  rw [edge,Pi.mul_apply,eq,one_mul]

theorem tip_separated (hw : 0 < w) (i j : ℕ) (lt : i < j) (hj : j < d.count-1) :
    d.finish i + w ≤ d.finish j := by
  have jle : j < d.count := by omega
  have le : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt lt
  rw [Subdivision.finish,Subdivision.finish,d.formula jle,d.formula (lt.trans jle)]
  linarith only [d.bot,mul_le_mul_of_nonneg_right le (hw.trans_le d.bot).le]

private theorem chosen_interval {x : ℝ} {j : ℕ}
    (left : 0 ≤ x) (right : x ≤ s) (hj : j ≤ d.count-1)
    (lo : ∀ i < j, d.finish i < x)
    (hi : ∀ i, j ≤ i → i < d.count-1 → x ≤ d.finish i) :
    d.start j ≤ x ∧ x ≤ d.finish j := by
  constructor
  · cases j with
    | zero => exact d.initial.le.trans left
    | succ i =>
      rw [←d.consecutive (by omega : i+1 < d.count)]
      exact (lo i (Nat.lt_succ_self _)).le
  · rcases lt_or_eq_of_le hj with hj|hj
    · exact hi j le_rfl hj
    · rw [hj,d.final]
      exact right

private theorem neighboring_pieces (hw : 0 < w)
    (data : LocalData d γ V H p h) {j : ℕ} (hj : j < d.count-1)
    (near : |(V p).1-d.finish j| < w/4) :
    Control (H j) p (commonCost*h*(2*w)) (2*w) ∧
    Control (H (j+1)) p (commonCost*h*(2*w)) (2*w) := by
  have next : j+1 < d.count := by omega
  have here := (d.bounds hw j).2.1
  have there := (d.bounds hw (j+1)).2.1
  have join := d.consecutive next
  obtain ⟨lo,hi⟩ := abs_lt.mp near
  exact ⟨data.piece j (by omega) (by linarith only [here,lo]) (by linarith only [hi]),
    data.piece (j+1) next (by linarith only [lo,join]) (by linarith only [hi,join,there])⟩

/-- Interior estimate. The scale constraint only needs to hold for the
active tip, and is supplied uniformly over all interior tips. -/
theorem chain_bound (D : ℝ) (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ {s w h γ r : ℝ} (d : Subdivision s w)
      {V : Grid → Grid} {H : ℕ → Grid → ℝ} {p : Grid},
      0 < w → w ≤ 1 → 0 ≤ h → 0 < γ → γ ≤ w/4 →
      CoordBounds V p D → (∀ j, ContDiff ℝ 3 (H j)) →
      |(V p).2| ≤ w/4 → 0 ≤ (V p).1 → (V p).1 ≤ s →
      LocalData d γ V H p h → 0 < r → r ≤ w →
      (∀ j < d.count-1, r ≤ ‖((V p).1-d.finish j,(V p).2,γ)‖) →
      TwoScale (chain (d.count-1) d.finish γ V H) p A h w r := by
  obtain ⟨B,b,weight⟩ := weight_control D hD
  have hc := commonCost_pos
  refine ⟨2*commonCost+16*B*commonCost,by positivity,?_⟩
  intro s w h γ r d V H p hw ws hh hg gs hv sm normal left right data hr le radii
  have global := chain_smooth hv.smooth hg sm (d.count-1) d.finish
  rcases pull_form H V hv.smooth.continuous.continuousAt (tip_separated d hw)
    hw hg gs normal with ⟨j,hj,lo,hi,eq⟩|⟨j,hj,near,eq⟩
  · obtain ⟨u,v⟩ := chosen_interval d left right hj lo hi
    have here := data.piece j (by have := d.pos; omega)
      (by linarith only [u,hw]) (by linarith only [v,hw])
    have est := base_estimate here hh hr le
    exact (est.enlarge hh hw.le hr (le_add_of_nonneg_right (by positivity))).transfer global eq
  · obtain ⟨f,g⟩ := neighboring_pieces d hw data hj near
    have small := tip_upper hg gs normal near
    have short : tipRadius (d.finish j) γ (V p) ≤ w := small.trans (by linarith only [hw])
    have wc := weight hv hg (short.trans ws)
    have est := transition_estimate f g wc (data.tip j hj near) hh b.le hr (radii j hj) short
    exact est.transfer global eq

theorem edge_bound (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s w L h γ r : ℝ} (d : Subdivision s w)
      {V : Grid → Grid} {H : ℕ → Grid → ℝ} {p : Grid},
      0 < w → w ≤ 1 → w ≤ L → 0 ≤ h → 0 < γ → γ ≤ w/4 →
      CoordBounds V p D → (∀ j, ContDiff ℝ 3 (H j)) →
      (|(V p).2| ≤ w/4 → L ≤ (V p).1 → (V p).1 ≤ s-L → LocalData d γ V H p h) →
      0 < r → r ≤ w → (∀ j < d.count-1, r ≤ ‖((V p).1-d.finish j,(V p).2,γ)‖) →
      TwoScale (edge d L γ V H) p C h w r := by
  obtain ⟨A,a,inside⟩ := chain_bound D hD
  obtain ⟨B,b,cut⟩ := cutoff_control D
  refine ⟨8*A*B,by positivity,?_⟩
  intro s w L h γ r d V H p hw ws large hh hg gs hv sm data hr le radii
  have hL := hw.trans_le large
  by_cases active : |(V p).2| ≤ w/4 ∧ L ≤ (V p).1 ∧ (V p).1 ≤ s-L
  · obtain ⟨hz,lo,hi⟩ := active
    have k := inside d hw ws hh hg gs hv sm hz (hL.le.trans lo)
      (hi.trans (sub_le_self _ hL.le)) (data hz lo hi) hr le radii
    have g := cut (s := s) hw ws large hv.smooth.snd hv.smooth.fst hv.normal hv.tangent
    exact k.mul_left g hr le a.le b.le hh
  · exact TwoScale.zero_near (edge_smooth d hv.smooth hg sm L)
      (edge_off d hv.smooth.continuous hw hL active) (by positivity) hh hw.le hr

end Thomson.Competitor.Cylinder.Blend

