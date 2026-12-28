module

public import AtlasMixedBox

@[expose] public section

/-! # The perturbed area chart acts between open domains. -/
noncomputable section
namespace Thomson.Competitor.Cylinder.MixedBox
open Set Function
variable (b : MixedBox) {p : ℝ × ℝ}

open Filter Topology

private theorem band {r s : ℝ} {f : ℝ → ℝ → ℝ} (c : BoxFiber r s f)
    {x y : ℝ × ℝ → ℝ} (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (h : |y p| < s ∧ x p ∈ Ioo (f (-r) (y p)) (f r (y p))) :
    ∀ᶠ q in 𝓝 p, |y q| < s ∧ x q ∈ Ioo (f (-r) (y q)) (f r (y q)) := by
  have hr := (abs_of_pos c.pos).le
  have endpt (u : ℝ) (hu : |u| ≤ r) : ContinuousAt (fun q => f u (y q)) p :=
    (c.cross u _ hu h.1.le).choose_spec.1.continuousAt.comp hy
  exact (hy.abs.eventually_lt continuousAt_const h.1).and
    (((endpt (-r) (by rw [abs_neg]; exact hr)).eventually_lt hx h.2.1).and
      (hx.eventually_lt (endpt r hr) h.2.2))

theorem open_source : IsOpen b.source := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have cx : ContinuousAt (fun q : ℝ × ℝ => q.1) p := continuous_fst.continuousAt
  have cy : ContinuousAt (fun q : ℝ × ℝ => q.2 - b.z) p :=
    (continuous_snd.sub continuous_const).continuousAt
  exact (band b.first cx cy ((b.mem_source p).mp hp)).mono fun q h => (b.mem_source q).mpr h

theorem open_target : IsOpen b.target := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have cx : ContinuousAt (fun q : ℝ × ℝ => q.2) p := continuous_snd.continuousAt
  have cy : ContinuousAt (fun q : ℝ × ℝ => q.1) p := continuous_fst.continuousAt
  exact (band b.second cx cy ((b.mem_target p).mp hp)).mono fun q h => (b.mem_target q).mpr h

theorem forward_lipschitz : LipschitzOnWith 448 b.forward b.source :=
  LipschitzOnWith.of_dist_le_mul fun _ hp _ hq => by simpa using b.forward_bound hp hq

theorem backward_lipschitz : LipschitzOnWith 448 b.backward b.target :=
  LipschitzOnWith.of_dist_le_mul fun _ hp _ hq => by simpa using b.backward_bound hp hq

theorem chart_bijective : BijOn b.forward b.source b.target :=
  ⟨fun _ hp => (b.forward_spec hp).1,
   fun _ hp _ hq he => (b.forward_spec hp).2.symm.trans
    ((congrArg b.backward he).trans (b.forward_spec hq).2),
   fun p hp => ⟨b.backward p,(b.backward_spec hp).1,(b.backward_spec hp).2⟩⟩

end Thomson.Competitor.Cylinder.MixedBox

