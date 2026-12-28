module

public import GeoDyadicDistance

@[expose] public section

/-!
# The anchored clear region

A component can have no sites at all. We only admit the components that
have a nearby site. Inside the clear region this is a locally constant
condition by the propagation theorem on small chordal caps.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct RadialStars Spherical Real

def anchored {n : ℕ} (g : Ground n) (p : Center) : Prop :=
  ∃ i, dist (g.val i) p.val < 7/10 * spacing n

def domain {n : ℕ} (g : Ground n) (t z : ℝ) :=
  {p : Center | z/2 < clearance g t p.val ∧ anchored g p}

variable {n : ℕ} {g : Ground n} {z t H α : ℝ} {p o : Center}

theorem anchored_near (hp : anchored g p) : ∀ᶠ q in 𝓝 p, anchored g q := by
  obtain ⟨i,near⟩ := hp
  have c : Continuous (fun q : Center => dist (g.val i) q.val) :=
    continuous_const.dist continuous_subtype_val
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds near)] with q hq
  exact ⟨i,hq⟩

theorem clearance_near (inner : z/2 < clearance g t p.val) :
    ∀ᶠ q : Center in 𝓝 p, z/2 < clearance g t q.val :=
  ((clearance_lip g t).continuous.comp continuous_subtype_val).continuousAt.eventually
    (lt_mem_nhds inner)

theorem domain_near (hp : p ∈ domain g t z) : ∀ᶠ q in 𝓝 p, q ∈ domain g t z :=
  (clearance_near hp.1).and (anchored_near hp.2)

theorem domain_open (g : Ground n) (t z : ℝ) : IsOpen (domain g t z) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => domain_near hp

theorem anchor_constant (hz : 0 < z) (base : 32 * h n ≤ z) (hn : 0 < n)
    (small : spacing n ≤ 1/100) (ht : t ≤ 1/1000) (inner : z/2 < clearance g t p.val) :
    ∀ᶠ q in 𝓝 p, anchored g q ↔ anchored g p := by
  obtain ⟨pos,top⟩ := chart_bounds hz inner 0
  have c : Continuous (fun q : Center => dist p.val q.val) :=
    continuous_const.dist continuous_subtype_val
  have self : dist p.val p.val ≤ chartRadius g t z 0 p := by rw [dist_self]; exact pos.le
  filter_upwards [c.continuousAt.eventually (ge_mem_nhds
    (show dist p.val p.val < chartRadius g t z 0 p by rw [dist_self]; exact pos))] with q hq
  have prop := propagate (x := g) hn small ht (small_cap_connected p pos.le top)
    (chart_clear hz base inner)
  constructor
  · intro a
    obtain ⟨i,_,hi⟩ := prop ⟨q,hq,a⟩ p self
    exact ⟨i,hi⟩
  · intro a
    obtain ⟨i,_,hi⟩ := prop ⟨p,self,a⟩ q hq
    exact ⟨i,hi⟩

theorem domain_constant (hz : 0 < z) (base : 32 * h n ≤ z) (hn : 0 < n)
    (small : spacing n ≤ 1/100) (ht : t ≤ 1/1000) (inner : z/2 < clearance g t p.val) :
    ∀ᶠ q in 𝓝 p, q ∈ domain g t z ↔ p ∈ domain g t z := by
  filter_upwards [clearance_near inner,anchor_constant hz base hn small ht inner] with q h a
  exact ⟨fun b => ⟨inner,a.mp b.2⟩,fun b => ⟨h,a.mpr b.2⟩⟩

theorem collar_domain (c : Collar g t H α o) (hz : 0 < z) (thin : 2*z ≤ 1)
    (hs : 2*z ≤ H*h n/2) (on : inner ℝ o.val p.val = cos α) :
    p ∈ domain g t z := by
  have self : dist p.val p.val ≤ H*h n/2 := by rw [dist_self]; linarith only [hs,hz]
  obtain ⟨away,i,_,near⟩ := c p on p self
  exact ⟨lt_of_lt_of_le (by linarith only [hz] : z/2 < 2*z)
    (le_clearance thin fun k hk => hs.trans (away k hk).le),i,near⟩

theorem free_domain (f : Free g t H α o) (hn : 0 < n) (small : spacing n ≤ 1/100)
    (ht : t ≤ 1/1000) (hh : 3 ≤ H) (hz : 0 < z) (thin : 2*z ≤ 1)
    (hs : 2*z ≤ H*h n) (on : inner ℝ o.val p.val = cos α) :
    p ∈ domain g t z := by
  obtain ⟨i,_,near⟩ := f.whole hn small ht hh p on
  exact ⟨lt_of_lt_of_le (by linarith only [hz] : z/2 < 2*z)
    (le_clearance thin fun k hk => hs.trans (f.2 p on k hk).le),i,near⟩

end Thomson.DyadicGeo.ShellMix
