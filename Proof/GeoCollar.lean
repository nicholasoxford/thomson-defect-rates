module

public import GeoReach
public import GeoCapPath
public import CircleArea

@[expose] public section

/-! Coverage of a full collar around each circle used in the period argument.
A single anchor on the circle is enough. This uses the six-site condition
and the separation it implies, with no hypothesis that a mesh covers the sphere. -/
noncomputable section
namespace Thomson.DyadicGeo
open RadialStars Real Set
variable {n : ℕ} {x : Ground n} {t H α : ℝ} {z : Center}

theorem propagate (hn : 0 < n) (small : spacing n ≤ 1/100) (ht : t ≤ 1/1000)
    {s : Set Center} (hs : IsPreconnected s)
    (avoid : ∀ p ∈ s, ∀ i ∈ marked x.val t, 3*h n ≤ dist (x.val i) p.val)
    (anchor : ∃ p ∈ s, ∃ i, dist (x.val i) p.val < 7/10*spacing n) :
    ∀ p ∈ s, ∃ i ∉ marked x.val t, dist (x.val i) p.val < 7/10*spacing n := by
  have b := CircleSix.scale_bounds (n := n)
  have hp := h_pos hn
  exact connected_cover x t hn hs (by linarith only [b.1,hp])
    (fun p h i hi => lt_of_lt_of_le (by linarith only [b.2,hp]) (avoid p h i hi))
    anchor (fun p _ hi => unmarked_voronoi x.property.1.2 small ht hi p.property)

theorem Free.whole (hfree : Free x t H α z) (hn : 0 < n)
    (small : spacing n ≤ 1/100) (ht : t ≤ 1/1000) (hh : 3 ≤ H) :
    ∀ p : Center, inner ℝ z.val p.val = cos α →
      ∃ i ∉ marked x.val t, dist (x.val i) p.val < 7/10*spacing n := by
  have hp := h_pos hn
  obtain ⟨p,i,_,near,angle⟩ := hfree.1
  have b := CircleSix.scale_bounds (n := n)
  exact propagate hn small ht (circle_preconnected z α)
    (fun q hq k hk => (mul_le_mul_of_nonneg_right hh hp.le).trans (hfree.2 q hq k hk).le)
    ⟨p,angle,i,by linarith only [near,b.1,hp]⟩

def Collar (x : Ground n) (t H α : ℝ) (z : Center) : Prop :=
  ∀ p : Center, inner ℝ z.val p.val = cos α →
    ∀ q : Center, dist p.val q.val ≤ H*h n/2 →
      (∀ i ∈ marked x.val t, H*h n/2 < dist (x.val i) q.val) ∧
      ∃ i ∉ marked x.val t, dist (x.val i) q.val < 7/10*spacing n

theorem Free.collar (hfree : Free x t H α z) (hn : 0 < n)
    (small : spacing n ≤ 1/100) (ht : t ≤ 1/1000) (hh : 6 ≤ H)
    (thin : H*h n/2 ≤ 1) : Collar x t H α z := by
  have hp := h_pos hn
  have nn : 0 ≤ H*h n/2 := by
    have : 0 ≤ H := by linarith
    positivity
  intro p hcircle
  obtain ⟨i,_,hi⟩ := hfree.whole hn small ht (by linarith) p hcircle
  have clear (q : Center) (hq : dist p.val q.val ≤ H*h n/2)
      (k : Fin n) (hk : k ∈ marked x.val t) : H*h n/2 < dist (x.val k) q.val := by
    have tri := dist_triangle (x.val k) q.val p.val
    rw [dist_comm q.val p.val] at tri
    linarith only [tri,hq,hfree.2 p hcircle k hk]
  have div : 3*h n ≤ H*h n/2 := by linarith only [mul_le_mul_of_nonneg_right hh hp.le]
  have cov := propagate (x := x) hn small ht (small_cap_connected p nn thin)
    (fun q hq k hk => div.trans (clear q hq k hk).le)
    ⟨p,show dist p.val p.val ≤ H*h n/2 by rwa [dist_self],i,hi⟩
  exact fun q hq => ⟨clear q hq,cov q hq⟩

end Thomson.DyadicGeo

