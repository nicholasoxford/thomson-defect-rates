module

public import GeoDyadicWeights
public import GeoCollar

@[expose] public section

/-!
# Clearance, marked bands and chart radii

The cap at distance one is built into the minimum, including in the absence
of marks. Thus the same formulas apply to every configuration.
-/

noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct RadialStars Spherical Set Real

variable {n : ℕ} {t z H α : ℝ} {j i : ℕ} {x : Ground n} {p o : Center}

def candidates (x : Ground n) (t : ℝ) (v : Point) :=
  insert (1:ℝ) ((marked x.val t).image (fun i => dist (x.val i) v))

theorem candidates_nonempty (x : Ground n) (t : ℝ) (v : Point) :
    (candidates x t v).Nonempty := ⟨1, Finset.mem_insert_self _ _⟩

def clearance (x : Ground n) (t : ℝ) (v : Point) :=
  (candidates x t v).min' (candidates_nonempty x t v)

theorem clearance_one (x : Ground n) (t : ℝ) (v : Point) : clearance x t v ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem clearance_le (v : Point) {k : Fin n} (hk : k ∈ marked x.val t) :
    clearance x t v ≤ dist (x.val k) v :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))

theorem clearance_cases (x : Ground n) (t : ℝ) (v : Point) :
    clearance x t v = 1 ∨ ∃ k ∈ marked x.val t, clearance x t v = dist (x.val k) v := by
  have a : clearance x t v ∈ candidates x t v := Finset.min'_mem _ _
  rw [candidates,Finset.mem_insert,Finset.mem_image] at a
  exact a.imp_right fun ⟨k,hk,e⟩ => ⟨k,hk,e.symm⟩

theorem le_clearance {v : Point} (hz : z ≤ 1)
    (h : ∀ k ∈ marked x.val t, z ≤ dist (x.val k) v) : z ≤ clearance x t v := by
  rcases clearance_cases x t v with e|⟨k,hk,e⟩
  · exact hz.trans_eq e.symm
  · exact (h k hk).trans_eq e.symm

theorem clearance_lip (x : Ground n) (t : ℝ) : LipschitzWith 1 (clearance x t) := by
  have aux (u v : Point) : clearance x t u ≤ clearance x t v + dist u v := by
    rcases clearance_cases x t v with e|⟨k,hk,e⟩
    · rw [e]
      exact (clearance_one _ _ _).trans (le_add_of_nonneg_right dist_nonneg)
    · rw [e,dist_comm u v]
      exact (clearance_le u hk).trans (dist_triangle _ _ _)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have b := aux v u
  rw [dist_comm v u] at b
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  constructor <;> linarith only [b,aux u v]

theorem field_band (hz : 0 < z) (top : radius z j ≤ 1/8)
    (hi : Active false z j (clearance x t p.val) i) :
    i = j ∨ p ∈ band x t (radius z i) := by
  rcases hi.2.2 with e|u
  · exact Or.inl e
  right
  rcases clearance_cases x t p.val with e|⟨k,hk,e⟩
  · linarith only [e,u,(rmono hz hi.1).trans top]
  apply mem_iUnion₂_of_mem hk
  rw [disk_mem _ _ (rpos hz _).le]
  change dist (x.val k) p.val ≤ _
  linarith only [e,u,rpos hz i]

theorem collar_clear (c : Collar x t H α o) (hn : 0 < n) (hp : 0 ≤ H)
    (hthin : 2*z ≤ 1) (hs : 2*z ≤ H*h n/2)
    (hc : inner ℝ o.val p.val = cos α) : 2*z ≤ clearance x t p.val := by
  have q : dist p.val p.val ≤ H*h n/2 := by
    rw [dist_self]
    exact div_nonneg (mul_nonneg hp (h_pos hn).le) zero_le_two
  exact le_clearance hthin fun k hk => hs.trans ((c p hc p q).1 k hk).le

theorem collar_field_sum (c : Collar x t H α o) (hn : 0 < n) (hp : 0 ≤ H)
    (hz : 0 < z) (hthin : 2*z ≤ 1) (hs : 2*z ≤ H*h n/2)
    (hc : inner ℝ o.val p.val = cos α) (j : ℕ) :
    (fun v => ∑ i ∈ Finset.range (j+1), field (clearance x t) z j i v) =ᶠ[𝓝 p.val]
      fun _ => 1 := by
  have a := cut_on (clearance_lip x t) hz (by linarith only [hthin,hz])
    (collar_clear c hn hp hthin hs hc)
  filter_upwards [a] with v hv
  exact (field_sum _ _ _ _).trans hv

/-- The cap radius does not depend on the active index. -/
def chartRadius (x : Ground n) (t z : ℝ) (j : ℕ) (p : Center) :=
  min (clearance x t p.val) (radius z j) / 8

theorem chart_clear (hz : 0 < z) (base : 32 * h n ≤ z)
    (inner : z/2 < clearance x t p.val)
    (q : Center) (hq : dist p.val q.val ≤ chartRadius x t z j p)
    (k : Fin n) (hk : k ∈ marked x.val t) : 3 * h n ≤ dist (x.val k) q.val := by
  unfold chartRadius at hq
  have tri := dist_triangle (x.val k) q.val p.val
  rw [dist_comm q.val p.val] at tri
  linarith only [base,hz,inner,tri,hq,min_le_left (clearance x t p.val) (radius z j),
    clearance_le p.val hk]

theorem chart_bounds (hz : 0 < z) (inner : z/2 < clearance x t p.val) (j : ℕ) :
    0 < chartRadius x t z j p ∧ chartRadius x t z j p ≤ 1 := by
  unfold chartRadius
  have hc : 0 < clearance x t p.val := by linarith only [hz,inner]
  have hr := rpos hz j
  have b := (min_le_left (clearance x t p.val) (radius z j)).trans (clearance_one x t p.val)
  exact ⟨by positivity,by linarith only [b]⟩

theorem chart_room (hz : 0 < z) (inner : z/2 < clearance x t p.val)
    (hi : Active true z j (clearance x t p.val) i) :
    radius z i / 64 < chartRadius x t z j p := by
  unfold chartRadius
  linarith only [(hi.scale hz inner).1,rpos hz i]

end Thomson.DyadicGeo.ShellMix

