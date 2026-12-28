module

public import GeoKernelDisk
public import GeoKernelMotion
public import GeoGnomonicGreen

@[expose] public section

/-!
# The smoothed strain estimate on an aligned clean cap

The chart, its Lipschitz control, orientation, differential bounds and
the entire pair argument are obtained from the original configuration.
The error integral is taken in normalized spherical area.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Metric Spherical RoundCenter DiskMoment SourceKernel Filter FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def LocalMetric (Y : Development) (p : Center) (r B : ℝ) : Prop :=
  MapGerm Y p.val ∧ ∀ u v w : Point, ⟪p.val,u⟫ = 0 → ⟪p.val,v⟫ = 0 → ⟪p.val,w⟫ = 0 →
    ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    |coeff Y p.val u v - ⟪u,v⟫| + r * |change Y p.val u v w| ≤ B

def diskError {n : ℕ} (g : Ground n) (t : ℝ) (p : Center) (r : ℝ) : ℝ :=
  r^2 + (∫ q in closedBall p (4*r), strain g t q ∂round)/r^2

private theorem cost_reduce {C r E I : ℝ} (hc : 0 < C) (hr : 0 < r)
    (hi : 0 ≤ I) (cost : E ≤ 18000000 * (I + (4*r)^4)) :
    C * (r^2 + E/r^2) ≤ C*5000000000 * (r^2 + I/r^2) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  field_simp
  linarith only [cost,hi,show 0 ≤ r^4 by positivity]

def ControlsCaps (C : ℝ) : Prop :=
  ∀ {n : ℕ} {g : Ground n} {o z : Center} {r s t : ℝ}
    {Y : chordCap z.val s → ℂ} {u : Unmarked g.val t → Fin 6 → Fin n}
    {ψ : Unmarked g.val t → Fin 6 → ℝ} {T : Unmarked g.val t → Unmarked g.val t → SixthMotion},
    Aligned g.val Subtype.val u T (chordCap z.val s) Y →
    (∀ j, Cycle g.val t j.val (u j) (ψ j)) →
    (∀ p ∈ chordCap z.val s, ∃ j : Unmarked g.val t, p ∈ starBall g.val j.val) →
    0 ≤ t → t < 1/100000 → spacing n ≤ 1/100 → h n ≤ 1/1000 → 0 < r → 4*r ≤ 1 →
    (∀ p : Center, dist o.val p.val ≤ 4*r → p.val ∈ chordCap z.val s) →
    LocalMetric (smoothed (capExtension Y) r) o r (C * diskError g t o r)


theorem controls_caps : ∃ C, 0 < C ∧ ControlsCaps C := by
  obtain ⟨C,hc,local_est⟩ := Gnomonic.fixed_disk
  refine ⟨C*5000000000,by positivity,?_⟩
  intro n g o z r s t Y u ψ T hY cycles cover ht top small hs hr rs into
  obtain ⟨F⟩ := Gnomonic.exists_frame o
  obtain ⟨K,hy,lip,hi,hn,hd,hv,cost⟩ :=
    hY.gnomonic_data cycles cover ht top small hs F (by positivity) rs into
  obtain ⟨germ,b⟩ := local_est hr (by linarith only [hr,rs]) F _ _ hy lip hi hn hd hv
  refine ⟨germ,?_⟩
  intro U V W hU hV hW nU nV nW
  exact (b U V W hU hV hW nU nV nW).trans
    (cost_reduce hc hr (integral_nonneg (strain_nonneg g t)) cost)

end Thomson.DyadicGeo

