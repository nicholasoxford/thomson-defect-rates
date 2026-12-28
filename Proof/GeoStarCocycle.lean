module

public import GeoStarChart
public import GeoStarGlue

@[expose] public section

/-!
# Sixth-turn transitions satisfy the cocycle law

At a common point each center has a positive coefficient in its own
triangle. The supporting-plane argument therefore puts all active centers
in every active triangle. We may test two changes of frame on two distinct
central labels, without needing a local injectivity or openness theorem.
-/
noncomputable section
namespace Thomson.DyadicGeo
open FineStar

@[ext]
structure SixthMotion where
  rot : ℂ
  offset : ℂ
  sixth : rot ^ 6 = 1

namespace SixthMotion

def act (A : SixthMotion) (z : ℂ) := A.rot*z + A.offset

instance : Monoid SixthMotion where
  one := ⟨1,0,one_pow _⟩
  mul A B := ⟨A.rot*B.rot,A.rot*B.offset + A.offset,
    by rw [mul_pow,A.sixth,B.sixth,one_mul]⟩
  mul_assoc A B C := by
    apply SixthMotion.ext
    · exact mul_assoc _ _ _
    · change A.rot * B.rot * C.offset + (A.rot * B.offset + A.offset) =
        A.rot * (B.rot * C.offset + B.offset) + A.offset
      ring
  one_mul A := by
    apply SixthMotion.ext
    · exact one_mul _
    · exact (show (1:ℂ) * A.offset + 0 = A.offset by ring)
  mul_one A := by
    apply SixthMotion.ext
    · exact mul_one _
    · exact (show A.rot * 0 + A.offset = A.offset by ring)

@[simp] theorem one_act (z : ℂ) : act 1 z = z := by
  change (1:ℂ)*z + 0 = z
  ring

theorem mul_act (A B : SixthMotion) (z : ℂ) :
    (A*B).act z = A.act (B.act z) := by
  change A.rot*B.rot*z + (A.rot*B.offset + A.offset) =
    A.rot * (B.rot*z + B.offset) + A.offset
  ring

theorem agree {A B : SixthMotion} {z : ℂ} (nz : z ≠ 0) (h : A.act 0 = B.act 0)
    (k : A.act z = B.act z) : A = B := by
  simp only [act,mul_zero,zero_add] at h
  rw [act,act,h] at k
  exact SixthMotion.ext (mul_right_cancel₀ nz (add_right_cancel k)) h

end SixthMotion

def starBall {n : ℕ} (x : Config n) (i : Fin n) : Set Point :=
  {p | ‖p‖ = 1 ∧ dist (x i) p < 7/10*spacing n}

variable {n : ℕ} {x : Config n} {η : ℝ} {I : Type*}
    {v : I → Fin n} {y : I → Fin 6 → Fin n} {φ : I → Fin 6 → ℝ}
    (cycle : ∀ i, Cycle x η (v i) (y i) (φ i))
    (inj : Function.Injective v)
    (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100)

include cycle inj unit tol small in
private theorem pair_motion (i j : I) :
    ∃ A : SixthMotion, (i = j → A = 1) ∧
      ∀ p, p ∈ starBall x (v i) → p ∈ starBall x (v j) →
        Cycle.chart x (v i) (y i) p = A.act (Cycle.chart x (v j) (y j) p) ∧
        ∀ k, p ∈ starBall x (v k) →
          Cycle.label x (v i) (y i) (v k) = A.act (Cycle.label x (v j) (y j) (v k)) := by
  by_cases same : i = j
  · subst j
    exact ⟨1,fun _ => rfl,fun _ _ _ => ⟨(SixthMotion.one_act _).symm,
      fun _ _ => (SixthMotion.one_act _).symm⟩⟩
  by_cases share : ∃ p, p ∈ starBall x (v i) ∧ p ∈ starBall x (v j)
  · obtain ⟨p,hi,hj⟩ := share
    obtain ⟨⟨a,edge⟩,⟨b,rev⟩⟩ := (cycle i).adjacent_of_near (cycle j) unit tol small
      (inj.ne same) hi.1 hi.2.le hj.2.le
    obtain ⟨ξ,t,hξ,move⟩ := (cycle i).chart_motion_of_edge (cycle j) unit (by linarith) edge rev
    refine ⟨⟨ξ,t,hξ⟩,fun h => (same h).elim,?_⟩
    intro q qi qj
    obtain ⟨a',r,hr⟩ := (cycle i).ball_cover unit tol small qi.1 qi.2.le
    obtain ⟨b',s,hs⟩ := (cycle j).ball_cover unit tol small qj.1 qj.2.le
    obtain ⟨labels,chart⟩ := move q a' b' r s hr hs
    refine ⟨chart,?_⟩
    intro k qk
    obtain ⟨d,w,hw⟩ := (cycle k).ball_cover unit tol small qk.1 qk.2.le
    have common := (w.overlap r ((cycle k).caps d) ((cycle i).caps a')).2.1
    exact labels _ (common (v k) (.inl ⟨rfl,hw⟩))
  · exact ⟨1,fun _ => rfl,fun p hi hj => (share ⟨p,hi,hj⟩).elim⟩

include cycle inj unit tol small in
theorem star_transitions :
    ∃ D : I → I → SixthMotion, (∀ i, D i i = 1) ∧
      Cocycles (fun i => starBall x (v i)) D ∧
      ∀ p i j, p ∈ starBall x (v i) → p ∈ starBall x (v j) →
        Cycle.chart x (v i) (y i) p = (D i j).act (Cycle.chart x (v j) (y j) p) := by
  choose D ident good using pair_motion cycle inj unit tol small
  refine ⟨D,fun i => ident i i rfl,?_,fun p i j hi hj => (good i j p hi hj).1⟩
  intro p i j k hi hj hk
  by_cases eq : j = k
  · subst k
    rw [ident j j rfl,mul_one]
  have acts (l : I) (hl : p ∈ starBall x (v l)) :
      (D i j * D j k).act (Cycle.label x (v k) (y k) (v l)) =
        (D i k).act (Cycle.label x (v k) (y k) (v l)) := by
    rw [SixthMotion.mul_act,← (good j k p hj hk).2 l hl,← (good i j p hi hj).2 l hl,
      ← (good i k p hi hk).2 l hl]
  have zero := acts k hk
  rw [(cycle k).label_center] at zero
  obtain ⟨_,⟨a,edge⟩⟩ := (cycle j).adjacent_of_near (cycle k) unit tol small
    (inj.ne eq) hj.1 hj.2.le hk.2.le
  have ne : Cycle.label x (v k) (y k) (v j) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [← edge,(cycle k).norm_label]
    exact Marking.positive_spacing (v k)
  exact SixthMotion.agree ne zero (acts j hj)

end Thomson.DyadicGeo
