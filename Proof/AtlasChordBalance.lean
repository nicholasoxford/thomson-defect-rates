module

public import AtlasChordSigns

@[expose] public section

/-! # A single uniform endpoint bound on arbitrarily many adjoining intervals -/
noncomputable section
namespace Thomson.Competitor.Cylinder.Chord
open Planar

variable {h W : ℝ} {e : Chord}

def allowance := (250000+31+30*size)
def bound (W h : ℝ) := W*(allowance*h)

theorem Conditions.budget (c : e.Conditions h) (hh : 0 < h)
    (small : 2000*(1+size)^2*h ≤ 1) (hw : e.w ≤ W)
    (up : Bool) {i : Index} (hi : Rounded h (e.aim h up) i) :
    |e.diff (h • node i)| ≤ bound W h := by
  let k := if up then size*h else -(size*h)
  have pos : 0 < size := by unfold size; positivity
  have hk : |k| ≤ size*h := by
    unfold k
    split <;> simp [abs_of_pos hh,abs_of_pos pos,abs_mul]
  have g := c.direction_gain
  have hr := c.secant.1
  obtain ⟨hs,ht⟩ := c.control
  have hc := rounding_loss (K := k) hh hk g.1 hi hr hs ht small
  have lin : |e.r*e.direction.2 + e.coeff*e.direction.1| ≤ 30 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul hr g.2.1 (abs_nonneg _) (by norm_num),
      mul_le_mul hs g.1 (abs_nonneg _) (by norm_num)]
  have term := mul_le_mul hk lin (abs_nonneg _) (by positivity)
  rw [← abs_mul] at term
  rw [reduced,abs_mul,abs_of_pos c.pos,bound]
  have hw' := c.pos.trans_le hw
  refine mul_le_mul hw ?_ (abs_nonneg _) hw'.le
  have id (a b d : ℝ) : |a+b| ≤ |a| + |b-d| + |d| := by
    rw [show a+b = a+(b-d)+d by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  apply (id _ _ (k*(e.r*e.direction.2+e.coeff*e.direction.1))).trans
  unfold allowance
  linarith only [hc,term,c.residual]

theorem edge {N : ℕ} (hh : 0 < h) (hw : 0 < W)
    (small : 2000*(1+size)^2*h ≤ 1) (chain : ℕ → Chord)
    (good : ∀ j < N, (chain j).Conditions h ∧ (chain j).w ≤ W) :
    ∃ pick : ℕ → Index,
      (∀ j < N, ∃ b : Bool, Rounded h ((chain j).aim h b) (pick j)) ∧
      ∀ k ≤ N, |∑ j ∈ Finset.range k, (chain j).diff (h • node (pick j))| ≤ bound W h := by
  let inc (j : ℕ) (i : Index) := (chain j).diff (h • node i)
  have pb : 0 ≤ bound W h := by unfold bound allowance size; positivity
  have up (j : ℕ) (hj : j < N) (i : Index) (hi : Rounded h ((chain j).aim h true) i) :
      0 ≤ inc j i ∧ inc j i ≤ bound W h := by
    obtain ⟨c,w⟩ := good j hj
    exact ⟨(mul_pos c.pos hh).le.trans ((c.signs hh small).1 i hi),
      (abs_le.mp (c.budget hh small w true hi)).2⟩
  have down (j : ℕ) (hj : j < N) (i : Index) (hi : Rounded h ((chain j).aim h false) i) :
      -bound W h ≤ inc j i ∧ inc j i ≤ 0 := by
    obtain ⟨c,w⟩ := good j hj
    exact ⟨(abs_le.mp (c.budget hh small w false hi)).1,
      ((c.signs hh small).2 i hi).trans (neg_nonpos.mpr (mul_pos c.pos hh).le)⟩
  obtain ⟨pick,choices,bd⟩ := rounded_balance hh pb (fun j => (chain j).aim h) inc up down
  exact ⟨pick,fun j hj => ⟨_,choices j hj⟩,bd⟩

end Thomson.Competitor.Cylinder.Chord

