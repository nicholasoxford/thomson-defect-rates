module

public import GeoForms

@[expose] public section

/-! # Products and sums of fields with continuous rotation derivatives -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical Spherical.Zonal RoundCenter

namespace SpinC1

variable {f g : Center → ℝ}

theorem of_derivative (c : Continuous f) (df : Fin 3 → Center → ℝ)
    (cd : ∀ i, Continuous (df i))
    (d : ∀ i x, HasDerivAt (fun t => f (act (spin i t) x)) (df i x) 0) :
    SpinC1 f := by
  have eq (i) : rotD i f = df i := funext fun p => (d i p).deriv
  exact ⟨c,fun i => (eq i).symm ▸ cd i,fun i p => by rw [eq]; exact d i p⟩

theorem zero : SpinC1 (fun _ => 0) :=
  of_derivative continuous_const (fun _ _ => 0) (fun _ => continuous_const)
    (fun _ _ => hasDerivAt_const 0 0)

theorem add (h : SpinC1 f) (k : SpinC1 g) : SpinC1 (fun p => f p + g p) :=
  of_derivative (h.cont.add k.cont) (fun i p => rotD i f p + rotD i g p)
    (fun i => (h.cont_rotD i).add (k.cont_rotD i))
    (fun i p => (h.deriv i p).add (k.deriv i p))

theorem sub (h : SpinC1 f) (k : SpinC1 g) : SpinC1 (fun p => f p - g p) :=
  of_derivative (h.cont.sub k.cont) (fun i p => rotD i f p - rotD i g p)
    (fun i => (h.cont_rotD i).sub (k.cont_rotD i))
    (fun i p => (h.deriv i p).sub (k.deriv i p))

theorem neg (h : SpinC1 f) : SpinC1 (fun p => -f p) :=
  of_derivative h.cont.neg (fun i p => -rotD i f p)
    (fun i => (h.cont_rotD i).neg) (fun i p => (h.deriv i p).neg)

theorem mul (h : SpinC1 f) (k : SpinC1 g) : SpinC1 (fun p => f p * g p) := by
  refine of_derivative (h.cont.mul k.cont)
    (fun i p => rotD i f p * g p + f p * rotD i g p)
    (fun i => ((h.cont_rotD i).mul k.cont).add (h.cont.mul (k.cont_rotD i))) ?_
  intro i p
  apply ((h.deriv i p).mul (k.deriv i p)).congr_deriv
  simp only [spin_zero]

theorem sum {ι : Type*} {s : Finset ι} {F : ι → Center → ℝ}
    (h : ∀ i ∈ s, SpinC1 (F i)) : SpinC1 (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end SpinC1

end Thomson.DyadicGeo

