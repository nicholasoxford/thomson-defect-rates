module

public import HoleMeanCore

@[expose] public section

/-! Finite Legendre expansions for the squared window and its linear cutoff. -/
noncomputable section
namespace Thomson.Hole
open Legendre

def Span (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∀ t, f t = ∑ j ∈ Finset.range (k+1), a j * L j t

namespace Span
variable {k m : ℕ} {f g : ℝ → ℝ}

theorem basis (h : m ≤ k) : Span k (L m) := by
  refine ⟨fun j => if m = j then 1 else 0,fun t => ?_⟩
  simp [ite_mul,Finset.mem_range,show m < k+1 by omega]

theorem add (a : Span k f) (b : Span k g) : Span k (fun t => f t + g t) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨fun j => u j + v j,fun t => ?_⟩
  simp only [add_mul,Finset.sum_add_distrib,hu,hv]

theorem scale (a : Span k f) (c : ℝ) : Span k (fun t => c*f t) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨fun j => c*u j,fun t => ?_⟩
  simp only [hu,Finset.mul_sum,mul_assoc]

theorem sum (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (a : ∀ j ∈ s, Span k (F j)) :
    Span k (fun t => ∑ j ∈ s, F j t) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert j s ne ih =>
    simp only [Finset.sum_insert ne]
    exact (a j (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => a i (Finset.mem_insert_of_mem hi)))

theorem mono (a : Span k f) (h : k ≤ m) : Span m f := by
  obtain ⟨u,hu⟩ := a
  rw [funext hu]
  apply sum _ (fun j t => u j * L j t)
  intro j hj
  exact (basis (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h)).scale _

theorem times_t (a : Span k f) : Span (k+1) (fun t => t * f t) := by
  obtain ⟨u,hu⟩ := a
  simp only [hu,Finset.mul_sum]
  apply sum _ (fun j t => t * (u j * L j t))
  intro j hj
  have le := Finset.mem_range.mp hj
  rw [show (fun t => t * (u j * L j t)) = (fun t => u j * (t * L j t)) by
    funext; ring]
  apply scale
  cases j with
  | zero =>
    simp only [L,mul_one]
    exact basis (m := 1) (by omega)
  | succ j =>
    simp only [mul_L]
    exact ((basis (m := j+2) (by omega)).scale _).add ((basis (m := j) (by omega)).scale _)


theorem left_L (a : Span k f) (m : ℕ) : Span (k+m) (fun t => L m t * f t) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [L] using a
  | one => exact a.times_t
  | more m b d =>
    let u : ℝ := (2*m+3)/((m:ℝ)+2)
    let v : ℝ := -((m:ℝ)+1)/(m+2)
    have eq : (fun t => L (m+2) t * f t) =
        (fun t => u*(t*(L (m+1) t*f t)) + v*(L m t*f t)) := by
      funext t
      rw [L]
      unfold u v
      ring
    rw [eq]
    exact (d.times_t.scale u).add ((b.mono (by omega)).scale v)

theorem mul (a : Span m f) (b : Span k g) : Span (k+m) (fun t => f t*g t) := by
  obtain ⟨u,hu⟩ := a
  simp only [hu,Finset.sum_mul,mul_assoc]
  apply sum _ (fun j t => u j * (L j t * g t))
  intro j hj
  have := Finset.mem_range.mp hj
  exact ((b.left_L j).mono (by omega)).scale _

end Span

theorem span_Q (n k : ℕ) : Span (2*k+1) (Q n k) := by
  have a : Span k (F k) := ⟨fun j => (2*(j:ℝ)+1)*p k j,fun _ => rfl⟩
  have b : Span (2*k) (fun t => F k t * F k t) := by rw [two_mul]; exact a.mul a
  let u := (1-2*(n:ℝ)/3.05^2)/Z k
  let v := (2*(n:ℝ)/3.05^2)/Z k
  rw [show Q n k = fun t => u*(F k t*F k t)+v*(t*(F k t*F k t)) by
    funext; unfold Q u v; ring]
  exact ((b.mono (by omega)).scale u).add (b.times_t.scale v)

end Thomson.Hole
