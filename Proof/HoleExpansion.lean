module

public import HoleSpan
public import HoleMean
public import AnalyticEnergyHoles
public import CirclePenalty

@[expose] public section

/-!
# From the finite probe to the cost of the six nearest distances

The defect statistic and the energy use the original size and radius.
No Delaunay or global covering assumption enters this implication.
-/
noncomputable section
namespace Thomson.Hole
open MeasureTheory Real Set Legendre RoundCenter Spherical AnalyticEnergy
attribute [local instance] holeMeas holeBor
variable {ι : Type} [DecidableEq ι] (M : Modes ι) {n k m : ℕ}

def coeff (z : Center) (n k j : ℕ) : ℝ :=
  ∫ y, L j (height z y) * Q n k (height z y) ∂round

include M in
theorem coeff_eq {a : ℕ → ℝ} (expan : ∀ t, Q n k t =
    ∑ j ∈ Finset.range (m+1), a j * L j t) (z : Center) (j : ℕ) (hj : j ≤ m) :
    (2*(j:ℝ)+1)*coeff z n k j = a j := by
  have gi (i : ℕ) (_ : i ∈ Finset.range (m+1)) :
      Integrable (fun y => a i * (L j (height z y) * L i (height z y))) round :=
    (integrable (((continuous_L j).comp (height_cont z)).mul
      ((continuous_L i).comp (height_cont z)))).const_mul _
  unfold coeff
  simp only [expan, Finset.mul_sum, mul_left_comm (L j _) (a _)]
  rw [integral_finsetSum _ gi,Finset.mul_sum]
  simp only [integral_const_mul,mul_left_comm (2*(j:ℝ)+1) (a _),M.kernel_kernel,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left (Nat.lt_succ_of_le hj)]

include M in
theorem expand (z : Center) (n k : ℕ) (t : ℝ) :
    Q n k t = (∫ y, Q n k (height z y) ∂round) +
      ∑ j ∈ Finset.range (2*k+1), ((2*(j:ℝ)+3)*coeff z n k (j+1))*L (j+1) t := by
  obtain ⟨a,ha⟩ := span_Q n k
  rw [ha t,Finset.sum_range_succ',add_comm]
  congr 1
  · rw [← coeff_eq M ha z 0 (by omega)]
    simp [coeff,L]
  · refine Finset.sum_congr rfl ?_
    intro j hj
    have le := Finset.mem_range.mp hj
    rw [← coeff_eq M ha z (j+1) (by omega),Nat.cast_succ]
    ring

include M in
theorem coeff_bound (z : Center) (hn : 0 < n) (j : ℕ) :
    |coeff z n (cutoff n) j| ≤ 3 := by
  have qc := (continuous_Q n (cutoff n)).comp (height_cont z)
  have lc := (continuous_L j).comp (height_cont z)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (integrable (lc.mul qc).abs) (integrable qc.abs) ?_).trans (l1 M z hn))
  intro y
  change |L j (height z y) * Q n (cutoff n) (height z y)| ≤ |Q n (cutoff n) (height z y)|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_L j (height_bounds z y))


theorem cutoff_bound (hn : 0 < n) (hs : spacing n ≤ 1/100) :
    ((2*cutoff n+1 : ℕ):ℝ) ≤ 2/h n := by
  have hp := h_pos hn
  have bound : (cutoff n : ℝ) ≤ 0.85/h n := Nat.floor_le (by positivity)
  push_cast
  rw [le_div_iff₀ hp]
  linarith only [hs,(CircleSix.scale_bounds (n := n)).1,(le_div_iff₀ hp).mp bound]

theorem negative {t : ℝ} (hn : 0 < n) (far : (305/100*h n)^2 < 2-2*t) :
    Q n (cutoff n) t ≤ 0 := by
  unfold Q
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    (Z_pos _).le
  rw [sub_nonpos,le_div_iff₀ (by norm_num)]
  linarith only [mul_lt_mul_of_pos_right far (show 0 < (n:ℝ) by positivity), Trade.scale_eq hn]

variable {W : ℝ → ℝ} {T c δ : ℝ}


include M in
theorem area {x : Config n} (hx : Feasible x) (hn : 0 < n) (hs : spacing n ≤ 1/100)
    (e : Kernel.Expansion x W T c (2*cutoff n+1))
    (align : ∀ j i k, inner ℝ (e.v j i) (e.v j k) = L (j+1) (inner ℝ (x i) (x k))) :
    (n:ℝ)*round.real (CircleSix.holes x) ≤ 450000/c*Kernel.A x T := by
  let z : Center := ⟨x ⟨0,hn⟩,hx.2 _⟩
  exact holes_bound M (Q := Q n (cutoff n)) (q := fun j => coeff z n (cutoff n) (j+1))
    hx hn e align (cutoff_bound hn hs) (mean_lower M z hn)
    (fun j _ => coeff_bound M z hn (j+1)) (fun t _ => expand M z n (cutoff n) t)
    (fun _ _ => negative hn)

include M in
theorem penalty (x : Ground n) (hn : 0 < n) (hs : spacing n ≤ 1/100)
    (e : Kernel.Expansion x.val W T c (2*cutoff n+1))
    (align : ∀ j i k, inner ℝ (e.v j i) (e.v j k) = L (j+1) (inner ℝ (x.val i) (x.val k)))
    (hd : 0 < δ) (gap : CircleSix.Gap n W δ) :
    Trade.cost n x ≤ CircleSix.coefficient δ c * (1+h n * Trade.remainder T n x) :=
  CircleSix.penalty x hn hs e hd gap (area M x.property.1 hn hs e align)

end Thomson.Hole
