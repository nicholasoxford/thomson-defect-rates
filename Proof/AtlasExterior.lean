module

public import AtlasPacking
public import AtlasPlanarPacking
public import AtlasRows

@[expose] public section

/-! # Summing the estimates on individual pairs outside the local window -/
noncomputable section
namespace Thomson.Competitor
open Planar Real

variable {n k : ℕ} {D S M T L : ℝ} {q : Cells n k D S} {i : Fin k}

def spacing (q : Cells n k D S) (i j : Fin k) :=
  radius n * dist (q.centers i) (q.centers j)

def outsideCost (D L M : ℝ) := M * (2*π*(2+D)^2) * (L^2+1)

def planeCost (L M : ℝ) := M * 200 * L^2

theorem exterior_sphere (hM : 0 ≤ M) (hL : 0 < L)
    {s : Finset (Fin k)}
    (distances : ∀ j ∈ s, max 1 (depth q i / L) ≤ spacing q i j)
    (bound : ∀ j ∈ s, entry q i j ≤
      M * (((spacing q i j)^4)⁻¹ + (depth q i ^ 2)⁻¹ * ((spacing q i j)^3)⁻¹)) :
    (∑ j ∈ s, entry q i j) ≤ outsideCost D L M / depth q i ^ 2 := by
  let d := depth q i
  let r := max 1 (d/L)
  have h1 : 1 ≤ r := le_max_left _ _
  have hr : 0 < r := zero_lt_one.trans_le h1
  have hd : 0 < d := zero_lt_one.trans_le (q.thick i)
  have est (m : ℕ) (hm : 1 ≤ m) :
      (∑ j ∈ s, ((spacing q i j)^(m+2))⁻¹) ≤ 2*π*(2+D)^2/r^m :=
    q.packing_tail (q.centers i) hm h1 distances
  have e4 := (est 2 (by decide)).trans (div_le_div_of_nonneg_left
    (by positivity) (show 0 < (d / L)^2 by positivity)
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2))
  have e3 := (est 1 (by decide)).trans (div_le_self (by positivity) (by simpa using h1))
  have b := Finset.sum_le_sum bound
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at b
  refine (b.trans (mul_le_mul_of_nonneg_left (add_le_add e4
    (mul_le_mul_of_nonneg_left e3 (inv_nonneg.mpr (sq_nonneg d)))) hM)).trans_eq ?_
  change _ = outsideCost D L M / d^2
  unfold outsideCost
  rw [show depth q i = d from rfl]
  field_simp


theorem exterior_plane {g : Strain} (small : g.norm2 ≤ 1/16) (det : g.det = 1)
    (hM : 0 ≤ M) (hL : 0 < L) {d : ℝ} (hd : 0 < d)
    {s : Set Index}
    (distances : ∀ v ∈ s, max 1 (d/L) ≤ nodeRadius v)
    (bound : ∀ v ∈ s, -(M * (nodeRadius v ^ 4)⁻¹) ≤ term centered g (node v)) :
    -(planeCost L M / d^2) ≤ ∑' v : s, term centered g (node v.val) := by
  obtain ⟨summ,est⟩ := planar_fourth_tail (le_max_left _ _) distances
  have st := (centered_sum small det).summable.subtype s
  have lo := ((summ.mul_left M).neg).tsum_le_tsum
    (fun v : s => bound v.val v.property) st
  rw [tsum_neg,tsum_mul_left] at lo
  refine le_trans (neg_le_neg ?_) lo
  have e := est.trans (div_le_div_of_nonneg_left
    (by positivity) (show 0 < (d/L)^2 by positivity)
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2))
  refine (mul_le_mul_of_nonneg_left e hM).trans_eq ?_
  unfold planeCost
  field_simp

end Thomson.Competitor

