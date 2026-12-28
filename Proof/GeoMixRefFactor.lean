module

public import GeoMixRefWidth

@[expose] public section

/-!
# Scalar attenuation of the projected reference map

The average of the linear projection has multiplier 1 − width²/16. The
derivatives of the constant part cancel in the weighted average, leaving
the first derivative of the multiplier of order the test radius.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open StrainProduct
open scoped RealInnerProductSpace

def attenuation (d : Point → ℝ) (z : ℝ) (j : ℕ) (p : Center) : ℝ :=
  ∑ k ∈ indices true z j (d p.val), auxiliary d z j k p.val * (1 - (width z k)^2/16)

def slope (d : Point → ℝ) (z : ℝ) (j : ℕ) (p : Center) (v : Point) : ℝ :=
  ∑ k ∈ indices true z j (d p.val),
    fderiv ℝ (auxiliary d z j k) p.val v * (1 - (width z k)^2/16)

variable {d : Point → ℝ} {m : Bool} {z : ℝ} {i j : ℕ} {p : Center}

theorem attenuation_bounds (hd : LipschitzWith 1 d) (hz : 0 < z)
    (ht : radius z j ≤ 1) (hi : Active m z j (d p.val) i) :
    0 ≤ attenuation d z j p ∧ attenuation d z j p ≤ 1 ∧
    |(attenuation d z j p)^2 - 1| ≤ (testWidth z i)^2 := by
  let r := testWidth z i
  let a := attenuation d z j p
  have one := (active_sum hd hz ht p).eq_of_nhds
  have pos (k : ℕ) (hk : k ∈ indices true z j (d p.val)) :
      0 ≤ auxiliary d z j k p.val := (weight_range true hd hz ht (mem_indices.mp hk).1 p).1
  have low : 1 - r^2/16 ≤ a := by
    calc
      _ = ∑ k ∈ indices true z j (d p.val), auxiliary d z j k p.val * (1 - r^2/16) := by
        rw [← Finset.sum_mul,one,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (width_pos hz k).le (width_bounds_any hz hi hk).2 2)
            (by norm_num : (0:ℝ) ≤ 16)) 1) (pos k hk)
  have up : a ≤ 1 := by
    refine le_trans ?_ one.le
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_of_le_one_right (pos k hk)
      (sub_le_self _ (by positivity : 0 ≤ (width z k)^2 / 16))
  have rp : 0 < r := testWidth_pos hz i
  have rs : r ≤ 1 := (testWidth_le hz hi.1).trans ht
  have nn : 0 ≤ a := by linarith only [low,pow_le_one₀ rp.le rs (n := 2)]
  have sq : a^2 ≤ 1 := pow_le_one₀ nn up
  refine ⟨nn,up,?_⟩
  change |a^2-1| ≤ r^2
  rw [abs_of_nonpos (sub_nonpos.mpr sq)]
  linarith only [low,sq_nonneg (a-1),sq_nonneg r]

theorem slope_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
    ∀ {j : ℕ}, radius z j ≤ 1 → ∀ {p : Center} {m : Bool} {i : ℕ},
    Active m z j (d p.val) i → ∀ v : Point, ⟪p.val,v⟫ = 0 → ‖v‖ ≤ 1 →
    |slope d z j p v| ≤ C * testWidth z i := by
  obtain ⟨C,c,b⟩ := weight_bound
  refine ⟨2*C,by positivity,?_⟩
  intro d hd z hz j ht p m i hi v hv nv
  let r := testWidth z i
  let s := indices true z j (d p.val)
  let D (k : ℕ) := fderiv ℝ (auxiliary d z j k) p.val v
  have zero : ∑ k ∈ s, D k = 0 := (active_jet_sums hd hz ht p v v).2.1
  have part (k : ℕ) (hk : k ∈ s) : |D k * ((width z k)^2 / 16)| ≤ C * r := by
    have bd : |D k| ≤ C / radius z k :=
      (b hd hz ht true k (mem_indices.mp hk).1 p v v nv nv hv hv).1
    have small : width z k ≤ r := (width_bounds_any hz hi hk).2
    have h : 0 < radius z k := rpos hz k
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (width z k)^2/16)]
    refine (mul_le_mul_of_nonneg_right bd (by positivity)).trans ?_
    calc
      _ = C * (width z k / 16384) := by
        unfold width
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [small,width_pos hz k]) c.le
  have eq : slope d z j p v = -(∑ k ∈ s, D k * ((width z k)^2 / 16)) := by
    change (∑ k ∈ s, D k * (1-(width z k)^2 / 16)) = _
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,zero,zero_sub]
  rw [eq,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum part).trans ?_)
  have card : (s.card : ℝ) ≤ 2 := by exact_mod_cast indices_card true hz j (d p.val)
  have rp : 0 < r := testWidth_pos hz i
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ C * r)

end Thomson.DyadicGeo.ShellMix
