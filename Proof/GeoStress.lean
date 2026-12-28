module

public import GeoSmooth
public import GeoCofactor

@[expose] public section

/-!
# The rotation error is a product of stretch and spin

Each tensor contains the factor -4π from normalized spherical area.
Only its contraction with the angular velocity is needed on its support.
In particular no smallness of the velocity is needed off that support.
-/
noncomputable section
namespace Thomson.DyadicGeo
open LocalFields StrainProduct Spherical MeasureTheory

structure Stretch where
  matrix : ℕ → AngularTensor
  velocity : ℕ → AngularVector

namespace Stretch

def atPoint (F : Stretch) (i : ℕ) (p : Center) (a : Fin 3 × Fin 3) := F.matrix i a p
def spinAt (F : Stretch) (i : ℕ) (p : Center) (a : Fin 3) := F.velocity i a p

def fields (F : Stretch) (j : ℕ) : LocalFields where
  tensor := F.matrix
  lower := fun _ _ _ => 0
  err a p := -(∑ i ∈ Finset.range (j+1), interaction (F.atPoint i p) (F.spinAt i p) a)

structure Smooth (F : Stretch) (j : ℕ) : Prop where
  mat : ∀ i ≤ j, ∀ a, SpinC1 (F.matrix i a)
  deriv : ∀ i ≤ j, ∀ a b, SpinC1 (rotD b (F.matrix i (a,b)))
  vel : ∀ i ≤ j, ∀ a, SpinC1 (F.velocity i a)

variable {F : Stretch} {j : ℕ}

theorem Smooth.product (h : F.Smooth j) {i : ℕ} (hi : i ≤ j) (a : Fin 3) :
    SpinC1 (fun p => interaction (F.atPoint i p) (F.spinAt i p) a) := by
  unfold interaction atPoint spinAt
  exact SpinC1.sub (SpinC1.sum fun b _ => (h.mat i hi (a,b)).mul (h.vel i hi b))
    ((SpinC1.sum fun b _ => h.mat i hi (b,b)).mul (h.vel i hi a))

theorem Smooth.err (h : F.Smooth j) (a : Fin 3) : SpinC1 ((F.fields j).err a) :=
  (SpinC1.sum (F := fun i p => interaction (F.atPoint i p) (F.spinAt i p) a)
    (s := Finset.range (j+1)) fun _ hi => h.product (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)) a).neg

theorem Smooth.line (h : F.Smooth j) {i : ℕ} (hi : i ≤ j) (a : Fin 3) :
    SpinC1 ((F.fields j).line i a) := by
  unfold LocalFields.line driver negDiv fields
  exact ((SpinC1.sum fun b _ => h.deriv i hi a b).neg).add SpinC1.zero

theorem Smooth.form (h : F.Smooth j) (a : Fin 3) : SpinC1 ((F.fields j).form j a) :=
  (h.err a).add (SpinC1.sum (F := fun i => (F.fields j).line i a)
    (s := Finset.range (j+1)) fun _ hi => h.line (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)) a)


variable {n : ℕ} {x : Ground n} {t z B : ℝ}

structure Bounds (F : Stretch) (x : Ground n) (t z : ℝ) (j : ℕ) (B : ℝ) : Prop
    extends F.Smooth j where
  value : ∀ i ≤ j, ∀ p, componentSq (F.matrix i) p ≤ B * density x t z j i p
  gradient : ∀ i ≤ j, ∀ p,
    componentSq ((F.fields j).line i) p ≤ B * density x t z j i p / (radius z i)^2
  spin : ∀ i ≤ j, ∀ p, F.atPoint i p ≠ 0 →
    componentSq (F.velocity i) p ≤ B * density x t z j i p / (radius z i)^2

theorem density_nn (x : Ground n) (t z : ℝ) (j i : ℕ) (p : Center) :
    0 ≤ density x t z j i p := by
  rw [density]
  split
  · exact aver_nonneg _ _ _ _
  · exact Set.indicator_nonneg (fun _ _ => aver_nonneg _ _ _ _) _

theorem Bounds.pointwise (h : F.Bounds x t z j B) (hz : 0 < z) (hB : 1 ≤ B) :
    (F.fields j).Pointwise x t z j (18*B) := by
  have hp : 0 ≤ B := zero_le_one.trans hB
  have increase : B ≤ 18*B := by linarith
  refine ⟨h.mat,fun _ _ _ => continuous_const,fun a => (h.toSmooth.err a).cont,
    h.toSmooth.form,?_,?_,?_⟩
  · intro i hi p
    have zero : componentSq ((F.fields j).lower i) p = 0 := by simp [fields,componentSq]
    rw [zero,add_zero]
    exact (h.value i hi p).trans (mul_le_mul_of_nonneg_right increase (density_nn _ _ _ _ _ _))
  · intro i hi p
    exact (h.gradient i hi p).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right increase (density_nn _ _ _ _ _ _)) (sq_nonneg _))
  · intro p
    simp only [fields,abs_neg]
    exact interaction_sum_bound (Finset.range (j+1)) (r := radius z)
      (D := fun i => density x t z j i p) (A := fun i => F.atPoint i p)
      (w := fun i => F.spinAt i p) (fun i _ => by unfold radius; positivity) hp
      (fun _ _ => density_nn _ _ _ _ _ _)
      (fun i hi => h.value i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) p)
      (fun i hi => h.spin i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) p)

end Stretch
end Thomson.DyadicGeo

