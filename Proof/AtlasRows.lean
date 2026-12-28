module

public import CellEven
public import CellConcrete
public import EmailRates

@[expose] public section

/-!
# From actual planar cell matches to curved rows

Use a single centered half-open parallelogram in translation charts.
Its planar sum agrees with that of the rotational average. The local
comparison may use any determinant-one strain in the explicit range.
-/
noncomputable section
namespace Thomson.Competitor
open Planar Real Filter MeasureTheory
attribute [local instance] sphereMeas sphereBorel

theorem centered_comparison {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    J centered (√(2/√3)) g = J density (√(2/√3)) g := by
  let := density_prob
  exact (centered_sum hg hd).tsum_eq.trans (density_law.hasSum hg hd).tsum_eq.symm

def chargeWeight (i : Index) :=
  (kernel Strain.zero (node i))^3 + (if i = (0,0) then 1 else 0)

theorem chargeWeight_nonneg (i : Index) : 0 ≤ chargeWeight i := by
  unfold chargeWeight kernel
  split <;> positivity

theorem chargeWeight_summable : Summable chargeWeight :=
  site_cube_summable.add (hasSum_ite_eq ((0,0) : Index) (1:ℝ)).summable

def weightMass := ∑' i, chargeWeight i

theorem weightMass_nn : 0 ≤ weightMass := tsum_nonneg chargeWeight_nonneg

variable {n k : ℕ} {D S M T : ℝ}
def entry (q : Cells n k D S) (i j : Fin k) :=
  debit q.sites (fun l => (area n).restrict (q.cell l)) i j / radius n

def depth (q : Cells n k D S) (i : Fin k) := q.d (q.centers i)

structure MatchRow (q : Cells n k D S) (i : Fin k) (M T : ℝ) where
  strain : Strain
  det : strain.det = 1
  small : strain.norm2 ≤ 1/16
  cost : strain.norm2 ≤ T / depth q i ^ 2
  localSet : Finset Index
  label : Index → Fin k
  distinct : Set.InjOn label localSet
  inside : ∀ v ∈ localSet, entry q i (label v) ≤ term centered strain (node v)
    + (M / depth q i ^ 2) * chargeWeight v
  outside : (∑ j ∈ (localSet.image label)ᶜ, entry q i j) ≤ M / depth q i ^ 2
  tail : -(M / depth q i ^ 2) ≤
    ∑' v : ↑(localSet : Set Index)ᶜ, term centered strain (node v.val)

def rowConstant (M T : ℝ) := M*(2+weightMass) + response*T

theorem rowConstant_nn (hM : 0 ≤ M) (hT : 0 ≤ T) : 0 ≤ rowConstant M T :=
  add_nonneg (mul_nonneg hM (add_nonneg (by norm_num) weightMass_nn)) (mul_nonneg response_nonneg hT)


theorem MatchRow.estimate {q : Cells n k D S} {i : Fin k}
    (a : MatchRow q i M T) (hM : 0 ≤ M) :
    row n q.sites q.cell i ≤ -scale*Triangle.constant + rowConstant M T / depth q i ^ 2 := by
  have hb := centered_sum a.small a.det
  have split := hb.summable.sum_add_tsum_compl (s := a.localSet)
  rw [hb.tsum_eq] at split
  have ub := ewald_le a.small a.det
  rw [ewald_zero] at ub
  have loss := mul_le_mul_of_nonneg_left a.cost response_nonneg
  have one := Finset.sum_le_sum a.inside
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at one
  have weights : (∑ v ∈ a.localSet, chargeWeight v) ≤ weightMass :=
    sum_le_hasSum a.localSet (fun v _ => chargeWeight_nonneg v) chargeWeight_summable.hasSum
  have w := mul_le_mul_of_nonneg_left weights (div_nonneg hM (sq_nonneg (depth q i)))
  have repr : row n q.sites q.cell i = ∑ j, entry q i j := by
    unfold row entry
    rw [Finset.sum_div]
  rw [repr,← Finset.sum_add_sum_compl (a.localSet.image a.label) (entry q i),Finset.sum_image a.distinct]
  rw [rowConstant,add_div,mul_div_right_comm, mul_div_assoc response]
  linarith only [split,ub,loss,one,w,a.outside,a.tail]

theorem matched {q : Cells n k D S} (hM : 0 ≤ M)
    (rows : ∀ i, Nonempty (MatchRow q i M T)) : Compared concrete q (rowConstant M T) 0 := by
  intro i
  obtain ⟨a⟩ := rows i
  have z : Strain.zero.norm2 = 0 := by norm_num [Strain.zero,Strain.norm2]
  refine ⟨Strain.zero, by norm_num [Strain.det,Strain.zero],
    z.le.trans concrete.positive.le, by simp [z],?_⟩
  have eq : J concrete.μ (√(2/√3)) Strain.zero = -scale*Triangle.constant :=
    concrete.base.tsum_eq
  rw [eq]
  exact a.estimate hM

def MatchedCharts : Prop :=
  ∃ D S M T : ℝ, 0 ≤ M ∧ 0 ≤ T ∧ 0 ≤ S ∧
    ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (q : Cells n k D S), ∀ i, Nonempty (MatchRow q i M T)

theorem MatchedCharts.atlas (h : MatchedCharts) : Email.Atlas concrete := by
  obtain ⟨D,S,M,T,hM,hT,hS,ev⟩ := h
  refine ⟨D,S,rowConstant M T,0,rowConstant_nn hM hT,le_rfl,hS,?_⟩
  filter_upwards [ev] with n data
  obtain ⟨k,q,rows⟩ := data
  exact ⟨k,q,matched hM rows⟩

end Thomson.Competitor

