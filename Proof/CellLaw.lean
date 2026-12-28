module

public import CellKernel

@[expose] public section

/-! # Unit-mass spreading laws -/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory

def node (i : Index) : Vec := site (√(2/√3)) i

def Tiling (μ : Measure Vec) : Prop :=
  ∀ {g : Strain}, g.norm2 ≤ 1/16 → g.det = 1 →
  ∀ {t : ℝ}, 0 < t → ∀ p : Vec,
    HasSum (fun i : Index => ∫ y, gauss g t (node i + y - p) ∂μ) (1/t)

structure CellLaw (μ : Measure Vec) : Prop where
  rotate : μ.map rot = μ
  reflect : μ.map Neg.neg = μ
  bounded : ∃ R : ℝ, 1 ≤ R ∧ ∀ᵐ y ∂μ, quad Strain.zero y ≤ R
  tile : Tiling μ

def spread (μ : Measure Vec) (g : Strain) (t : ℝ) (v : Vec) :=
  ∫ y, gauss g t (v+y) ∂μ

def smear (μ : Measure Vec) (g : Strain) (t : ℝ) (v : Vec) :=
  ∫ z : Vec × Vec, gauss g t (v+(z.1-z.2)) ∂(μ.prod μ)

variable {μ : Measure Vec} {g : Strain} {t : ℝ}


theorem Tiling.bound (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (ht : 0 < t)
    (v : Vec) : spread μ g t v ≤ 1/t := by
  have sum := P hg hd ht (-v)
  have pos (i : Index) : 0 ≤ ∫ y, gauss g t (node i + y - -v) ∂μ :=
    integral_nonneg fun _ => exp_nonneg _
  have one := sum_le_hasSum ({(0,0)} : Finset Index) (fun i _ => pos i) sum
  have nz : node (0,0) = 0 := by simp [node,site]
  simpa only [spread,Finset.sum_singleton,nz,zero_add,sub_neg_eq_add,add_comm v] using one

theorem Tiling.single (P : Tiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (ht : 0 < t) :
    HasSum (fun i => spread μ g t (node i)) (1/t) := by
  simpa only [spread,sub_zero] using P hg hd ht 0

end Thomson.Competitor.Planar

