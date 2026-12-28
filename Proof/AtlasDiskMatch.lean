module

public import AtlasWindow

@[expose] public section

/-! # A common map and a matched set of labels at a deep site -/
noncomputable section
namespace Thomson.Competitor
open Real Planar

variable {n k : ℕ} {D S L : ℝ} {q : Cells n k D S}

structure DiskMatch (a : Param q L) (i : Fin k) (J : ℝ) (F : Vec → Point) where
  localSet : Finset Index
  label : Index → Fin k
  distinct : Set.InjOn label localSet
  curved : ∀ j ∈ (localSet.image label)ᶜ, max (4*L) (depth q i/J) ≤ spacing q i j
  planar : ∀ v ∉ localSet, max (12*L) (depth q i/J) ≤ nodeRadius v
  radius : ∀ v ∈ localSet, nodeRadius v ≤ depth q i / 131072
  center : ∀ x : Vec, ‖x‖ ≤ 3 → scaledPoint n (a.map i x) = F x
  translate : ∀ v ∈ localSet, ∀ y : Vec, ‖y‖ ≤ 3 →
    scaledPoint n (a.map (label v) y) = F (node v + y)

end Thomson.Competitor
