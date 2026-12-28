module

public import GeoDyadicMap

@[expose] public section

/-! # Test radius bounds for either family of active scales -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open StrainProduct

variable {m : Bool} {z D : ℝ} {i j k : ℕ}

theorem width_bounds_any (hz : 0 < z) (hi : Active m z j D i)
    (hk : k ∈ indices true z j D) :
    testWidth z i / 4 ≤ width z k ∧ width z k ≤ testWidth z i := by
  obtain ⟨a,b⟩ := hi.ratio (mem_indices.mp hk) hz
  unfold testWidth width
  constructor <;> linarith only [a,b]

theorem testWidth_pos (hz : 0 < z) (i : ℕ) : 0 < testWidth z i :=
  div_pos (rpos hz i) (by norm_num)

theorem testWidth_le (hz : 0 < z) (hi : i ≤ j) : testWidth z i ≤ radius z j := by
  unfold testWidth
  linarith only [rpos hz i,rmono hz hi]

theorem width_le (hz : 0 < z) (hi : i ≤ j) : width z i ≤ radius z j := by
  unfold width
  linarith only [rpos hz i,rmono hz hi]

end Thomson.DyadicGeo.ShellMix
