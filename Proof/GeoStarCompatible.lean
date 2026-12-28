module

public import GeoStarDisk

@[expose] public section

/-! # Comparing two disk developments on a connected overlap

Both disk developments retain the same transition table. The relative
motion calculated in any available star is independent of that star,
hence is locally constant. This avoids proving local injectivity before
comparing the developments.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Set Filter Topology

namespace SixthMotion

def undo (A : SixthMotion) : SixthMotion :=
  ⟨A.rot⁻¹,-(A.rot⁻¹*A.offset),by rw [inv_pow,A.sixth,inv_one]⟩

theorem rot_ne (A : SixthMotion) : A.rot ≠ 0 := by
  intro bad
  have h := A.sixth
  rw [bad] at h
  norm_num at h

theorem undo_mul (A : SixthMotion) : A.undo * A = 1 := by
  apply SixthMotion.ext
  · exact inv_mul_cancel₀ A.rot_ne
  · exact add_neg_cancel _

theorem mul_undo (A : SixthMotion) : A * A.undo = 1 := by
  apply SixthMotion.ext
  · exact mul_inv_cancel₀ A.rot_ne
  · change A.rot * -(A.rot⁻¹*A.offset) + A.offset = 0
    rw [mul_neg,← mul_assoc,mul_inv_cancel₀ A.rot_ne,one_mul,neg_add_cancel]

def relative (A B : SixthMotion) := A * B.undo

theorem relative_mul (A B : SixthMotion) : A.relative B * B = A := by
  rw [relative,mul_assoc,undo_mul,mul_one]

theorem relative_common (A B D : SixthMotion) :
    (A*D).relative (B*D) = A.relative B := by
  have eq : (A*D).relative (B*D) * (B*D) = A.relative B * (B*D) := by
    rw [relative_mul,← mul_assoc,relative_mul]
  calc
    _ = ((A*D).relative (B*D) * (B*D)) * (B*D).undo := by rw [mul_assoc,mul_undo,mul_one]
    _ = (A.relative B * (B*D)) * (B*D).undo := by rw [eq]
    _ = _ := by rw [mul_assoc,mul_undo,mul_one]

end SixthMotion

variable {n : ℕ} {I W : Type*} [TopologicalSpace W] [PreconnectedSpace W]
    {x : Config n} {v : I → Fin n} {y : I → Fin 6 → Fin n}
    {D : I → I → SixthMotion} {K L : Set Point} {Y : K → ℂ} {Z : L → ℂ}

theorem Aligned.transition (hY : Aligned x v y D K Y) (hZ : Aligned x v y D L Z)
    {f : W → K} {g : W → L} (cf : Continuous f) (cg : Continuous g)
    (same : ∀ w, (f w).val = (g w).val)
    (cover : ∀ w, ∃ i, (f w).val ∈ starBall x (v i)) :
    ∃ T : SixthMotion, ∀ w, Y (f w) = T.act (Z (g w)) := by
  obtain ⟨A,la,ma,ya⟩ := hY
  obtain ⟨B,lb,mb,zb⟩ := hZ
  choose k hk using cover
  have other (w : W) (i : I) (hi : (f w).val ∈ starBall x (v i)) :
      (g w).val ∈ starBall x (v i) := (same w) ▸ hi
  let R (w : W) := (A (f w) (k w)).relative (B (g w) (k w))
  have calcR (w : W) (i : I) (hi : (f w).val ∈ starBall x (v i)) :
      R w = (A (f w) i).relative (B (g w) i) := by
    unfold R
    rw [← ma (f w) i (k w) hi (hk w),
      ← mb (g w) i (k w) (other w i hi) (other w _ (hk w)),SixthMotion.relative_common]
  have fixed (w : W) : ∀ᶠ z in 𝓝 w, R z = R w := by
    let i := k w
    have hi : (f w).val ∈ starBall x (v i) := hk w
    have op : IsOpen {z | dist (x (v i)) (f z).val < 7/10*spacing n} :=
      isOpen_lt (continuous_const.dist cf.subtype_val) continuous_const
    filter_upwards [op.mem_nhds (x := w) hi.2,cf.continuousAt.eventually (la (f w) i hi),
      cg.continuousAt.eventually (lb (g w) i (other w i hi))] with z hz qa qb
    rw [calcR z i ⟨(hk z).1,hz⟩,qa,qb]
  have equal (w z : W) : R w = R z :=
    PreconnectedSpace.induction₂' (fun p q => R p = R q)
      (fun p => (fixed p).mono fun _ h => ⟨h.symm,h⟩) ⟨fun _ _ _ h k' => h.trans k'⟩ w z
  rcases isEmpty_or_nonempty W with empty | inhabited
  · exact ⟨1,fun w => (empty.false w).elim⟩
  let p := Classical.choice inhabited
  refine ⟨R p,?_⟩
  intro w
  rw [equal p w,ya (f w) (k w) (hk w),zb (g w) (k w) (other w _ (hk w)),same,
    ← SixthMotion.mul_act,calcR w (k w) (hk w),SixthMotion.relative_mul]

end Thomson.DyadicGeo
