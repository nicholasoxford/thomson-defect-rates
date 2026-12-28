module

public import GeoDyadicMap

@[expose] public section

/-! # The full first and second derivatives of the variable-scale average -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {d : Point → ℝ} {z : ℝ} {i k j : ℕ} {p : Center} {Y : Development}

theorem term_jets {f : Point → ℝ} {H : Development} {x : Point}
    (hf : ContDiffAt ℝ 3 f x) (hH : ContDiffAt ℝ 3 H x) (w v : Point) :
    fderiv ℝ (fun y => f y • H y) x v = (f x • fderiv ℝ H x v +
        fderiv ℝ f x v • H x) ∧
    fderiv ℝ (fderiv ℝ (fun y => f y • H y)) x w v =
      (f x • fderiv ℝ (fderiv ℝ H) x w v +
        fderiv ℝ f x w • fderiv ℝ H x v +
        fderiv ℝ f x v • fderiv ℝ H x w +
        fderiv ℝ (fderiv ℝ f) x w v • H x) := by
  have e : (fun y => fderiv ℝ (fun t => f t • H t) y v) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ H y v + fderiv ℝ f y v • H y := by
    filter_upwards [hf.eventually (by norm_num), hH.eventually (by norm_num)] with y a b
    rw [fderiv_fun_smul (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))]
    rfl
  refine ⟨e.eq_of_nhds,?_⟩
  have df := hf.differentiableAt (by norm_num)
  have dH := hH.differentiableAt (by norm_num)
  have ddf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const v)
  have ddH := ((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const v)
  rw [← eval_second (F := fun y => f y • H y) ((hf.smul hH).of_le (by norm_num)) v w, e.fderiv_eq,
    fderiv_fun_add (f := fun y => f y • fderiv ℝ H y v) (g := fun y => fderiv ℝ f y v • H y) (df.smul ddH) (ddf.smul dH), fderiv_fun_smul df ddH, fderiv_fun_smul ddf dH]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    eval_second (hf.of_le (by norm_num)),eval_second (hH.of_le (by norm_num)),add_assoc]


theorem mix_jets (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (hy : Integrable (fun q : Center => Y q.val) round) (p : Center) (w v : Point) :
    fderiv ℝ (mix d z j Y) p.val v = ∑ k ∈ indices true z j (d p.val),
      ((auxiliary d z j k) p.val • fderiv ℝ (smoothed Y (width z k)) p.val v +
        fderiv ℝ (auxiliary d z j k) p.val v • (smoothed Y (width z k)) p.val) ∧
    fderiv ℝ (fderiv ℝ (mix d z j Y)) p.val w v = ∑ k ∈ indices true z j (d p.val),
      ((auxiliary d z j k) p.val • fderiv ℝ (fderiv ℝ (smoothed Y (width z k))) p.val w v +
        fderiv ℝ (auxiliary d z j k) p.val w • fderiv ℝ (smoothed Y (width z k)) p.val v +
        fderiv ℝ (auxiliary d z j k) p.val v • fderiv ℝ (smoothed Y (width z k)) p.val w +
        fderiv ℝ (fderiv ℝ (auxiliary d z j k)) p.val w v • (smoothed Y (width z k)) p.val) := by
  let s := indices true z j (d p.val)
  let H := fun k x => auxiliary d z j k x • smoothed Y (width z k) x
  have a (k) : ContDiffAt ℝ 3 (auxiliary d z j k) p.val := weight_three true hd hz j k p
  have b (k) : ContDiffAt ℝ 3 (smoothed Y (width z k)) p.val :=
    average_ray_three hy (width_pos hz k) p
  have c (k) : ContDiffAt ℝ 3 (H k) p.val := (a k).smul (b k)
  have e : fderiv ℝ (mix d z j Y) =ᶠ[𝓝 p.val] fun x => ∑ k ∈ s, fderiv ℝ (H k) x := by
    have ev : ∀ᶠ x in 𝓝 p.val, ∀ k ∈ s, ContDiffAt ℝ 3 (H k) x :=
      (eventually_all_finset s).mpr fun k _ => (c k).eventually (by norm_num)
    filter_upwards [(mix_active hd hz ht p Y).fderiv (𝕜 := ℝ),ev] with x hx h
    exact hx.trans (fderiv_fun_sum fun k hk => (h k hk).differentiableAt (by norm_num))
  have dd (k) (_ : k ∈ s) := ((c k).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  rw [e.fderiv_eq,e.eq_of_nhds,fderiv_fun_sum dd]
  simp only [sum_apply]
  exact ⟨Finset.sum_congr rfl (fun k _ => (term_jets (a k) (b k) w v).1),
    Finset.sum_congr rfl (fun k _ => (term_jets (a k) (b k) w v).2)⟩

end Thomson.DyadicGeo.ShellMix

