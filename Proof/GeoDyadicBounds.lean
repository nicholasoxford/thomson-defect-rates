module

public import GeoDyadicWeights

@[expose] public section

/-! # Uniform first and second derivative bounds for shell weights -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct Set
open scoped RealInnerProductSpace

variable {d : Point → ℝ} {z : ℝ} {j i : ℕ} {p : Center}

theorem sub_second {f g : Point → ℝ} {x : Point}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    fderiv ℝ (fderiv ℝ (f-g)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have e : fderiv ℝ (f-g) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y a b
    exact fderiv_sub (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  rw [e.fderiv_eq,fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]

theorem weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
      ∀ {j : ℕ}, radius z j ≤ 1 → ∀ (m : Bool) (i : ℕ), i ≤ j →
      ∀ (p : Center) (w v : Point), ‖w‖ ≤ 1 → ‖v‖ ≤ 1 → ⟪p.val,w⟫ = 0 → ⟪p.val,v⟫ = 0 →
      |fderiv ℝ (weight m d z j i) p.val v| ≤ C / radius z i ∧
      |fderiv ℝ (fderiv ℝ (weight m d z j i)) p.val w v| ≤ C / (radius z i)^2 := by
  obtain ⟨C,hC,b⟩ := cut_bound
  refine ⟨2*C,by positivity,?_⟩
  intro d hd z hz j hj m i hi p w v nw nv hw hv
  have g (k : ℕ) (hk : k ≤ j) :
      |fderiv ℝ (gate m d z k) p.val v| ≤ C / radius z k ∧
      |fderiv ℝ (fderiv ℝ (gate m d z k)) p.val w v| ≤ C / (radius z k)^2 := by
    rw [gate]
    split
    · have r := rpos hz k
      have e : fderiv ℝ (fun _ : Point => (1 : ℝ)) = fun _ => 0 :=
        funext fun _ => fderiv_const_apply _
      rw [e,fderiv_const_apply]
      simp only [zero_apply,abs_zero]
      exact ⟨by positivity, by positivity⟩
    · exact b hd (rpos hz k) ((rmono hz hk).trans hj) p w v nw nv hw hv
  obtain ⟨a,a'⟩ := g i hi
  have r := rpos hz i
  have c : 0 ≤ C / radius z i := by positivity
  have c' : 0 ≤ C / (radius z i)^2 := by positivity
  rw [weight]
  split
  · constructor
    · rw [mul_div_assoc]; linarith only [a,c]
    · rw [mul_div_assoc]; linarith only [a',c']
  rename_i ne
  obtain ⟨u,u'⟩ := g (i+1) (by omega)
  have sub := rmono hz (Nat.le_succ i)
  have v₁ := u.trans (div_le_div_of_nonneg_left hC.le r sub)
  have v₂ := u'.trans (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos r)
    (pow_le_pow_left₀ r.le sub 2))
  have hi₁ := gate_three m hd hz i p
  have hi₂ := gate_three m hd hz (i+1) p
  rw [sub_second hi₁ hi₂, fderiv_sub (hi₁.differentiableAt (by norm_num))
    (hi₂.differentiableAt (by norm_num))]
  simp only [sub_apply]
  constructor
  · exact ((abs_sub _ _).trans (add_le_add a v₁)).trans_eq (by ring)
  · exact ((abs_sub _ _).trans (add_le_add a' v₂)).trans_eq (by ring)

/-- A single uniform bound in units of any active field radius. -/
theorem auxiliary_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {z : ℝ}, 0 < z →
      ∀ {j : ℕ}, radius z j ≤ 1 → ∀ (p : Center) {i : ℕ}, Active false z j (d p.val) i →
      ∀ k ∈ indices true z j (d p.val), ∀ (w v : Point), ‖w‖ ≤ 1 → ‖v‖ ≤ 1 →
      ⟪p.val,w⟫ = 0 → ⟪p.val,v⟫ = 0 →
      |fderiv ℝ (auxiliary d z j k) p.val v| ≤ C / radius z i ∧
      |fderiv ℝ (fderiv ℝ (auxiliary d z j k)) p.val w v| ≤ C / (radius z i)^2 := by
  obtain ⟨C,hC,b⟩ := weight_bound
  refine ⟨4*C,by positivity,?_⟩
  intro d hd z hz j hj p i hi k hk w v nw nv hw hv
  have ha := mem_indices.mp hk
  have h := (hi.ratio ha hz).1
  have rp : 0 < radius z i := rpos hz i
  have t : 0 < radius z i / 2 := by positivity
  obtain ⟨a,a'⟩ := b hd hz hj true k ha.1 p w v nw nv hw hv
  constructor
  · refine a.trans ((div_le_div_of_nonneg_left hC.le t h).trans ?_)
    field_simp
    linarith only [hC]
  · refine a'.trans ((div_le_div_of_nonneg_left hC.le (sq_pos_of_pos t)
      (pow_le_pow_left₀ t.le h 2)).trans_eq ?_)
    field_simp
    norm_num

theorem inactive_jets {m : Bool} (hd : LipschitzWith 1 d) (hz : 0 < z)
    (ht : radius z j ≤ 1) (hi : i ≤ j) (ho : ¬ Active m z j (d p.val) i) :
    weight m d z j i p.val = 0 ∧ fderiv ℝ (weight m d z j i) p.val = 0 ∧
      fderiv ℝ (fderiv ℝ (weight m d z j i)) p.val = 0 := by
  have h := inactive hd hz ht hi ho
  rw [h.eq_of_nhds,h.fderiv_eq,(h.fderiv (𝕜 := ℝ)).fderiv_eq]
  simp

/-- First and second derivative masses vanish even when summing just the
active terms. The active set is frozen at p throughout differentiation. -/
theorem active_jet_sums (hd : LipschitzWith 1 d) (hz : 0 < z)
    (ht : radius z j ≤ 1) (p : Center) (w v : Point) :
    (∑ i ∈ indices true z j (d p.val), auxiliary d z j i p.val) = 1 ∧
    (∑ i ∈ indices true z j (d p.val), fderiv ℝ (auxiliary d z j i) p.val v) = 0 ∧
    (∑ i ∈ indices true z j (d p.val), fderiv ℝ (fderiv ℝ (auxiliary d z j i)) p.val w v) = 0 := by
  let s := indices true z j (d p.val)
  let u := auxiliary d z j
  have c (i : ℕ) : ContDiffAt ℝ 3 (u i) p.val := weight_three true hd hz j i p
  have one := active_sum hd hz ht p
  have a : (fun x => ∑ i ∈ s, fderiv ℝ (u i) x) =ᶠ[𝓝 p.val] fun _ => 0 := by
    have ev : ∀ᶠ x in 𝓝 p.val, ∀ i ∈ s, ContDiffAt ℝ 3 (u i) x :=
      (eventually_all_finset s).mpr fun i _ => (c i).eventually (by norm_num)
    filter_upwards [one.fderiv (𝕜 := ℝ),ev] with x hx hu
    rw [← fderiv_fun_sum (fun i hi => (hu i hi).differentiableAt (by norm_num))]
    exact hx.trans (fderiv_const_apply _)
  have e₁ : ∑ i ∈ s, fderiv ℝ (u i) p.val = 0 := a.eq_of_nhds
  have e₂ : ∑ i ∈ s, fderiv ℝ (fderiv ℝ (u i)) p.val = 0 := by
    have h (i : ℕ) (_ : i ∈ s) : DifferentiableAt ℝ (fderiv ℝ (u i)) p.val :=
      ((c i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [← fderiv_fun_sum h,a.fderiv_eq,fderiv_const_apply]
  refine ⟨one.eq_of_nhds,?_,?_⟩
  · simpa only [sum_apply,zero_apply] using congrArg (fun L : Point →L[ℝ] ℝ => L v) e₁
  · simpa only [sum_apply,zero_apply] using
      congrArg (fun L : Point →L[ℝ] Point →L[ℝ] ℝ => L w v) e₂

end Thomson.DyadicGeo.ShellMix

