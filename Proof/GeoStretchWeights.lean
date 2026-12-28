module

public import GeoSpinExtension
public import GeoStretchBuild
public import GeoPolarContractions
public import GeoDyadicBounds
public import GeoDyadicDistance

@[expose] public section

/-!
# Localized stretch of a modeled field

Only active shells need a local model. In particular the raw stretch field
can be discontinuous where all shells are identically zero as germs.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellField
open Real StrainProduct Spherical RoundCenter ShellMix Topology Filter

def weighted (W : Point → ℝ) (T : AngularTensor) : AngularTensor :=
  fun a p => W p.val * T a p

def shells (d : Point → ℝ) (z : ℝ) (j : ℕ) (T : AngularTensor) (i : ℕ) : AngularTensor :=
  weighted (field d z j i) T

variable {n : ℕ} {g : Ground n} {t z K B : ℝ} {j i : ℕ} {d : Point → ℝ}
  {T : AngularTensor} {p : Center} {f : Axes} {u : PolarJet}

theorem shells_sum (d : Point → ℝ) (z : ℝ) (j : ℕ) (T : AngularTensor)
    (p : Center) (a : Fin 3 × Fin 3) :
    base (shells d z j T) j p a = weighted (cut d z) T a p := by
  simp only [base,shells,weighted,← Finset.sum_mul,field_sum]

theorem deriv_sum (h : Regular (shells d z j T) j) (p : Center) (a b : Fin 3) :
    ∑ i ∈ Finset.range (j+1), rotD b (shells d z j T i (a,b)) p =
      rotD b (weighted (cut d z) T (a,b)) p := by
  have eq : weighted (cut d z) T (a,b) = fun q => base (shells d z j T) j q (a,b) :=
    funext fun q => (shells_sum d z j T q (a,b)).symm
  rw [eq]
  exact (HasDerivAt.fun_sum (u := Finset.range (j+1))
    (A := fun i s => shells d z j T i (a,b) (act (spin b s) p))
    (fun i hi => (h.mat i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (a,b)).deriv b p)).deriv.symm

theorem divergence_sum (h : Regular (shells d z j T) j) (p : Center) (a : Fin 3) :
    divergence (shells d z j T) j p a = row (weighted (cut d z) T) p a := by
  unfold divergence row
  rw [Finset.sum_comm]
  simp only [deriv_sum h]

structure Models (T : AngularTensor) (p : Center) (f : Axes) (u : PolarJet) : Prop where
  value : ∀ a, T a p = u.tensor f a
  derivative : ∀ a b, rotD b (T (a,b)) p = u.change f a b

theorem Models.fits (m : Models T p f u) (h : Regular (shells d z j T) j)
    (full : cut d z =ᶠ[𝓝 p.val] fun _ => 1) :
    (build (shells d z j T) j).Fits j p f u := by
  apply h.fits
  · funext a
    rw [shells_sum,weighted,full.eq_of_nhds,one_mul,m.value]
  · intro a b
    have e : weighted (cut d z) T (a,b) =ᶠ[𝓝 p] T (a,b) := by
      filter_upwards [full.comp_tendsto continuous_subtype_val.continuousAt.tendsto] with q hq
      change cut d z q.val = 1 at hq
      rw [weighted,hq,one_mul]
    rw [deriv_sum h,rotD_germ e,m.derivative]

structure Scaled (T : AngularTensor) (p : Center) (r B : ℝ) : Prop where
  smooth : ∀ a, Ambient 2 (T a) p
  model : (∀ a, T a =ᶠ[𝓝 p] fun _ => 0) ∨
    ∃ f u, Models T p f u ∧ u.Controlled r B

variable {r : ℝ} {W : Point → ℝ}

theorem Scaled.size (h : Scaled T p r B) (nn : 0 ≤ B)
    (w : |W p.val| ≤ 1) (a : Fin 3 × Fin 3) : |weighted W T a p| ≤ 6*B := by
  rw [weighted,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) w).trans
  rcases h.model with zero|⟨f,u,m,c⟩
  · rw [(zero a).eq_of_nhds,abs_zero]; positivity
  · rw [m.value]
    exact c.tensor_bound f a.1 a.2

theorem Scaled.row_le (h : Scaled T p r B) (nn : 0 ≤ B) (hr : 0 ≤ r) (hk : 0 ≤ K)
    (c : ContDiffAt ℝ 3 W p.val) (w : |W p.val| ≤ 1)
    (dw : ∀ b, r*|fderiv ℝ W p.val (generator b p.val)| ≤ K) (a : Fin 3) :
    r*|row (weighted W T) p a| ≤ (18*K+120)*B := by
  rcases h.model with zero|⟨f,u,m,hc⟩
  · have e (b) : weighted W T (a,b) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [zero (a,b)] with q hq
      rw [weighted,hq,mul_zero]
    have q (b) : rotD b (weighted W T (a,b)) p = 0 := by
      rw [rotD_germ (e b)]
      exact (hasDerivAt_const 0 (0:ℝ)).deriv
    simp only [row,q,Finset.sum_const_zero,abs_zero,mul_zero]
    positivity
  · have d : Ambient 1 (fun q => W q.val) p :=
      ⟨W,c.of_le (by norm_num),EventuallyEq.rfl⟩
    have eq (b) : rotD b (weighted W T (a,b)) p =
        fderiv ℝ W p.val (generator b p.val)*u.tensor f (a,b) + W p.val*u.change f a b := by
      have prod := ((d.deriv b).mul (((h.smooth (a,b)).of_le (by decide : 1 ≤ 2)).deriv b)).deriv
      simp only [spin_zero,rotD_ext (c.differentiableAt (by norm_num)),m.value,m.derivative] at prod
      exact prod
    simp only [row,eq]
    exact hc.weighted_row_bound f hr a w dw

theorem off_germ (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (hi : i ≤ j) (ho : ¬Active false z j (d p.val) i) (T : AngularTensor) (a) :
    shells d z j T i a =ᶠ[𝓝 p] fun _ => 0 := by
  have e := inactive hd hz ht hi ho
  filter_upwards [e.comp_tendsto continuous_subtype_val.continuousAt.tendsto] with q hq
  change field d z j i q.val = 0 at hq
  rw [shells,weighted,hq,zero_mul]

def Controlled (T : AngularTensor) (g : Ground n) (t z : ℝ) (j : ℕ) (B : ℝ) :=
  ∀ (p : Center) {i : ℕ}, Active false z j (clearance g t p.val) i →
    Scaled T p (radius z i) (B * √(aver g t (radius z i) p))

def Small (g : Ground n) (t z : ℝ) (j : ℕ) (B : ℝ) :=
  ∀ i ≤ j, ∀ (p : Center), B * √(aver g t (radius z i) p) ≤ 1/60

theorem first_radius (hz : 0 < z) (ht : radius z j ≤ 1) : z ≤ 1 := by
  simpa [radius] using (rmono hz (Nat.zero_le j)).trans ht

theorem Controlled.regular (h : Controlled T g t z j B) (hz : 0 < z)
    (ht : radius z j ≤ 1) (hb : 0 ≤ B) (small : Small g t z j B) :
    Regular (shells (clearance g t) z j T) j := by
  have hd := clearance_lip g t
  have all (i) (hi : i ≤ j) (a) (p) :
      Ambient 2 (shells (clearance g t) z j T i a) p := by
    by_cases act : Active false z j (clearance g t p.val) i
    · have e : Ambient 2 (fun q => field (clearance g t) z j i q.val) p :=
        ⟨_,(weight_three false hd hz j i p).of_le (by norm_num),EventuallyEq.rfl⟩
      exact e.mul ((h p act).smooth a)
    · exact ⟨fun _ => 0,contDiffAt_const,off_germ hd hz ht hi act T a⟩
  refine ⟨fun i hi a => Ambient.smooth fun p => (all i hi a p).of_le (by decide),
    fun i hi a b => Ambient.smooth fun p => (all i hi (a,b) p).rotate b,?_⟩
  intro p a
  by_cases act : ∃ i, Active false z j (clearance g t p.val) i
  · obtain ⟨i,hi⟩ := act
    have range := cut_range (clearance g t) hz (first_radius hz ht) p
    rw [shells_sum]
    apply ((h p hi).size (by positivity) ((abs_of_nonneg range.1).trans_le range.2) a).trans
    linarith only [small i hi.1 p]
  · push Not at act
    have off (i) (hi : i ∈ Finset.range (j+1)) :
        shells (clearance g t) z j T i a p = 0 :=
      (off_germ hd hz ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (act i) T a).eq_of_nhds
    rw [base,Finset.sum_eq_zero off,abs_zero]
    norm_num

end Thomson.DyadicGeo.ShellField
