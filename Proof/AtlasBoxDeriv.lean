module

public import AtlasPerturb
public import AtlasBoxOpen
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Explicit inverse derivatives for mixed coordinate domains

Each triangular map has a continuous inverse from the global estimates.
A first derivative at one point suffices. The inverse function theorem
is used only in its local left inverse form.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.MixedBox
open Filter Topology Function

def mat (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) where
  toFun p := (a*p.1+b*p.2,c*p.1+d*p.2)
  map_add' := by intro p q; ext <;> simp <;> ring
  map_smul' := by intro x p; ext <;> simp <;> ring
  cont := by fun_prop

theorem mat_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    mat a b c d p = (a*p.1+b*p.2,c*p.1+d*p.2) := rfl

variable {a b c d : ℝ} {p : ℝ × ℝ}

theorem by_axes {f : ℝ × ℝ → ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (dx : HasDerivAt (fun t => f (t,p.2)) (a,c) p.1)
    (dy : HasDerivAt (fun t => f (p.1,t)) (b,d) p.2) :
    HasFDerivAt f (mat a b c d) p := by
  have h₁ : fderiv ℝ f p (1,0) = (a,c) :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).unique dx
  have h₂ : fderiv ℝ f p (0,1) = (b,d) :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) rfl).unique dy
  apply hf.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  have e : w = w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [e,map_add,map_smul,map_smul,h₁,h₂,map_add,map_smul,map_smul]
  simp [mat_apply]

variable (m : MixedBox)

theorem fromGrid_deriv (hp : p ∈ m.source) (ha : 0 < a)
    (dX : HasFDerivAt m.grid (mat a c 0 1) (m.fromGrid p)) :
    HasFDerivAt m.fromGrid (mat (1/a) (-c/a) 0 1) p := by
  have lip : LipschitzOnWith 32 m.fromGrid m.source :=
    LipschitzOnWith.of_dist_le_mul fun _ hu _ hv => by simpa using m.fromGrid_bound hu hv
  have cont := lip.continuousOn.continuousAt (m.open_source.mem_nhds hp)
  have eq : m.grid ∘ m.fromGrid =ᶠ[𝓝 p] id := by
    filter_upwards [m.open_source.mem_nhds hp] with q hq
    exact (m.fromGrid_spec hq).2
  have left : LeftInverse (mat (1/a) (-c/a) 0 1) (mat a c 0 1) := by
    intro w
    ext <;> simp [mat_apply]
    field_simp
    ring
  exact dX.of_comp_of_leftInverse cont (hasFDerivAt_id p) eq left

theorem fromLabel_deriv (hp : p ∈ m.target) (ha : 0 < a)
    (dV : HasFDerivAt m.label (mat 1 0 b a) (m.fromLabel p)) :
    HasFDerivAt m.fromLabel (mat 1 0 (-b/a) (1/a)) p := by
  have lip : LipschitzOnWith 32 m.fromLabel m.target :=
    LipschitzOnWith.of_dist_le_mul fun _ hu _ hv => by simpa using m.fromLabel_bound hu hv
  have cont := lip.continuousOn.continuousAt (m.open_target.mem_nhds hp)
  have eq : m.label ∘ m.fromLabel =ᶠ[𝓝 p] id := by
    filter_upwards [m.open_target.mem_nhds hp] with q hq
    exact (m.fromLabel_spec hq).2
  have left : LeftInverse (mat 1 0 (-b/a) (1/a)) (mat 1 0 b a) := by
    intro w
    ext <;> simp [mat_apply]
    field_simp
    ring
  exact dV.of_comp_of_leftInverse cont (hasFDerivAt_id p) eq left

theorem forward_deriv (hp : p ∈ m.source) (ha : 0 < a)
    (dX : HasFDerivAt m.grid (mat a c 0 1) (m.fromGrid p))
    (dV : HasFDerivAt m.label (mat 1 0 b a) (m.fromGrid p)) :
    HasFDerivAt m.forward (mat (1/a) (-c/a) (b/a) ((a^2-b*c)/a)) p := by
  apply (dV.comp p (m.fromGrid_deriv hp ha dX)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply,mat_apply]
  ext <;> simp
  field_simp
  ring

theorem backward_deriv (hp : p ∈ m.target) (ha : 0 < a)
    (dX : HasFDerivAt m.grid (mat a c 0 1) (m.fromLabel p))
    (dV : HasFDerivAt m.label (mat 1 0 b a) (m.fromLabel p)) :
    HasFDerivAt m.backward (mat ((a^2-b*c)/a) (c/a) (-b/a) (1/a)) p := by
  apply (dX.comp p (m.fromLabel_deriv hp ha dV)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply,mat_apply]
  ext <;> simp
  field_simp
  ring

end Thomson.Competitor.Cylinder.MixedBox

/-! # Derivatives of the perturbed cubic chart -/
namespace Thomson.Competitor.Cylinder.Correction
open MixedBox
variable {r : ℝ} {j : Jet} (c : Correction r) (x₀ : ℝ) (h : j.Range)
    (hr : 0 < r) (hs : r ≤ 1/10000) {p : ℝ × ℝ}

def a (c : Correction r) (j : Jet) (p : ℝ × ℝ) := j.A p.1 p.2 + c.A p.1 p.2
def b (c : Correction r) (j : Jet) (p : ℝ × ℝ) := j.B p.1 p.2 + c.B p.1 p.2
def d (c : Correction r) (j : Jet) (p : ℝ × ℝ) := j.C p.1 p.2 + c.C p.1 p.2

theorem mixed_differentiable
    (dX : DifferentiableAt ℝ (fun q : ℝ × ℝ => c.X q.1 q.2) p)
    (dV : DifferentiableAt ℝ (fun q : ℝ × ℝ => c.V q.1 q.2) p) :
    DifferentiableAt ℝ (c.patch x₀ h hr hs).grid p ∧
    DifferentiableAt ℝ (c.patch x₀ h hr hs).label p := by
  have dx : DifferentiableAt ℝ (fun q : ℝ × ℝ => j.longitude x₀ q.1 q.2) p := by
    unfold Jet.longitude
    fun_prop
  have dv : DifferentiableAt ℝ (fun q : ℝ × ℝ => j.ordinate q.1 q.2) p := by
    unfold Jet.ordinate
    fun_prop
  exact ⟨(dx.add dX).prodMk (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.2+j.z) p),
    (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1) p).prodMk (dv.add dV)⟩

theorem mixed_lower (hp : p ∈ (c.patch x₀ h hr hs).Q) : 1/4 ≤ c.a j p := by
  have lo := (h.mixed_box (hp.1.le.trans hs) (hp.2.le.trans hs)).2.1
  have e := (abs_le.mp (c.small p.1 p.2 hp.1.le hp.2.le).1).1
  unfold a
  linarith only [lo,e]

theorem grid_deriv (hp : p ∈ (c.patch x₀ h hr hs).Q)
    (diff : DifferentiableAt ℝ (c.patch x₀ h hr hs).grid p) :
    HasFDerivAt (c.patch x₀ h hr hs).grid (mat (c.a j p) (c.d j p) 0 1) p := by
  obtain ⟨du,dy,_,_⟩ := c.derivs p.1 p.2 hp.1.le hp.2.le
  apply by_axes diff
  · have ax := j.longitude_deriv x₀ (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
    simp only [mul_one,mul_zero,add_zero] at ax
    exact (ax.add du).prodMk (hasDerivAt_const p.1 (p.2+j.z))
  · have ay := j.longitude_deriv x₀ (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
    simp only [mul_one,mul_zero,zero_add] at ay
    exact (ay.add dy).prodMk ((hasDerivAt_id' p.2).add_const j.z)

theorem label_deriv (hp : p ∈ (c.patch x₀ h hr hs).Q)
    (diff : DifferentiableAt ℝ (c.patch x₀ h hr hs).label p) :
    HasFDerivAt (c.patch x₀ h hr hs).label (mat 1 0 (c.b j p) (c.a j p)) p := by
  obtain ⟨_,_,du,dy⟩ := c.derivs p.1 p.2 hp.1.le hp.2.le
  apply by_axes diff
  · have ax := j.ordinate_deriv (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
    simp only [mul_one,mul_zero,add_zero] at ax
    exact (hasDerivAt_id' p.1).prodMk (ax.add du)
  · have ay := j.ordinate_deriv (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
    simp only [mul_one,mul_zero,zero_add] at ay
    exact (hasDerivAt_const p.2 p.1).prodMk (ay.add dy)

theorem forward_deriv (hp : p ∈ (c.patch x₀ h hr hs).source)
    (diff : let m := c.patch x₀ h hr hs
            DifferentiableAt ℝ m.grid (m.fromGrid p) ∧ DifferentiableAt ℝ m.label (m.fromGrid p)) :
    let m := c.patch x₀ h hr hs
    let q := m.fromGrid p
    let A := c.a j q
    let B := c.b j q
    let C := c.d j q
    HasFDerivAt m.forward (mat (1/A) (-C/A) (B/A) ((A^2-B*C)/A)) p := by
  have hq := ((c.patch x₀ h hr hs).fromGrid_spec hp).1
  exact (c.patch x₀ h hr hs).forward_deriv hp
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (c.mixed_lower x₀ h hr hs hq))
    (c.grid_deriv x₀ h hr hs hq diff.1) (c.label_deriv x₀ h hr hs hq diff.2)

theorem backward_deriv (hp : p ∈ (c.patch x₀ h hr hs).target)
    (diff : let m := c.patch x₀ h hr hs
            DifferentiableAt ℝ m.grid (m.fromLabel p) ∧ DifferentiableAt ℝ m.label (m.fromLabel p)) :
    let m := c.patch x₀ h hr hs
    let q := m.fromLabel p
    let A := c.a j q
    let B := c.b j q
    let C := c.d j q
    HasFDerivAt m.backward (mat ((A^2-B*C)/A) (C/A) (-B/A) (1/A)) p := by
  have hq := ((c.patch x₀ h hr hs).fromLabel_spec hp).1
  exact (c.patch x₀ h hr hs).backward_deriv hp
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (c.mixed_lower x₀ h hr hs hq))
    (c.grid_deriv x₀ h hr hs hq diff.1) (c.label_deriv x₀ h hr hs hq diff.2)

theorem backward_eval {A B C : ℝ} (v : ℝ × ℝ) :
    mat ((A^2-B*C)/A) (C/A) (-B/A) (1/A) v = (dx A B C v,dy A B v) := by
  rw [mat_apply]
  unfold dx dy
  ext <;> simp only <;> ring

theorem backward_area (hp : p ∈ (c.patch x₀ h hr hs).target)
    (diff : let m := c.patch x₀ h hr hs
            DifferentiableAt ℝ m.grid (m.fromLabel p) ∧ DifferentiableAt ℝ m.label (m.fromLabel p))
    (v w : ℝ × ℝ) :
    let D := fderiv ℝ (c.patch x₀ h hr hs).backward p
    (D v).1 * (D w).2 - (D w).1 * (D v).2 = v.1*w.2 - v.2*w.1 := by
  have hq := ((c.patch x₀ h hr hs).fromLabel_spec hp).1
  have lo := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (c.mixed_lower x₀ h hr hs hq)
  have e := c.backward_deriv x₀ h hr hs hp diff
  dsimp only
  rw [e.fderiv,backward_eval,backward_eval]
  exact area lo v w

end Thomson.Competitor.Cylinder.Correction

