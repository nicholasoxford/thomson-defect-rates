module

public import CompetitorRows

@[expose] public section

/-!
# Stationarity in the planar metric

An area-preserving perturbation of the identity has second-order trace
error. Average the linear part of a Taylor bound over the three metric
rotations induced by sixty-degree changes of frame. The linear functional
may have arbitrary coefficients. No isotropy of its derivative is assumed.
-/

noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory

/-- Symmetric perturbation of the identity with diagonal entries a, c
and off-diagonal entry b. -/
structure Strain where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Strain
def zero : Strain := ⟨0,0,0⟩

def norm2 (g : Strain) := g.a^2 + 2*g.b^2 + g.c^2
def det (g : Strain) := (1+g.a)*(1+g.c) - g.b^2
def tr (g : Strain) := g.a + g.c

def lin (w g : Strain) := w.a*g.a + w.b*g.b + w.c*g.c

/-- Conjugation of the metric by a rotation through π/3. -/
def turn (g : Strain) : Strain :=
  ⟨(g.a + 2*√3*g.b + 3*g.c)/4,
    (-√3*g.a - 2*g.b + √3*g.c)/4,
    (3*g.a - 2*√3*g.b + g.c)/4⟩

theorem norm2_nonneg (g : Strain) : 0 ≤ g.norm2 := by unfold norm2; positivity

theorem turn_norm2 (g : Strain) : g.turn.norm2 = g.norm2 := by
  unfold norm2 turn
  dsimp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem trace_control {g : Strain} (hd : g.det = 1) :
    |g.tr| ≤ g.norm2 / 2 := by
  unfold det at hd
  unfold tr norm2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (g.a-g.c), sq_nonneg g.b],
    by nlinarith [sq_nonneg (g.a+g.c)]⟩

theorem average_lin (w g : Strain) :
    w.lin g + w.lin g.turn + w.lin g.turn.turn = 3/2 * w.tr * g.tr := by
  unfold lin tr turn
  dsimp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- Upper Taylor control on the whole small ball near the identity is
enough. In particular there is no derivative bound on constrained curves. -/
theorem cancel {J : Strain → ℝ} (symm : ∀ g, J g.turn = J g)
    {w : Strain} {B δ : ℝ}
    (taylor : ∀ g : Strain, g.norm2 ≤ δ →
      J g ≤ J zero + w.lin g + B * g.norm2)
    {g : Strain} (small : g.norm2 ≤ δ) (hd : g.det = 1) :
    J g ≤ J zero + (B + |w.tr| / 4) * g.norm2 := by
  have h1 := taylor g small
  have h2 := taylor g.turn (by rwa [turn_norm2])
  have h3 := taylor g.turn.turn (by rwa [turn_norm2, turn_norm2])
  rw [symm, turn_norm2] at h2
  rw [symm, symm, turn_norm2, turn_norm2] at h3
  have hs : w.tr * g.tr ≤ |w.tr| * (g.norm2 / 2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (trace_control hd) (abs_nonneg _)
  linarith only [h1,h2,h3,average_lin w g,hs]

end Strain

namespace Planar
abbrev Vec := ℝ × ℝ
abbrev Index := ℤ × ℤ

def rot (x : Vec) : Vec := ((x.1 - √3*x.2)/2, (√3*x.1 + x.2)/2)

def shift : Index ≃ Index where
  toFun i := (-i.2, i.1+i.2)
  invFun i := (i.1+i.2, -i.1)
  left_inv i := by ext <;> simp
  right_inv i := by ext <;> simp

def site (a : ℝ) (i : Index) : Vec :=
  (a * ((i.1:ℝ) + i.2/2), a * √3 * i.2 / 2)

theorem rot_site (a : ℝ) (i : Index) : rot (site a i) = site a (shift i) := by
  ext <;> simp [rot,site,shift] <;> ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem rot_add (x y : Vec) : rot (x+y) = rot x + rot y := by
  ext <;> simp [rot] <;> ring

theorem rot_sub (x y : Vec) : rot (x-y) = rot x - rot y := by
  ext <;> simp [rot] <;> ring

def kernel (g : Strain) (x : Vec) :=
  (√((1 + g.a)*x.1^2 + 2*g.b*x.1*x.2 + (1 + g.c)*x.2^2))⁻¹

theorem kernel_rot (g : Strain) (x : Vec) : kernel g.turn x = kernel g (rot x) := by
  unfold kernel Strain.turn rot
  dsimp
  congr 2
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- The term for the zero vector omits the atom self-interaction because
Lean assigns inverse zero the value zero. -/
def term (μ : Measure Vec) (g : Strain) (v : Vec) :=
  kernel g v - 2 * (∫ y, kernel g (v+y) ∂μ) +
    ∫ y, ∫ x, kernel g (v+y-x) ∂μ ∂μ

def J (μ : Measure Vec) (a : ℝ) (g : Strain) :=
  ∑' i : Index, term μ g (site a i)

theorem kernel_meas (g : Strain) : Measurable (kernel g) := by
  have c : Continuous (fun x : Vec => √((1+g.a)*x.1^2 + 2*g.b*x.1*x.2 + (1+g.c)*x.2^2)) := by
    fun_prop
  exact c.measurable.inv

theorem term_rot {μ : Measure Vec} [IsFiniteMeasure μ] (inv : μ.map rot = μ)
    (g : Strain) (v : Vec) : term μ g.turn v = term μ g (rot v) := by
  have changeVar (f : Vec → ℝ) (hf : StronglyMeasurable f) :
      (∫ x, f (rot x) ∂μ) = ∫ x, f x ∂μ := by
    have c : Continuous rot := by unfold rot; fun_prop
    rw [← integral_map c.measurable.aemeasurable hf.aestronglyMeasurable, inv]
  have add : (∫ y, kernel g (rot v + rot y) ∂μ) = ∫ y, kernel g (rot v + y) ∂μ :=
    changeVar (fun y => kernel g (rot v + y))
      ((kernel_meas _).comp (measurable_const.add measurable_id)).stronglyMeasurable
  have shiftx (p : Vec) : (∫ x, kernel g (p - rot x) ∂μ) = ∫ x, kernel g (p - x) ∂μ :=
    changeVar (fun x => kernel g (p - x))
      ((kernel_meas _).comp (measurable_const.sub measurable_id)).stronglyMeasurable
  have double : StronglyMeasurable (fun p : Vec × Vec => kernel g (rot v + p.1 - p.2)) :=
    ((kernel_meas _).comp ((measurable_const.add measurable_fst).sub measurable_snd)).stronglyMeasurable
  simp only [term, kernel_rot, rot_add, rot_sub, add, shiftx]
  rw [changeVar (fun y => ∫ x, kernel g (rot v + y - x) ∂μ) double.integral_prod_right']

theorem J_rot {μ : Measure Vec} [IsFiniteMeasure μ] (inv : μ.map rot = μ)
    (a : ℝ) (g : Strain) : J μ a g.turn = J μ a g := by
  simp only [J, term_rot inv, rot_site]
  exact shift.tsum_eq (fun i => term μ g (site a i))

end Planar
end Thomson.Competitor
