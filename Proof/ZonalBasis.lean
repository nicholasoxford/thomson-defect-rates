module

public import Addition

@[expose] public section

/-!
# Extracting a real spherical family from zonal reproducing kernels

A continuous projection kernel of integer trace m splits into m
continuous orthonormal functions. The construction removes one
normalized row at a time. The trace decreases by one and a residual
of trace zero vanishes everywhere by the projection identity itself.
-/
noncomputable section
namespace Thomson.ZonalBasis
open MeasureTheory Real Legendre RoundCenter Spherical
attribute [local instance] sphMeas sphBor

abbrev Row := Center → ℝ
abbrev Matrix := Center → Row

def pair (f g : Row) := ∫ y, f y * g y ∂round

theorem pair_comm (f g : Row) : pair f g = pair g f := by
  unfold pair
  simp_rw [mul_comm (f _)]

theorem pair_scale (a : ℝ) (f g : Row) :
    pair (fun x => a * f x) g = a * pair f g := by
  unfold pair
  simp_rw [mul_assoc, integral_const_mul]

theorem pair_sub {f g u : Row} (hf : Continuous f) (hg : Continuous g) (hu : Continuous u)
    (a : ℝ) : pair (fun x => f x - a * u x) g = pair f g - a * pair u g := by
  unfold pair
  simp only [sub_mul, mul_assoc]
  erw [integral_sub (integrable (hf.mul hg))
    (integrable (continuous_const.mul (hu.mul hg))), integral_const_mul]
  rfl

def trace (K : Matrix) := ∫ x, K x x ∂round

structure Projection (K : Matrix) : Prop where
  cont : ∀ x, Continuous (K x)
  diag : Continuous (fun x => K x x)
  law : ∀ x y, pair (K x) (K y) = K x y

/-- A newly extracted unit row. The last property preserves orthogonality
with every other degree under subsequent row subtraction. -/
structure UnitRow (K : Matrix) (u : Row) : Prop where
  cont : Continuous u
  norm : pair u u = 1
  value : ∀ x, pair (K x) u = u x
  test : ∀ g : Row, (∀ x, pair (K x) g = 0) → pair u g = 0

def remove (K : Matrix) (u : Row) : Matrix := fun x y => K x y - u x * u y

variable {K : Matrix} {u : Row}

theorem Projection.nonneg (h : Projection K) (x : Center) : 0 ≤ K x x := by
  rw [← h.law]
  exact integral_nonneg fun _ => mul_self_nonneg _

theorem Projection.extract (h : Projection K) {p : Center} (hp : 0 < K p p) :
    ∃ u, UnitRow K u := by
  let r := √(K p p)
  let v : Row := fun x => r⁻¹ * K p x
  have row (x : Center) : pair (K x) v = v x := by
    rw [pair_comm]
    unfold v
    rw [pair_scale, h.law]
  have unit : pair v v = 1 := by
    have hr : 0 < r := Real.sqrt_pos.mpr hp
    have hr2 : r * r = K p p := Real.mul_self_sqrt hp.le
    rw [show pair v v = r⁻¹ * pair (K p) v from pair_scale _ _ _, row]
    change r⁻¹ * (r⁻¹ * K p p) = 1
    rw [← hr2]
    field_simp
  refine ⟨v,continuous_const.mul (h.cont p),unit,row,?_⟩
  intro g hg
  unfold v
  rw [pair_scale, hg, mul_zero]

theorem remove_cont (h : Projection K) (a : UnitRow K u) (p : Center) :
    Continuous (remove K u p) := (h.cont p).sub (continuous_const.mul a.cont)

theorem removes (h : Projection K) (a : UnitRow K u) (p : Center) :
    pair (remove K u p) u = 0 := by
  unfold remove
  rw [pair_sub (h.cont p) a.cont a.cont,a.norm,a.value,mul_one,sub_self]

theorem Projection.deflate (h : Projection K) (a : UnitRow K u) : Projection (remove K u) := by
  refine ⟨remove_cont h a,h.diag.sub (a.cont.mul a.cont),?_⟩
  intro x y
  have eq : pair (remove K u x) (K y) = K x y - u x * u y := by
    unfold remove
    rw [pair_sub (h.cont x) (h.cont y) a.cont,h.law,pair_comm u,a.value]
  rw [pair_comm]
  change pair (fun z => K y z - u y * u z) (remove K u x) = _
  rw [pair_sub (h.cont y) (remove_cont h a x) a.cont,pair_comm u,removes h a,
    mul_zero,sub_zero,pair_comm,eq]
  rfl

theorem trace_remove (h : Projection K) (a : UnitRow K u) :
    trace (remove K u) = trace K - 1 := by
  unfold trace remove
  erw [integral_sub (integrable h.diag) (integrable (a.cont.mul a.cont))]
  exact congrArg (_ - ·) a.norm

theorem Projection.zero (h : Projection K) (t : trace K = 0) (x y : Center) :
    K x y = 0 := by
  have hxx : K x x = 0 := by
    by_contra ne
    obtain ⟨v,a⟩ := h.extract (lt_of_le_of_ne (h.nonneg x) (Ne.symm ne))
    have nn : 0 ≤ trace (remove K v) := integral_nonneg (h.deflate a).nonneg
    rw [trace_remove h a,t] at nn
    norm_num at nn
  have ae : (fun z => K x z * K x z) =ᵐ[RoundCenter.round] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) (integrable
      ((h.cont x).mul (h.cont x)))).mp ((h.law x x).trans hxx)
  rw [← h.law, pair]
  apply (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [ae] with z hz
  change K x z * K x z = 0 at hz
  rw [mul_self_eq_zero.mp hz,zero_mul]

/-- The orthonormal expansion also records that any test function
orthogonal to all rows is orthogonal to all basis elements. -/
structure Frame (K : Matrix) (m : ℕ) where
  row : Fin m → Row
  cont : ∀ i, Continuous (row i)
  orth : ∀ i j, pair (row i) (row j) = if i = j then 1 else 0
  sum : ∀ x y, ∑ i, row i x * row i y = K x y
  test : ∀ g : Row, Continuous g → (∀ x, pair (K x) g = 0) → ∀ i, pair (row i) g = 0

def prepend {m : ℕ} (h : Projection K) (a : UnitRow K u) (R : Frame (remove K u) m) :
    Frame K (m+1) where
  row := Fin.cons u R.row
  cont := by
    intro i
    cases i using Fin.cases with
    | zero => exact a.cont
    | succ i => simpa using R.cont i
  orth := by
    have test := R.test u a.cont (removes h a)
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact a.norm
    · simp [pair_comm u,test,Ne.symm (Fin.succ_ne_zero _)]
    · simp [test]
    · simp [R.orth]
  sum := by
    intro x y
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,R.sum,remove]
    ring
  test := by
    intro g hg zero i
    have ug := a.test g zero
    cases i using Fin.cases with
    | zero => exact ug
    | succ i =>
      simp only [Fin.cons_succ]
      refine R.test g hg ?_ i
      intro x
      unfold remove
      rw [pair_sub (h.cont x) hg a.cont,zero,ug,mul_zero,sub_zero]

theorem decompose (m : ℕ) (h : Projection K) (t : trace K = (m:ℝ)) : Nonempty (Frame K m) := by
  induction m generalizing K with
  | zero =>
    rw [Nat.cast_zero] at t
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun x y => by simp [h.zero t],fun _ _ _ i => Fin.elim0 i⟩⟩
  | succ m ih =>
    have pos : ∃ x, 0 < K x x := by
      by_contra! bad
      have nonpos : trace K ≤ 0 := integral_nonpos bad
      rw [t] at nonpos
      exact (by positivity : 0 < ((m+1:ℕ):ℝ)).not_ge nonpos
    obtain ⟨p,hp⟩ := pos
    obtain ⟨u,a⟩ := h.extract hp
    have reduced : trace (remove K u) = (m:ℝ) := by
      rw [trace_remove h a,t,Nat.cast_succ,add_sub_cancel_right]
    obtain ⟨R⟩ := ih (h.deflate a) reduced
    exact ⟨prepend h a R⟩

/-- The probability-normalized zonal kernel of degree j. -/
def kernel (j : ℕ) (p q : Center) := (2*(j:ℝ)+1) * L j (height p q)

/-- The only spherical identity required by this construction. -/
def Reproduces : Prop := ∀ (j k : ℕ) (x y : Center),
  (∫ z, kernel j x z * kernel k y z ∂round) = if j = k then kernel j x y else 0

theorem kernel_cont (j : ℕ) (p : Center) : Continuous (kernel j p) :=
  continuous_const.mul ((continuous_L j).comp (height_cont p))

theorem kernel_diag (j : ℕ) (p : Center) : kernel j p p = 2*(j:ℝ)+1 := by
  rw [kernel,height_self,L_one,mul_one]

theorem kernel_trace (j : ℕ) : trace (kernel j) = ((2*j+1:ℕ):ℝ) := by
  simp [trace,kernel_diag,integral_const,probReal_univ]

theorem projection (hyp : Reproduces) (j : ℕ) : Projection (kernel j) where
  cont := kernel_cont j
  diag := by simp only [kernel_diag]; exact continuous_const
  law := fun x y => (hyp j j x y).trans (ite_eq_left rfl)

def basis (hyp : Reproduces) (j : ℕ) : Frame (kernel j) (2*j+1) :=
  Classical.choice (decompose _ (projection hyp j) (kernel_trace j))

theorem levels_orth (hyp : Reproduces) {j k : ℕ} (ne : j ≠ k)
    (i : Fin (2*j+1)) (l : Fin (2*k+1)) :
    pair ((basis hyp j).row i) ((basis hyp k).row l) = 0 := by
  refine (basis hyp j).test _ ((basis hyp k).cont l) ?_ i
  intro x
  rw [pair_comm]
  refine (basis hyp k).test _ (kernel_cont j x) ?_ l
  intro y
  exact (hyp k j y x).trans (ite_eq_right ne.symm)

/-- Degree and coordinate are bundled, then enumerated once. -/
abbrev Index := (j : ℕ) × Fin (2*j+1)

def enumerate : Index ≃ ℕ := by
  let a : ℕ → Index := fun j => ⟨j,0⟩
  letI : Infinite Index := Infinite.of_injective a (by
    intro i j e
    exact congrArg Sigma.fst e)
  letI := Classical.choice (nonempty_denumerable Index)
  exact Denumerable.eqv Index

def block (j : ℕ) : Fin (2*j+1) ↪ ℕ :=
  (Function.Embedding.sigmaMk j).trans enumerate.toEmbedding

theorem block_apply (j : ℕ) (i : Fin (2*j+1)) :
    block j i = enumerate ⟨j,i⟩ := rfl

theorem block_mem (i j : ℕ) :
    i ∈ Finset.univ.map (block j) ↔ (enumerate.symm i).1 = j := by
  obtain ⟨⟨k,l⟩,rfl⟩ := enumerate.surjective i
  rw [enumerate.symm_apply_apply,Finset.mem_map]
  constructor
  · rintro ⟨a,_,ha⟩
    rw [block_apply] at ha
    exact (congrArg Sigma.fst (enumerate.injective ha)).symm
  · intro e
    change k = j at e
    subst j
    exact ⟨l,Finset.mem_univ _,rfl⟩

def raw (hyp : Reproduces) (i : Index) : Row := (basis hyp i.1).row i.2

def Y (hyp : Reproduces) (i : ℕ) : Row := raw hyp (enumerate.symm i)

theorem Y_apply (hyp : Reproduces) (j : ℕ) (l : Fin (2*j+1)) :
    Y hyp (enumerate ⟨j,l⟩) = (basis hyp j).row l := by
  rw [Y,enumerate.symm_apply_apply]
  rfl

theorem Y_orth (hyp : Reproduces) (i k : ℕ) :
    pair (Y hyp i) (Y hyp k) = if i = k then 1 else 0 := by
  obtain ⟨⟨j,l⟩,rfl⟩ := enumerate.surjective i
  obtain ⟨⟨s,r⟩,rfl⟩ := enumerate.surjective k
  simp only [Y_apply,Equiv.apply_eq_iff_eq]
  by_cases e : j = s
  · subst s
    simp [(basis hyp j).orth]
  · rw [levels_orth hyp e,ite_eq_right (fun eq => e (Sigma.mk.inj eq).1)]

/-- Construction on precisely the index type used by the Sobolev and
positive-kernel arguments. No completeness assumption is needed. -/
def modes (hyp : Reproduces) : Modes ℕ where
  Y := Y hyp
  degree := fun i => (enumerate.symm i).1
  level := fun j => Finset.univ.map (block j)
  mem := block_mem
  cont := fun i => (basis hyp _).cont _
  orth := Y_orth hyp
  addition := by
    intro j x y
    rw [Finset.sum_map]
    simp only [block_apply,Y_apply]
    exact (basis hyp j).sum x y

end Thomson.ZonalBasis
