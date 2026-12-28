module

public import DyadicGeoModes

@[expose] public section

/-!
# From a quantized cap period and spectral estimates to the shell inequality
The remaining geometry is isolated in Connection and its uniform version.
All scale sizes are the explicit fields of DyadicGeo, not existential inputs.
-/

noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} {x : Ground n} {t z α B : ℝ} {j : ℕ}

def size (x : Ground n) (t z : ℝ) (j i : ℕ) :=
  if i = j then bulkSize x t (radius z i) else innerSize x t (radius z i)

def part (x : Ground n) (t z : ℝ) (j i : ℕ) :=
  size x t z j i / √(radius z i)

def total (x : Ground n) (t z : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), part x t z j i

theorem size_nonneg (x : Ground n) (t z : ℝ) (j i : ℕ) :
    0 ≤ size x t z j i := by
  unfold size
  split <;> exact Real.sqrt_nonneg _

theorem part_nonneg (x : Ground n) (t z : ℝ) (j i : ℕ) :
    0 ≤ part x t z j i :=
  div_nonneg (size_nonneg _ _ _ _ _) (Real.sqrt_nonneg _)

theorem total_eq (x : Ground n) (t z : ℝ) (j : ℕ) :
    total x t z j =
      X z j (fun i => innerSize x t (radius z i)) (bulkSize x t (radius z j)) := by
  rw [total,Finset.sum_range_succ,X]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [part,size,ite_eq_right (Finset.mem_range.mp hi).ne]
  · simp [part,size]

theorem shell_of_total (ht : 0 ≤ t) (ht' : t < 1/100000)
    (zp : 0 < z) (small : radius z j ≤ 1/8)
    {c : ℝ} (low : c ≤ total x t z j) :
    Shell (h n) t (C (errors n x) t) (D (errors n x) t : ℝ) c 11 z j := by
  refine ⟨fun i => innerSize x t (radius z i),bulkSize x t (radius z j),?_,
    bulk_bound x t (by unfold radius; positivity) small, low.trans_eq (total_eq _ _ _ _)⟩
  intro i hi
  have sub : radius z i ≤ radius z j := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi.le) zp.le
  exact inner_bound x ht ht' (by unfold radius; positivity) (sub.trans small)

/-- Identifying the curvature as the sum of linear shell contributions,
up to the weak error of the nonlinear term and a truncation allowance.
We quantify over all Lipschitz tests, so this hypothesis does not depend
on the sign or the choice of the detecting cap average. -/
def Resolution (A : Spherical.Modes ℕ) (x : Ground n)
    (t z : ℝ) (j : ℕ) (B α : ℝ) (g : Center → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (v : ℕ → ℕ → ℝ),
    (∀ i ≤ j, modesBound A s (v i) B (size x t z j i) (radius z i)) ∧
    ∀ f : Center → ℝ, (∀ p q, |f p-f q| ≤ α * dist p.val q.val) →
      |(∫ p, f p * g p ∂round) - ∑ i ∈ Finset.range (j+1), linear A s (v i) f| ≤
        α^2/4 + B * ∑ i ∈ Finset.range (j+1), (part x t z j i)^2

def lowerConst (B α : ℝ) := min 1 (1/(2*(12*B/α^2)))

theorem lowerConst_pos (bp : 1 ≤ B) (ha : 0 < α) : 0 < lowerConst B α := by
  have b : 0 < B := by linarith
  unfold lowerConst
  positivity

variable {A : Spherical.Modes ℕ} {g : Center → ℝ}

theorem total_of_test (zp : 0 < z) (bp : 1 ≤ B) (ha : 0 < α) (hs : α ≤ 1/10)
    (res : Resolution A x t z j B α g)
    {b : Center → ℝ} (hb : Measurable b) (bounded : ∀ p, |b p| ≤ 1)
    (test : α^2/2 ≤ ∫ p, CapLip.average α b p * g p ∂round) :
    lowerConst B α ≤ total x t z j := by
  obtain ⟨s,v,bd,err⟩ := res
  have e := (abs_le.mp (err _ (CapLip.lip ha.le hb bounded))).2
  have le (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
      linear A s (v i) (CapLip.average α b) ≤ 3*B * part x t z j i :=
    cap_estimate A bp (size_nonneg _ _ _ _ _) (by unfold radius; positivity)
      ha hs hb bounded (bd i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have sum := Finset.sum_le_sum le
  rw [← Finset.mul_sum] at sum
  have nn (i : ℕ) (_ : i ∈ Finset.range (j+1)) := part_nonneg x t z j i
  have pos := Finset.sum_nonneg nn
  have sq := Finset.sum_sq_le_sq_sum_of_nonneg nn
  have bp' : 0 < B := by linarith
  apply quadratic (by positivity : 0 < 12*B/α^2) pos
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [test,e,sum,mul_le_mul_of_nonneg_left sq bp'.le,
    mul_nonneg bp'.le (sq_nonneg (∑ i ∈ Finset.range (j+1), part x t z j i))]

/-- Signed holonomy may be computed only on a measurable set containing
half the centers. The disk enclosed by a circle may include a hole. -/
def Period (α : ℝ) (g : Center → ℝ) : Prop :=
  Measurable g ∧ Integrable g round ∧ ∃ good : Set Center, MeasurableSet good ∧
    1/2 ≤ round.real good ∧ ∀ p ∈ good, ∃ k : ℤ,
      |CapLip.average α g p| = |(k : ℝ) * (π/3) - 2*π*cos α|

theorem total_of_period (zp : 0 < z) (bp : 1 ≤ B) (ha : 0 < α) (hs : α ≤ 1/10)
    (res : Resolution A x t z j B α g) (per : Period α g) :
    lowerConst B α ≤ total x t z j := by
  obtain ⟨hg,ig,good,hm,mass,period⟩ := per
  obtain ⟨b,hb,bd,_,lo⟩ := CapLip.quantized_test ha.le hs hg ig hm period
  exact total_of_test zp bp ha hs res hb bd
    (le_trans (by linarith only [mul_le_mul_of_nonneg_right mass (sq_nonneg α)]) lo)

/-- An integer charge at each marked site automatically supplies the
quantization. This is an optional exact discrete instance of Period. -/
theorem charge_period {M H : ℝ} (hm : 1 ≤ M) (hh : 1 ≤ H) (hn : 0 < n)
    (x : Ground n) (ht : 0 ≤ t) (ht' : t < 1/100000)
    (few : (D (errors n x) t : ℝ) ≤ M / h n)
    (thin : H * h n ≤ testRadius M H) (k : Fin n → ℤ) :
    Period (testRadius M H) (Charge.density (marked x.val t) (site x) k (H*h n)) := by
  have top : t ≤ 1/1000 := by linarith only [ht']
  have pos : 0 < H*h n := mul_pos (by linarith) (h_pos hn)
  have f := (le_div_iff₀ (h_pos hn)).mp few
  change (D (cappedErrors n x) t : ℝ) * h n ≤ M at f
  rw [radial_eq_tail x ht ht', h, ← div_eq_mul_inv] at f
  refine ⟨Charge.density_measurable _ _ _ _, Charge.density_integrable _ _ _ _,
    safe (marked x.val t) (site x) (testRadius M H) (H*h n), safe_meas,
    safe_mass (radius_range hm hh).1.le pos.le (small_windows hm hh x top f),?_⟩
  intro p hp
  exact (density_period (p := site x) k pos thin (radius_range hm hh).2 hp).imp
    (fun _ h => congrArg abs h)


/-- The remaining analytic construction, with no shell bounds included.
The two estimates in Resolution refer to the expansion of the linear
part, while the absolute residual allows a weak quadratic error and
finite spectral truncation. -/
def Connection : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ α B L w τ : ℝ,
    0 < α ∧ α ≤ 1/10 ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ (g : Center → ℝ) (A : Spherical.Modes ℕ),
          Period α g ∧ Resolution A x t (L*h n) j B α g

theorem geometry_of_connection (conn : Connection) : Geometry := by
  intro M hm
  obtain ⟨α,B,L,w,τ,ha,hs,bp,lp,wp,tp,ev⟩ := conn M hm
  refine ⟨lowerConst B α,11,L,min w (1/16),min τ (1/200000),lowerConst_pos bp ha,
    by norm_num,lp,by positivity,by positivity,?_⟩
  filter_upwards [ev,eventually_gt_atTop 0] with n assumeGeom hn
  intro x t ht top few j range
  obtain ⟨g,A,period,res⟩ := assumeGeom x t ht (top.trans (min_le_left _ _)) few j
    (by linarith only [range,min_le_left w (1/16)])
  have zp := mul_pos lp (h_pos hn)
  exact shell_of_total ht.le (by linarith only [top,min_le_right τ (1/200000)]) zp
    (by linarith only [range,min_le_right w (1/16)])
    (total_of_period zp bp ha hs res period)

end Thomson.DyadicGeo
