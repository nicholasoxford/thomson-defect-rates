module

public import RoundCenter
public import DyadicGeoShell
public import HoleSpan
public import EmailProof

@[expose] public section

-- GeoMotion
/-!
# Moving a spherical center with sharp uniform displacement

Reflect in the hyperplane normal to p, then in the orthogonal complement
of p+q. For antipodal points the second map is the identity and the
diameter bound suffices. Otherwise apply Cauchy–Schwarz after subtracting
the components parallel to p.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real Submodule

private theorem projected_cs (p v x : Point) (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    (inner ℝ v x - inner ℝ p v * inner ℝ p x)^2 ≤
      (‖v‖^2 - (inner ℝ p v)^2) * (1 - (inner ℝ p x)^2) := by
  have norm (y : Point) :
      ‖y - inner ℝ p y • p‖^2 = ‖y‖^2 - (inner ℝ p y)^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm p y,
      norm_smul,Real.norm_eq_abs,hp,mul_one,sq_abs]
    ring
  have dot : inner ℝ (v - inner ℝ p v • p) (x - inner ℝ p x • p) =
      inner ℝ v x - inner ℝ p v * inner ℝ p x := by
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm p v,
      real_inner_self_eq_norm_sq,hp]
    ring
  have e := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (v - inner ℝ p v • p) (x - inner ℝ p x • p)) 2
  rwa [sq_abs,dot,mul_pow,norm,norm,hx,one_pow] at e

private theorem displacement (p v x : Point) (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (nz : v ≠ 0) (bisect : ‖v‖^2 = 2 * inner ℝ p v) :
    dist ((ℝ ∙ p)ᗮ.reflection x) ((ℝ ∙ v)ᗮ.reflection x) ^ 2 ≤ 4 - ‖v‖^2 := by
  let b := inner ℝ v x / ‖v‖^2
  have r : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr nz) 2
  have eq : b * ‖v‖^2 = inner ℝ v x := div_mul_cancel₀ _ r.ne'
  have cs := projected_cs p v x hp hx
  rw [← eq] at cs
  have form (u : Point) : (ℝ ∙ u).reflection x =
      (2 * (inner ℝ u x / ‖u‖^2)) • u - x := by
    rw [reflection_singleton_apply,mul_smul,two_smul ℝ,two_smul ℕ]
    rfl
  rw [reflection_orthogonal_apply,reflection_orthogonal_apply,dist_neg_neg,
    form,form,hp,one_pow,div_one,dist_eq_norm,sub_sub_sub_cancel_right]
  change ‖(2 * inner ℝ p x) • p - (2*b) • v‖^2 ≤ _
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,hp,mul_one,sq_abs,mul_pow (|2*b|),sq_abs]
  apply (mul_le_mul_iff_right₀ r).mp
  linarith only [cs,congrArg (fun u : ℝ => u^2) bisect]

theorem moving_isometry (p q : Center) :
    ∃ E : Point ≃ₗᵢ[ℝ] Point, E p.val = q.val ∧
      ∀ x : Center, dist (E x.val) x.val ≤ dist p.val q.val := by
  let v := p.val + q.val
  let R := (ℝ ∙ p.val)ᗮ.reflection
  let S := (ℝ ∙ v)ᗮ.reflection
  have start : R p.val = -p.val := reflection_orthogonalComplement_singleton_eq_neg _
  have finish : S p.val = -q.val := by
    have e : ‖p.val‖ = ‖-q.val‖ := by rw [norm_neg,p.property,q.property]
    simpa only [S,v,sub_neg_eq_add] using reflection_sub e
  refine ⟨R.trans S,by rw [LinearIsometryEquiv.trans_apply,start,map_neg,finish,neg_neg],?_⟩
  intro x
  have norm : ‖v‖^2 = 2 * inner ℝ p.val v := by
    rw [show v = p.val + q.val from rfl,norm_add_sq_real,inner_add_right,
      real_inner_self_eq_norm_sq,p.property,q.property]
    ring
  have diff : dist p.val q.val ^ 2 = 4 - ‖v‖^2 := by
    rw [dist_eq_norm,norm_sub_sq_real,show v = p.val + q.val from rfl,
      norm_add_sq_real,p.property,q.property]
    ring
  by_cases zero : v = 0
  · rw [zero,norm_zero] at diff
    have far := dist_le_norm_add_norm ((R.trans S) x.val) x.val
    rw [(R.trans S).norm_map,x.property] at far
    exact far.trans (by nlinarith [dist_nonneg (x := p.val) (y := q.val)])
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [diff,LinearIsometryEquiv.trans_apply,← S.isometry.dist_eq]
  rw [show S (S (R x.val)) = R x.val from reflection_involutive _ _]
  exact displacement p.val v x.val p.property x.property zero norm

end Thomson.DyadicGeo

end

-- GeoMollifier
/-! A polynomial approximate identity for normalized area on the sphere.
Its second moment is taken in chordal distance. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def moll (k : ℕ) (t : ℝ) := ((k:ℝ)+1)*((1+t)/2)^k

theorem moll_cont (k : ℕ) : Continuous (moll k) := by
  unfold moll
  fun_prop

theorem moll_nonneg (k : ℕ) (z p : Center) : 0 ≤ moll k (height z p) := by
  have h : 0 ≤ 1 + height z p := by linarith only [(height_bounds z p).1]
  unfold moll
  positivity

theorem moll_mass (k : ℕ) (z : Center) : (∫ p, moll k (height z p) ∂round) = 1 := by
  have eq := map_slice z (le_refl (-1))
  have full : slice z (-1) = univ := eq_univ_iff_forall.mpr (fun p => (height_bounds z p).1)
  rw [full, Measure.restrict_univ] at eq
  rw [← integral_map (height_cont z).measurable.aemeasurable
    (moll_cont k).aestronglyMeasurable, eq, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have der (t : ℝ) : HasDerivAt (fun x : ℝ => 2 * ((1+x)/2)^(k+1)) (moll k t) t := by
    apply (((((hasDerivAt_id' t).const_add 1).div_const 2).pow (k+1)).const_mul 2).congr_deriv
    simp only [Nat.cast_succ, Nat.add_sub_cancel, moll]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    ((moll_cont k).intervalIntegrable _ _)]
  norm_num

theorem moll_sq (k : ℕ) (z : Center) :
    (∫ p, moll k (height z p) * (dist z.val p.val)^2 ∂round) = 4/((k:ℝ)+2) := by
  have hi (j : ℕ) : Integrable (fun p => moll j (height z p)) round :=
    Spherical.integrable ((moll_cont j).comp (height_cont z))
  have iden (p : Center) :
      moll k (height z p) * (dist z.val p.val)^2 =
        4 * moll k (height z p) -
          (4*((k:ℝ)+1)/((k:ℝ)+2)) * moll (k+1) (height z p) := by
    rw [CapLip.dist_sq]
    simp only [moll, height, Nat.cast_succ, pow_succ]
    field_simp
    ring
  simp_rw [iden]
  rw [integral_sub ((hi k).const_mul _) ((hi (k+1)).const_mul _),
    integral_const_mul, integral_const_mul, moll_mass, moll_mass]
  field_simp
  ring

end Thomson.DyadicGeo

end

-- GeoLegendre
/-!
# Finite Legendre expansion of the polynomial averaging kernel

Each multiplication by the affine variable increases the degree by at
most one. The factor `2*j+1` converts the Legendre expansion to the
addition-formula normalization for probability measure on the sphere.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Legendre

private theorem moll_span (k : ℕ) : Hole.Span k (fun t => ((1+t)/2)^k) := by
  induction k with
  | zero =>
    simpa [L] using (Hole.Span.basis (m := 0) (k := 0) le_rfl)
  | succ k ih =>
    have e : (fun t : ℝ => ((1+t)/2)^(k+1)) =
        (fun t => (1/2)*(((1+t)/2)^k + t*((1+t)/2)^k)) := by
      funext t
      rw [pow_succ]
      ring
    rw [e]
    exact ((ih.mono (Nat.le_succ k)).add ih.times_t).scale _

theorem moll_expansion (k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ t : ℝ, ((k:ℝ)+1)*((1+t)/2)^k =
      ∑ j ∈ Finset.range (k+1), c j * ((2*(j:ℝ)+1) * Legendre.L j t) := by
  obtain ⟨a,ha⟩ := (moll_span k).scale ((k:ℝ)+1)
  refine ⟨fun j => a j / (2*(j:ℝ)+1),fun t => ?_⟩
  refine (ha t).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Thomson.DyadicGeo

end

-- GeoBand
/-!
# Finite harmonic representation of the spherical averaging kernel

The addition formula identifies each polynomial degree with a full
harmonic level. The levels are disjoint because each mode has one degree.
-/
noncomputable section
namespace Thomson.DyadicGeo
open RoundCenter Spherical

theorem band_expansion (A : Spherical.Modes ℕ) (k : ℕ) :
    ∃ (s : Finset ℕ) (d : ℕ → ℝ), ∀ p q : Center, moll k (height p q) =
      ∑ i ∈ s, d i * A.Y i p * A.Y i q := by
  obtain ⟨c,hc⟩ := moll_expansion k
  have disj : (↑(Finset.range (k+1)) : Set ℕ).PairwiseDisjoint A.level := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun r hi hj =>
      ne (((A.mem r i).mp hi).symm.trans ((A.mem r j).mp hj))
  refine ⟨(Finset.range (k+1)).biUnion A.level,fun i => c (A.degree i),fun p q => ?_⟩
  rw [moll,hc,Finset.sum_biUnion disj]
  apply Finset.sum_congr rfl
  intro j _
  rw [← A.addition,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [(A.mem i j).mp hi,mul_assoc]

end Thomson.DyadicGeo

end

-- GeoMultiplier
/-! Finite harmonic multipliers of the averaging kernel are bounded by one. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {A : Modes ℕ} {s : Finset ℕ} {d : ℕ → ℝ} {k : ℕ}

theorem multiplier_at
    (band : ∀ p q : Center, moll k (height p q) = ∑ i ∈ s, d i * A.Y i p * A.Y i q)
    {i : ℕ} (hi : i ∈ s) (p : Center) :
    (∫ q, moll k (height p q) * A.Y i q ∂round) = d i * A.Y i p := by
  have eq := A.combination_mode s (fun j => d j * A.Y j p) i
  rw [ite_eq_left hi] at eq
  simp_rw [band]
  exact eq

theorem multiplier_bound
    (band : ∀ p q : Center, moll k (height p q) = ∑ i ∈ s, d i * A.Y i p * A.Y i q)
    (i : ℕ) (hi : i ∈ s) : |d i| ≤ 1 := by
  have exists_pos : ∃ q, 0 < |A.Y i q| := by
    by_contra! h
    have zero (q : Center) : A.Y i q = 0 := abs_nonpos_iff.mp (h q)
    have norm := A.orth i i
    simp [zero] at norm
  obtain ⟨q,hq⟩ := exists_pos
  let : CompactSpace Center := compact_sphere
  obtain ⟨p,_,maximal⟩ := isCompact_univ.exists_isMaxOn ⟨q,mem_univ q⟩
    (A.cont i).abs.continuousOn
  have pos : 0 < |A.Y i p| := hq.trans_le (maximal (mem_univ q))

  have cm := (moll_cont k).comp (height_cont p)
  have bd (x : Center) : |moll k (height p x) * A.Y i x| ≤ moll k (height p x) * |A.Y i p| := by
    rw [abs_mul,abs_of_nonneg (moll_nonneg k p x)]
    exact mul_le_mul_of_nonneg_left (maximal (mem_univ x)) (moll_nonneg k p x)
  have e := integral_mono (μ := round) (integrable (cm.mul (A.cont i)).abs)
    (integrable (cm.mul continuous_const)) bd
  simp only [Pi.mul_apply,Function.comp_apply] at e
  have j := abs_integral_le_integral_abs.trans e
  rw [multiplier_at band hi p,abs_mul,integral_mul_const,moll_mass] at j
  exact (mul_le_mul_iff_left₀ pos).mp j

end Thomson.DyadicGeo

end

-- GeoApprox
/-! Uniform approximation of Lipschitz tests by spherical polynomials.
The bound depends only on the Lipschitz constant, allowing arbitrary
constant offsets. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical Filter Topology
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def smooth (k : ℕ) (f : Center → ℝ) (z : Center) :=
  ∫ p, moll k (height z p) * f p ∂round

variable {α : ℝ} {f : Center → ℝ}

theorem test_cont (ha : 0 ≤ α)
    (hf : ∀ p q : Center, |f p-f q| ≤ α * dist p.val q.val) : Continuous f := by
  have h : LipschitzWith ⟨α,ha⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq]
    exact hf p q
  exact h.continuous

theorem smooth_error (ha : 0 ≤ α)
    (hf : ∀ p q : Center, |f p-f q| ≤ α * dist p.val q.val) (k : ℕ) (z : Center) :
    |smooth k f z - f z| ≤ 2*α/√((k:ℝ)+2) := by
  let r := 2/√((k:ℝ)+2)
  have hr : 0 < r := by unfold r; positivity
  have er : r^2 = 4/((k:ℝ)+2) := by
    unfold r
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have cm := (moll_cont k).comp (height_cont z)
  have cf := test_cont ha hf
  have im : Integrable (fun p => moll k (height z p)) round := Spherical.integrable cm
  have isq : Integrable (fun p : Center => moll k (height z p) * dist z.val p.val ^ 2) round :=
    Spherical.integrable (cm.mul ((continuous_const.dist continuous_subtype_val).pow 2))
  have ifx : Integrable (fun p => moll k (height z p) * f p) round :=
    Spherical.integrable (cm.mul cf)
  have sub : smooth k f z - f z =
      ∫ p, moll k (height z p) * (f p - f z) ∂round := by
    simp_rw [mul_sub]
    rw [integral_sub ifx (im.mul_const _),
      integral_mul_const, moll_mass, one_mul, smooth]
  rw [sub]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ p, (moll k (height z p) * dist z.val p.val ^ 2 +
        r^2 * moll k (height z p)) * (α/(2*r)) ∂round := by
      refine integral_mono (Spherical.integrable (cm.mul (cf.sub continuous_const)).abs)
        ((isq.add (im.const_mul (r^2))).mul_const _) ?_
      intro p
      change |moll k (height z p) * (f p - f z)| ≤
        (moll k (height z p) * dist z.val p.val ^ 2 + r^2 * moll k (height z p)) * (α/(2*r))
      rw [abs_mul, abs_of_nonneg (moll_nonneg k z p), abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left (hf z p) (moll_nonneg k z p)).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [mul_nonneg (mul_nonneg (moll_nonneg k z p) ha)
        (sq_nonneg (dist z.val p.val - r))]
    _ = r * α := by
      rw [integral_mul_const, integral_add isq (im.const_mul _),
        integral_const_mul, moll_sq, moll_mass, ← er]
      field_simp
      ring
    _ = _ := by unfold r; ring

theorem smooth_close (ha : 0 ≤ α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ f : Center → ℝ,
      (∀ p q : Center, |f p-f q| ≤ α * dist p.val q.val) →
      ∀ z : Center, |smooth k f z - f z| ≤ ε := by
  have lin : Tendsto (fun k : ℕ => (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have lim := (Real.tendsto_sqrt_atTop.comp lin).const_div_atTop (2*α)
  filter_upwards [lim.eventually (ge_mem_nhds he)] with k hk
  exact fun _ hf z => (smooth_error ha hf k z).trans hk

end Thomson.DyadicGeo

end

-- GeoSmoothLip
/-! Smoothing commutes with the orthogonal group. We choose an isometry carrying the
first center to the second that moves every point by at most the chord
between the centers. Thus smoothing preserves the Lipschitz bound. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical Filter
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem smooth_act {f : Center → ℝ} (cf : Continuous f) (k : ℕ)
    (E : Point ≃ₗᵢ[ℝ] Point) (p : Center) :
    smooth k f (act E p) = smooth k (f ∘ act E) p := by
  have cg : Continuous (fun x => moll k (height (act E p) x) * f x) :=
    ((moll_cont k).comp (height_cont (act E p))).mul cf
  have map := integral_map (μ := round) (invariant E).measurable.aemeasurable
    cg.aestronglyMeasurable
  rw [(invariant E).map_eq] at map
  unfold smooth
  rw [map]
  apply integral_congr_ae
  filter_upwards with x
  have eq : height (act E p) (act E x) = height p x := E.inner_map_map _ _
  rw [eq]
  rfl

theorem smooth_lip {α : ℝ} {f : Center → ℝ} (ha : 0 ≤ α)
    (hf : ∀ p q : Center, |f p-f q| ≤ α * dist p.val q.val)
    (k : ℕ) (p q : Center) : |smooth k f p - smooth k f q| ≤ α * dist p.val q.val := by
  obtain ⟨E,eq,moves⟩ := moving_isometry p q
  have act_eq : act E p = q := Subtype.ext eq
  have ca : Continuous (act E) :=
    (E.continuous.comp continuous_subtype_val).subtype_mk _
  have cf := test_cont ha hf
  have cm := (moll_cont k).comp (height_cont p)
  have im : Integrable (fun x => moll k (height p x)) round := Spherical.integrable cm
  have i₁ : Integrable (fun x => moll k (height p x) * f x) round :=
    Spherical.integrable (cm.mul cf)
  have i₂ : Integrable (fun x => moll k (height p x) * (f ∘ act E) x) round :=
    Spherical.integrable (cm.mul (cf.comp ca))
  have rot := smooth_act cf k E p
  rw [act_eq] at rot
  rw [rot, smooth, smooth, ← integral_sub i₁ i₂]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, moll k (height p x) * (α * dist p.val q.val) ∂round := by
      refine integral_mono (i₁.sub i₂).abs (im.mul_const _) ?_
      intro x
      change |moll k (height p x) * f x - moll k (height p x) * f (act E x)| ≤
        moll k (height p x) * (α * dist p.val q.val)
      rw [← mul_sub,abs_mul,abs_of_nonneg (moll_nonneg k p x),abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        ((hf (act E x) x).trans (mul_le_mul_of_nonneg_left (moves x) ha))
        (moll_nonneg k p x)
    _ = _ := by rw [integral_mul_const,moll_mass,one_mul]

end Thomson.DyadicGeo

end

-- GeoWeakError
/-! Uniform approximation of the pairing against an integrable density.
The smoothing degree may depend on the density and the Lipschitz bound,
and works for all test functions in the class. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical Filter Topology
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem smooth_cont {f : Center → ℝ} (cf : Continuous f) (k : ℕ) :
    Continuous (smooth k f) := by
  let : CompactSpace Center := compact_sphere
  have c : Continuous (Function.uncurry
      (fun z p : Center => moll k (height z p) * f p)) :=
    ((moll_cont k).comp ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))).mul (cf.comp continuous_snd)
  unfold smooth
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := round) c isCompact_univ

theorem test_mul_integrable {g f : Center → ℝ} (ig : Integrable g round)
    (cf : Continuous f) : Integrable (fun p => f p * g p) round := by
  let : CompactSpace Center := compact_sphere
  obtain ⟨C,bd⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  refine ig.bdd_mul (c := C) cf.aestronglyMeasurable ?_
  filter_upwards with p
  exact bd p (mem_univ p)

theorem smooth_integral_close {α ε : ℝ} (ha : 0 ≤ α) (he : 0 < ε)
    {g : Center → ℝ} (ig : Integrable g round) :
    ∀ᶠ k : ℕ in atTop, ∀ f : Center → ℝ,
      (∀ p q : Center, |f p-f q| ≤ α * dist p.val q.val) →
      |(∫ p, f p*g p ∂round) - ∫ p, smooth k f p * g p ∂round| ≤ ε := by
  let M := ∫ p, |g p| ∂round
  have m : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have pos : 0 < 1+M := by positivity
  have δ : 0 < ε/(1+M) := div_pos he pos
  filter_upwards [smooth_close ha δ] with k close
  intro f hf
  have cf := test_cont ha hf
  have i := test_mul_integrable ig cf
  have j := test_mul_integrable ig (smooth_cont cf k)
  rw [← integral_sub i j]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ p, (ε/(1+M)) * |g p| ∂round := by
      refine integral_mono (i.sub j).abs (ig.abs.const_mul _) ?_
      intro p
      change |f p * g p - smooth k f p * g p| ≤ ε/(1+M) * |g p|
      rw [← sub_mul,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (close f hf p) (abs_nonneg _)
    _ = ε/(1+M)*M := integral_const_mul _ _
    _ ≤ ε/(1+M)*(1+M) := mul_le_mul_of_nonneg_left (by linarith) δ.le
    _ = ε := div_mul_cancel₀ ε pos.ne'

end Thomson.DyadicGeo

end

-- GeoDual
/-!
# Finite dual estimates for curvature coefficients

Testing the functional against its coefficients divided by the two
respective spectral weights recovers both bounds. Multipliers of
absolute value at most one preserve each bound.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical

private theorem cancel_pairing {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 ≤ b*a) : a ≤ b := by
  rcases ha.eq_or_lt with e|p
  · exact e.symm.trans_le hb
  · rw [sq] at h
    exact (mul_le_mul_iff_left₀ p).mp h

theorem modesBound_of_dual (A : Spherical.Modes ℕ) (s : Finset ℕ)
    (T : (Center → ℝ) → ℝ) {B U r : ℝ} (bp : 0 ≤ B)
    (hm : ∀ c : ℕ → ℝ, T (A.combination s c) = ∑ i ∈ s, c i * T (A.Y i))
    (h2 : ∀ c : ℕ → ℝ, (T (A.combination s c))^2 ≤
      B*U^2 * ∑ i ∈ s, (freq A i * c i)^2)
    (h1 : ∀ c : ℕ → ℝ, (T (A.combination s c))^2 ≤
      (B*U^2/r^2) * ∑ i ∈ s, freq A i * c i^2)
    (d : ℕ → ℝ) (hd : ∀ i ∈ s, |d i| ≤ 1) :
    modesBound A s (fun i => d i*T (A.Y i)/freq A i) B U r := by
  let v (i : ℕ) := T (A.Y i)/freq A i
  have dec (i : ℕ) (hi : i ∈ s) : (d i*T (A.Y i)/freq A i)^2 ≤ (v i)^2 := by
    rw [mul_div_assoc,mul_pow]
    have sqd : (d i)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hd i hi) 2
    exact mul_le_of_le_one_left (sq_nonneg _) sqd
  constructor
  · apply (Finset.sum_le_sum dec).trans
    apply cancel_pairing (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have e (i : ℕ) : (v i/freq A i)*T (A.Y i) = v i^2 := by
      unfold v
      ring
    have f (i : ℕ) : freq A i * (v i/freq A i) = v i :=
      mul_div_cancel₀ _ (freq_pos A i).ne'
    have test := h2 (fun i => v i/freq A i)
    rw [hm] at test
    simp only [e,f] at test
    exact test
  · apply (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (dec i hi) (freq_pos A i).le).trans
    apply cancel_pairing (Finset.sum_nonneg fun i _ =>
      mul_nonneg (freq_pos A i).le (sq_nonneg _)) (by positivity)
    have e (i : ℕ) : v i*T (A.Y i) = freq A i * v i^2 := by
      have hp := freq_pos A i
      unfold v
      field_simp
    have test := h1 v
    rw [hm] at test
    simp only [e] at test
    exact test

end Thomson.DyadicGeo

end

-- GeoWeak
/-! Finite test functions suffice for both linear estimates.
The expansion below is derived by averaging the test function.
No summability or pointwise convergence of raw harmonic sums is assumed.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical Real Set Filter Topology RoundCenter MeasureTheory StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def smoothCoeff (A : Modes ℕ) (d : ℕ → ℝ) (f : Center → ℝ) (i : ℕ) :=
  d i * ∫ x, f x * A.Y i x ∂round

theorem smooth_combination {A : Modes ℕ} {d : ℕ → ℝ} {s : Finset ℕ} {k : ℕ}
    (band : ∀ p q : Center, moll k (height p q) = ∑ i ∈ s, d i * A.Y i p * A.Y i q)
    {f : Center → ℝ} (cf : Continuous f) :
    smooth k f = A.combination s (smoothCoeff A d f) := by
  funext z
  have e := A.integral_combination s (fun i => d i*A.Y i z) f
    (fun i => integrable ((A.cont i).mul cf))
  simp only [Modes.combination,← band] at e
  rw [smooth,e,Modes.combination]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold smoothCoeff
  simp_rw [mul_comm (f _)]
  ring

/-- Bounds for a linear curvature term on the finite harmonic test space. -/
structure WeakBounds (A : Modes ℕ) (T : (Center → ℝ) → ℝ) (B U r : ℝ) : Prop where
  expansion : ∀ s c, T (A.combination s c) = ∑ i ∈ s, c i * T (A.Y i)
  second : ∀ s c, (T (A.combination s c))^2 ≤ B*U^2 * ∑ i ∈ s, (freq A i * c i)^2
  first : ∀ s c, (T (A.combination s c))^2 ≤ B*U^2/r^2 * ∑ i ∈ s, freq A i * c i^2

theorem WeakBounds.smoothed {A : Modes ℕ} {T : (Center → ℝ) → ℝ} {B U r : ℝ}
    (w : WeakBounds A T B U r) {d : ℕ → ℝ} {s : Finset ℕ} {k : ℕ}
    (band : ∀ p q : Center, moll k (height p q) = ∑ i ∈ s, d i * A.Y i p * A.Y i q)
    {f : Center → ℝ} (cf : Continuous f) :
    T (smooth k f) = linear A s (fun i => d i*T (A.Y i)/freq A i) f := by
  rw [smooth_combination band cf,w.expansion,linear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_cancel₀ _ (freq_pos A i).ne',smoothCoeff]
  ring

end Thomson.DyadicGeo

end

-- GeoResolution
/-! Passing from weak estimates on finite sums to a simultaneous finite
resolution for the entire Lipschitz class. -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical Real Set Filter Topology RoundCenter MeasureTheory StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ}

/-- The weak comparison only needs to be checked on spherical polynomials.
The tolerance here has no additive truncation term. -/
def WeakResolution (A : Modes ℕ) (x : Ground n) (t z : ℝ)
    (j : ℕ) (B α : ℝ) (g : Center → ℝ) : Prop :=
  ∃ T : ℕ → (Center → ℝ) → ℝ,
    (∀ i ≤ j, WeakBounds A (T i) B (size x t z j i) (radius z i)) ∧
    ∀ s c, let f := A.combination s c
           (∀ p q : Center, |f p - f q| ≤ α * dist p.val q.val) →
           |(∫ p, f p * g p ∂round) - ∑ i ∈ Finset.range (j+1), T i f| ≤
             B * ∑ i ∈ Finset.range (j+1), (part x t z j i)^2

theorem WeakResolution.resolve {A : Modes ℕ} {x : Ground n} {t z B α : ℝ} {j : ℕ}
    {g : Center → ℝ} (res : WeakResolution A x t z j B α g) (hp : 0 < α)
    (bp : 0 ≤ B) (ig : Integrable g round) : Resolution A x t z j B α g := by
  obtain ⟨T,w,err⟩ := res
  obtain ⟨k,close⟩ := (smooth_integral_close hp.le
    (show 0 < α^2/4 by positivity) ig).exists
  obtain ⟨s,d,band⟩ := band_expansion A k
  let v (i j : ℕ) := d j*T i (A.Y j)/freq A j
  refine ⟨s,v,?_,?_⟩
  · intro i hi
    exact modesBound_of_dual A s (T i) bp ((w i hi).expansion s) ((w i hi).second s)
      ((w i hi).first s) d (multiplier_bound band)

  · intro f hf
    have cf := test_cont hp.le hf
    have sm := smooth_combination band cf
    have e := err s (smoothCoeff A d f)
    dsimp only at e
    rw [← sm] at e
    have eq : (∑ i ∈ Finset.range (j+1), T i (smooth k f)) =
        ∑ i ∈ Finset.range (j+1), linear A s (v i) f := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (w i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).smoothed band cf
    have b := e (smooth_lip hp.le hf k)
    rw [eq] at b
    exact (abs_sub_le _ _ _).trans (add_le_add (close f hf) b)

end Thomson.DyadicGeo

end

-- GeoField
/-! Geometric input with tests restricted to finite sums of the
specific harmonics constructed in the project. -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def WeakField : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    1 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ g : Center → ℝ, Measurable g ∧ Integrable g round ∧
          (∀ z, Free x t H (angle M H) z → ∃ k : ℤ,
            |CapLip.average (angle M H) g z| = |(k:ℝ)*(π/3)-2*π*cos (angle M H)|) ∧
          WeakResolution Email.sphericalModes x t (L*h n) j B (angle M H) g

theorem WeakField.field (wfield : WeakField) : FieldInput := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,ev⟩ := wfield M hm
  refine ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,?_⟩
  filter_upwards [ev] with n data
  intro x t hp top few j range
  obtain ⟨g,mg,ig,quant,res⟩ := data x t hp top few j range
  exact ⟨g,Email.sphericalModes,mg,ig,quant,
    res.resolve (angle_range hm hh).1 (zero_le_one.trans hb) ig⟩

end Thomson.DyadicGeo

end
