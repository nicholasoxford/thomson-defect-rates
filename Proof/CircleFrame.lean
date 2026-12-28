module

public import CircleSix

@[expose] public section

/-! Simultaneous tangent angles and spherical probe points. -/
noncomputable section
namespace Thomson.CircleSix
open Real LocalGap
variable {n : ℕ}

private theorem polar {a b r : ℝ} (hr : 0 ≤ r) (eq : a^2 + b^2 = r^2) :
    ∃ t : ℝ, -π ≤ t ∧ t ≤ π ∧ a = r * cos t ∧ b = r * sin t := by
  by_cases h : r = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact ⟨0, by linarith [pi_pos], pi_pos.le, by simp [ha, h], by simp [hb, h]⟩
  have rp := hr.lt_of_ne (Ne.symm h)
  have ha : a/r ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ rp, div_le_iff₀ rp]
    constructor <;> nlinarith [sq_nonneg b]
  obtain ⟨t, ⟨lo, hi⟩, ht⟩ := surjOn_cos ha
  have c : a = r * cos t := by rw [ht, mul_div_cancel₀ _ h]
  have s : b^2 = (r * sin t)^2 := by
    rw [c, mul_pow] at eq
    rw [mul_pow]
    linarith only [eq, congrArg (fun v => r^2 * v) (cos_sq_add_sin_sq t)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with e | e
  · exact ⟨t, by linarith, hi, c, e⟩
  · exact ⟨-t, by linarith, by linarith, by rw [cos_neg, ← c], by rw [sin_neg, mul_neg, ← e]⟩

theorem frame (x : Config n) {p : Point} (hp : ‖p‖ = 1) :
    ∃ θ : Fin n → ℝ, (∀ i j,
      inner ℝ (proj p (x i)) (proj p (x j)) =
        ‖proj p (x i)‖ * ‖proj p (x j)‖ * cos (θ i - θ j)) ∧
      ∀ (r φ : ℝ), 0 < r → r ≤ 1 → ∃ z : Point, ‖z‖ = 1 ∧ dist p z = r ∧
      ∀ i, inner ℝ (proj p (x i)) (proj p z) =
        ‖proj p (x i)‖ * ‖proj p z‖ * cos (θ i - φ) := by
  let e : Point := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by
    change ‖PiLp.single 2 (0 : Fin 3) (1 : ℝ) (β := fun _ => ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  let F := (ℝ ∙ (p - e))ᗮ.reflection
  have maps : F p = e := Submodule.reflection_sub (hp.trans he.symm)
  let w := fun i => F (proj p (x i))
  have first (i : Fin n) : w i 0 = 0 := by
    have perp : inner ℝ p (proj p (x i)) = 0 := by
      simp [proj, inner_sub_right, real_inner_smul_right, hp]
    have h : inner ℝ e (w i) = 0 := by
      rw [← maps]
      exact (F.inner_map_map _ _).trans perp
    simpa [e, EuclideanSpace.inner_single_left] using h
  have identity (i j : Fin n) :
      inner ℝ (proj p (x i)) (proj p (x j)) = w i 1 * w j 1 + w i 2 * w j 2 := by
    rw [← F.inner_map_map, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Real.inner_apply]
    change w i 0 * w j 0 + w i 1 * w j 1 + w i 2 * w j 2 = _
    rw [first i, zero_mul, zero_add]
  have angles (i : Fin n) := polar (a := w i 1) (b := w i 2) (norm_nonneg (proj p (x i)))
    (by rw [sq, sq, ← identity, real_inner_self_eq_norm_sq])
  choose θ _lo _hi c s using angles
  refine ⟨θ, ?_, ?_⟩
  · intro i j
    rw [identity, c, c, s, s, cos_sub]
    ring
  intro r φ hr hs
  let q := √(r^2-(r^2)^2/4)
  have qsq : q^2 = r^2-(r^2)^2/4 := by
    have hh := pow_le_pow_left₀ hr.le hs 2
    rw [one_pow] at hh
    exact sq_sqrt (by nlinarith only [sq_nonneg r, mul_le_mul_of_nonneg_right hh (sq_nonneg r)])
  let v : Point := !₂[1-r^2/2,q*cos φ,q*sin φ]
  let z : Point := F.symm v
  have mapped : F z = v := F.apply_symm_apply _
  have zn : ‖z‖ = 1 := by
    have sq : ‖z‖^2 = 1 := by
      rw [← F.norm_map, mapped, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      change ‖(1-r^2/2:ℝ)‖^2 + ‖(q*cos φ:ℝ)‖^2 + ‖(q*sin φ:ℝ)‖^2 = _
      simp only [Real.norm_eq_abs,sq_abs]
      linarith only [qsq, congrArg (fun u => q^2 * u) (cos_sq_add_sin_sq φ)]
    nlinarith only [sq,norm_nonneg z]
  have ip : inner ℝ p z = 1-r^2/2 := by
    rw [← F.inner_map_map, maps,mapped]
    simpa only [e,EuclideanSpace.inner_single_left,map_one,one_mul] using
      (show v 0 = 1-r^2/2 from rfl)
  have distz : dist p z = r := by
    have sq : dist p z ^ 2 = r^2 := by
      rw [dist_eq_norm, norm_sub_sq_real,ip,hp,zn]
      ring
    exact (sq_eq_sq₀ dist_nonneg hr.le).mp sq
  have projz : ‖proj p z‖ = q := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
    rw [RadialStars.proj_sq hp zn,distz,qsq]
  refine ⟨z,zn,distz,?_⟩
  intro i
  have orth : inner ℝ (proj p (x i)) p = 0 := by
    rw [real_inner_comm]
    simp [proj,inner_sub_right,real_inner_smul_right,hp]
  rw [projz, show proj p z = z - inner ℝ p z • p from rfl, inner_sub_right,
    real_inner_smul_right, orth, mul_zero, sub_zero, ← F.inner_map_map, mapped,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  change w i 0 * (1-r^2/2) + w i 1 * (q*cos φ) + w i 2 * (q*sin φ) = _
  rw [first, c, s,cos_sub]
  ring

end Thomson.CircleSix
