module

public import Angular
public import Packing
public import DualTest

@[expose] public section

/-!
# Clean radial stars with at most seven marks per failure

Each passing site lies in a thin annulus around any site it can select.
For unit points, at most six passing sites lie in any such reverse annulus.
The proof works even when the annulus is large, or a tangent projection
vanishes. Every point outside the marked set has six passing neighbors.
-/

noncomputable section
namespace Thomson.RadialStars
open Real LocalGap
open scoped RealInnerProductSpace

variable {n : ℕ} {x : Config n} {η σ : ℝ} {i j : Fin n}

/-- Squared length of a tangent projection, with the fourth-order
correction retained for use at every population size. -/
theorem proj_sq {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖proj p q‖ ^ 2 = dist p q ^ 2 - (dist p q ^ 2) ^ 2 / 4 := by
  have h := chord_identity hp hq hq
  rw [dist_self, real_inner_self_eq_norm_sq] at h
  linarith only [h]

private def base (σ : ℝ) := (999/1000*σ)^2 - ((1001/1000*σ)^2)^2 / 4

private theorem proj_bound {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hs : 0 < σ) (lo : 999/1000*σ ≤ dist p q) (hi : dist p q ≤ 1001/1000*σ) :
    base σ ≤ ‖proj p q‖ ^ 2 := by
  rw [proj_sq hp hq]
  unfold base
  exact sub_le_sub (pow_le_pow_left₀ (by positivity) lo 2)
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ dist_nonneg hi 2) 2)
      (by norm_num))

/-- Two distinct passing centers around the same site are separated in
azimuth. Keeping the negative vertical term avoids a small-spacing premise. -/
theorem projection_separation {p q z : Point} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hz : ‖z‖ = 1) (hs : 0 < σ)
    (qlo : 999/1000*σ ≤ dist p q) (qhi : dist p q ≤ 1001/1000*σ)
    (zlo : 999/1000*σ ≤ dist p z) (zhi : dist p z ≤ 1001/1000*σ)
    (apart : 999/1000*σ ≤ dist q z) :
    inner ℝ (proj p q) (proj p z) < 51/100 * (‖proj p q‖ * ‖proj p z‖) := by
  have pq := proj_bound hp hq hs qlo qhi
  have pz := proj_bound hp hz hs zlo zhi
  have product : base σ ≤ ‖proj p q‖ * ‖proj p z‖ := by
    rcases le_total ‖proj p q‖ ‖proj p z‖ with h | h
    · rw [sq] at pq
      exact pq.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    · rw [sq] at pz
      exact pz.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have qsq := pow_le_pow_left₀ dist_nonneg qhi 2
  have zsq := pow_le_pow_left₀ dist_nonneg zhi 2
  have vert := mul_le_mul (pow_le_pow_left₀ (by positivity) qlo 2)
    (pow_le_pow_left₀ (by positivity) zlo 2) (by positivity) (by positivity)
  have bottom := pow_le_pow_left₀ (by positivity) apart 2
  have eq := chord_identity hp hq hz
  unfold base at product
  linarith only [eq, qsq, zsq, vert, bottom, product, sq_pos_of_pos hs, pow_nonneg hs.le 4]

/-- Polar coordinates in the last two coordinate directions. An arbitrary
angle works if the projection is zero. -/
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

theorem azimuths (x : Config n) {p : Point} (hp : ‖p‖ = 1) :
    ∃ θ : Fin n → ℝ, (∀ i, -π ≤ θ i ∧ θ i ≤ π) ∧ ∀ i j,
      inner ℝ (proj p (x i)) (proj p (x j)) =
        ‖proj p (x i)‖ * ‖proj p (x j)‖ * cos (θ i - θ j) := by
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
  choose θ lo hi c s using angles
  refine ⟨θ, fun i => ⟨lo i, hi i⟩, ?_⟩
  intro i j
  rw [identity, c, c, s, s, cos_sub]
  ring

/-- An arc of size 2π/7 is strictly too small for a pair of centers. -/
private theorem cos_short {t : ℝ} (short : |t| ≤ 2*π/7) :
    51/100 < cos t := by
  rw [← cos_abs]
  exact Marking.cosine_margin.trans_le
    (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
      (by linarith [pi_pos]))

/-- Place a cut at the least angle. Its last seventh of a turn is empty,
and each of the remaining six half-open sectors has capacity one. -/
theorem anglePacking (s : Finset (Fin n)) (θ : Fin n → ℝ)
    (angles : ∀ i, -π ≤ θ i ∧ θ i ≤ π)
    (gap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cos (θ i - θ j) < 51/100) :
    s.card ≤ 6 := by
  by_cases nonempty : s.Nonempty
  · obtain ⟨a, ha, minimal⟩ := s.exists_min_image θ nonempty
    have width (i : Fin n) (hi : i ∈ s) : θ i - θ a < 6 * (2*π/7) := by
      by_contra! wide
      have ne : i ≠ a := by
        intro eq
        rw [eq] at wide
        linarith [pi_pos]
      have close : |θ i - θ a - 2*π| ≤ 2*π/7 := by
        rw [abs_le]
        constructor <;> linarith [pi_pos, (angles i).2, (angles a).1]
      have impossible := cos_short close
      rw [cos_sub_two_pi] at impossible
      exact (gap i hi a ha ne).not_ge impossible.le
    let u := fun i => (θ i - θ a) / (2*π/7)
    have pos : 0 < 2*π/7 := by positivity
    have up (i : Fin n) (hi : i ∈ s) : 0 ≤ u i :=
      div_nonneg (sub_nonneg.mpr (minimal i hi)) pos.le
    have bound (i : Fin n) (hi : i ∈ s) : ⌊u i⌋₊ < 6 := by
      apply (Nat.floor_lt (up i hi)).mpr
      norm_num
      exact (div_lt_iff₀ pos).mpr (width i hi)
    let sector : ↥s → Fin 6 := fun i => ⟨⌊u i.val⌋₊, bound i.val i.property⟩
    have injective : Function.Injective sector := by
      intro i j same
      apply Subtype.ext
      by_contra ne
      have eq : ⌊u i.val⌋₊ = ⌊u j.val⌋₊ := congrArg Fin.val same
      have ilo := Nat.floor_le (up i.val i.property)
      have ihi := Nat.lt_floor_add_one (u i.val)
      rw [eq] at ilo ihi
      have jlo := Nat.floor_le (up j.val j.property)
      have jhi := Nat.lt_floor_add_one (u j.val)
      have low : -1 ≤ u i.val - u j.val := by linarith
      have high : u i.val - u j.val ≤ 1 := by linarith
      unfold u at low high
      rw [← sub_div, le_div_iff₀ pos] at low
      rw [← sub_div, div_le_iff₀ pos] at high
      have close : |θ i.val - θ j.val| ≤ 2*π/7 := by
        rw [abs_le]
        constructor <;> linarith
      exact (gap _ i.property _ j.property ne).not_ge (cos_short close).le
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective sector injective
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

open Classical in
/-- Passing centers that could choose j. We include all candidates so no
tie-breaking convention is needed. -/
def centers (x : Config n) (η : ℝ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => Radial x η i ∧ j ∈ Marking.candidates x η i

theorem mem_centers :
    i ∈ centers x η j ↔ Radial x η i ∧ j ≠ i ∧ dist (x i) (x j) ≤ (1+η)*spacing n := by
  simp [centers, Marking.mem_candidates]

/-- Six is a bound for the number of passing centers having a given
site in range. The given site need not pass. -/
theorem centers_card (unit : ∀ i, ‖x i‖ = 1) (tol : η ≤ 1/1000) (j : Fin n) :
    (centers x η j).card ≤ 6 := by
  have pos := Marking.positive_spacing j
  obtain ⟨θ, angles, identity⟩ := azimuths x (unit j)
  have budget := mul_le_mul_of_nonneg_right tol pos.le
  have radial (i : Fin n) (hi : i ∈ centers x η j) :
      999/1000 * spacing n ≤ dist (x j) (x i) ∧
      dist (x j) (x i) ≤ 1001/1000 * spacing n := by
    obtain ⟨pass, ne, upper⟩ := mem_centers.mp hi
    rw [dist_comm]
    constructor <;> linarith only [budget, pass.1 j ne, upper]
  apply anglePacking _ θ angles
  intro i hi k hk ne
  have sep : 999/1000 * spacing n ≤ dist (x i) (x k) := by
    linarith only [budget, (mem_centers.mp hi).1.1 k ne.symm]
  obtain ⟨il, iu⟩ := radial i hi
  obtain ⟨kl, ku⟩ := radial k hk
  have gap := projection_separation (unit j) (unit i) (unit k) pos il iu kl ku sep
  rw [identity, mul_comm (51/100 : ℝ)] at gap
  by_contra! bad
  exact gap.not_ge (mul_le_mul_of_nonneg_left bad (by positivity))

/-- The union of failed sites and their possible passing centers. -/
def marked (x : Config n) (η : ℝ) : Finset (Fin n) :=
  (failedSites (Radial x η)).biUnion fun j => insert j (centers x η j)

theorem marked_card (unit : ∀ i, ‖x i‖ = 1) (tol : η ≤ 1/1000) :
    (marked x η).card ≤ 7 * exceptions (Radial x η) := by
  let bad := failedSites (Radial x η)
  let mark := fun j => insert j (centers x η j)
  have cap (j : Fin n) : (mark j).card ≤ 7 :=
    (Finset.card_insert_le j _).trans (Nat.succ_le_succ (centers_card unit tol j))
  calc
    (marked x η).card ≤ ∑ j ∈ bad, (mark j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ bad, 7 := Finset.sum_le_sum (fun j _ => cap j)
    _ = 7 * exceptions (Radial x η) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← card_failedSites]

/-- Cleanliness also holds for every possible choice in a tie. -/
theorem unmarked {i : Fin n} (clear : i ∉ marked x η) :
    Radial x η i ∧ ∀ j, j ≠ i → dist (x i) (x j) ≤ (1+η)*spacing n → Radial x η j := by
  have pass : Radial x η i := by
    by_contra bad
    exact clear (Finset.mem_biUnion.mpr ⟨i, mem_failedSites.mpr bad, Finset.mem_insert_self _ _⟩)
  refine ⟨pass, ?_⟩
  intro j ne near
  by_contra bad
  exact clear (Finset.mem_biUnion.mpr ⟨j, mem_failedSites.mpr bad,
    Finset.mem_insert.mpr (.inr (mem_centers.mpr ⟨pass, ne, near⟩))⟩)

/-- A clean radial star records actual sites, radial passing at all of
them and the center, the six radial tolerances, and separation of every
pair. This makes no assumption on a mesh. -/
structure Star (x : Config n) (η : ℝ) (i : Fin n) (y : Fin 6 → Fin n) : Prop where
  pass : Radial x η i
  inj : Function.Injective y
  other : ∀ k, y k ≠ i
  neighbors : ∀ k, Radial x η (y k)
  radii : ∀ k, |dist (x i) (x (y k)) - spacing n| ≤ η * spacing n
  apart : ∀ k l, k ≠ l → (1-η)*spacing n ≤ dist (x (y k)) (x (y l))

theorem star_of_clear (clear : i ∉ marked x η) : ∃ y, Star x η i y := by
  obtain ⟨pass, clean⟩ := unmarked clear
  obtain ⟨y, inj, near⟩ := pass.2
  have neighbor (k : Fin 6) := clean (y k) (near k).1 (near k).2
  refine ⟨y, pass, inj, fun k => (near k).1, neighbor, ?_, ?_⟩
  · intro k
    rw [abs_le]
    constructor <;> linarith only [pass.1 (y k) (near k).1, (near k).2]
  · intro k l ne
    exact (neighbor k).1 (y l) (inj.ne ne.symm)

variable {y : Fin 6 → Fin n}

/-- Six neighbors exhaust the *closed* outer ball at an unmarked center.
In particular no seventh tied neighbor can appear. This ball uses the
radial tolerance, not the larger 1.1 σ radius of the hexagon test. -/
theorem Star.ball (star : Star x η i y) (unit : ∀ j, ‖x j‖ = 1) (tol : η ≤ 1/1000)
    (clear : i ∉ marked x η) (k : Fin n) :
    (k ≠ i ∧ dist (x i) (x k) ≤ (1+η)*spacing n) ↔ ∃ a, y a = k := by
  have near (a : Fin 6) : dist (x i) (x (y a)) ≤ (1+η)*spacing n := by
    linarith only [(abs_le.mp (star.radii a)).2]
  have sub : Finset.univ.image y ⊆ centers x η i := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact mem_centers.mpr ⟨star.neighbors a, (star.other a).symm,
      (dist_comm _ _).trans_le (near a)⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ star.inj, Finset.card_univ, Fintype.card_fin]
    exact centers_card unit tol i)
  constructor
  · rintro ⟨ne, close⟩
    have hk : k ∈ centers x η i :=
      mem_centers.mpr ⟨(unmarked clear).2 k ne close, ne.symm, (dist_comm _ _).trans_le close⟩
    rw [← eq] at hk
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hk
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨star.other a, near a⟩

/-- The six chosen neighbors have pairwise azimuth gaps greater than
13π/40 in both directions. Angles use one shared coordinate system. -/
theorem Star.angles (star : Star x η i y) (unit : ∀ j, ‖x j‖ = 1) (tol : η ≤ 1/1000) :
    ∃ θ : Fin 6 → ℝ, (∀ k, -π ≤ θ k ∧ θ k ≤ π) ∧
      (∀ k l, inner ℝ (proj (x i) (x (y k))) (proj (x i) (x (y l))) =
        ‖proj (x i) (x (y k))‖ * ‖proj (x i) (x (y l))‖ * cos (θ k - θ l)) ∧
      ∀ k l, k ≠ l → 13*π/40 < |θ k - θ l| ∧ |θ k - θ l| < 2*π - 13*π/40 := by
  obtain ⟨θ, range, identity⟩ := azimuths x (unit i)
  refine ⟨θ ∘ y, fun k => range (y k), fun k l => identity (y k) (y l), ?_⟩
  intro k l ne
  have pos := Marking.positive_spacing i
  have budget := mul_le_mul_of_nonneg_right tol pos.le
  have band (a : Fin 6) :
      999/1000 * spacing n ≤ dist (x i) (x (y a)) ∧
      dist (x i) (x (y a)) ≤ 1001/1000 * spacing n := by
    obtain ⟨lo, hi⟩ := abs_le.mp (star.radii a)
    constructor <;> linarith only [lo, hi, budget]
  have apart : 999/1000 * spacing n ≤ dist (x (y k)) (x (y l)) := by
    linarith only [star.apart k l ne, budget]
  have gap := projection_separation (unit i) (unit (y k)) (unit (y l)) pos
    (band k).1 (band k).2 (band l).1 (band l).2 apart
  rw [identity, mul_comm (51/100 : ℝ)] at gap
  have c : cos (θ (y k) - θ (y l)) < 51/100 := by
    by_contra! bad
    exact gap.not_ge (mul_le_mul_of_nonneg_left bad (by positivity))
  have far {t : ℝ} (small : cos t < 51/100) : 13*π/40 < |t| := by
    by_contra! close
    have imp := Marking.cosine_margin.trans_le
      (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) close)
    rw [cos_abs] at imp
    exact small.not_ge imp.le
  refine ⟨far c, ?_⟩
  have large := far (t := |θ (y k) - θ (y l)| - 2*π) (by rw [cos_sub_two_pi, cos_abs]; exact c)
  have span : |θ (y k) - θ (y l)| ≤ 2*π := by
    rw [abs_le]
    constructor <;> linarith [range (y k), range (y l)]
  rw [abs_of_nonpos (sub_nonpos.mpr span)] at large
  simp only [Function.comp_apply]
  linarith

/-- Direct formulation in the notation of the dual-test lower bound. -/
theorem clean_stars (x : Ground n) (tol : η ≤ 1/1000) :
    ∃ B : Finset (Fin n), B.card ≤ 7 * R n x η ∧
      ∀ i, i ∉ B → ∃ y, Star x.val η i y := by
  exact ⟨marked x.val η, marked_card x.property.1.2 tol, fun _ clear => star_of_clear clear⟩

/-- A dual-test exemption set of size b therefore yields at most 7b marks
using any radial tolerance at least as large as the test tolerance. -/
theorem of_dual_exempt {x : Ground n} {ε : ℝ} {g : ExtendedDistance}
    {s : Finset (Fin n)} (pass : ∀ i, i ∉ s → both g x.val ε i)
    (nonneg : 0 ≤ η) (larger : ε ≤ η) (tol : η ≤ 1/1000) :
    ∃ B : Finset (Fin n), B.card ≤ 7 * s.card ∧
      ∀ i, i ∉ B → ∃ y, Star x.val η i y := by
  obtain ⟨B, size, stars⟩ := clean_stars x tol
  exact ⟨B, size.trans (Nat.mul_le_mul_left _ (radial_exempt (x := x) nonneg larger pass)), stars⟩

end Thomson.RadialStars
