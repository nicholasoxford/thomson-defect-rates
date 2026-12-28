module

public import RadialStars
public import DyadicGeoCover
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

-- GeoAzimuth
/-! Six separated directions cannot leave a vacant arc of width 2π/5.
After cutting the circle at one end of that arc, the remaining directions
would fit into five sectors, each too short for a pair. -/
noncomputable section
namespace Thomson.DyadicGeo
open Real

private theorem fifth_turn {t : ℝ} (ht : |t| ≤ π/5) : 4/5 ≤ cos t := by
  have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ht
  rw [cos_abs,cos_pi_div_five] at h
  have root : (11:ℝ)/5 ≤ √5 := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith only [root,h]

theorem azimuth_cover (θ : Fin 6 → ℝ)
    (gap : ∀ i k, i ≠ k → cos (θ i - θ k) < 51/100) (β : ℝ) :
    ∃ i, 4/5 ≤ cos (θ i - β) := by
  by_contra! miss
  let m (i : Fin 6) : ℤ := ⌊(θ i - β - π/5)/(2*π)⌋
  let φ (i : Fin 6) := θ i - β - π/5 - (m i : ℝ)*(2*π)
  have turn : 0 < 2*π := by positivity
  have lo (i : Fin 6) : 0 ≤ φ i :=
    sub_nonneg.mpr ((le_div_iff₀ turn).mp
      (show (m i : ℝ) ≤ (θ i - β - π/5)/(2*π) from Int.floor_le _))
  have hi (i : Fin 6) : φ i < 8*π/5 := by
    have endpt : φ i < 2*π := by
      have h := (div_lt_iff₀ turn).mp
        (show (θ i - β - π/5)/(2*π) < (m i : ℝ)+1 from Int.lt_floor_add_one _)
      unfold φ
      linarith only [h]
    by_contra! bad
    have close : |φ i + π/5 - 2*π| ≤ π/5 := by
      rw [abs_le]
      constructor <;> linarith only [bad,endpt]
    have hit := fifth_turn close
    rw [cos_sub_two_pi,show φ i + π/5 = θ i - β - (m i : ℝ)*(2*π) by unfold φ; ring,
      cos_sub_int_mul_two_pi] at hit
    exact (miss i).not_ge hit
  let u (i : Fin 6) := φ i / (13*π/40)
  have pos : 0 < 13*π/40 := by positivity
  have up (i : Fin 6) : 0 ≤ u i := div_nonneg (lo i) pos.le
  have bound (i : Fin 6) : ⌊u i⌋₊ < 5 := by
    apply (Nat.floor_lt (up i)).mpr
    norm_num
    exact (div_lt_iff₀ pos).mpr (by linarith only [hi i,pi_pos])
  let sector : Fin 6 → Fin 5 := fun i => ⟨⌊u i⌋₊,bound i⟩
  have inj : Function.Injective sector := by
    intro i k same
    by_contra ne
    have eq : ⌊u i⌋₊ = ⌊u k⌋₊ := congrArg Fin.val same
    have il := Nat.floor_le (up i)
    have ih := Nat.lt_floor_add_one (u i)
    rw [eq] at il ih
    have low : -1 ≤ u i - u k := by linarith only [il,Nat.lt_floor_add_one (u k)]
    have high : u i - u k ≤ 1 := by linarith only [ih,Nat.floor_le (up k)]
    unfold u at low high
    rw [← sub_div,le_div_iff₀ pos] at low
    rw [← sub_div,div_le_iff₀ pos] at high
    have close : |φ i - φ k| ≤ 13*π/40 := by
      rw [abs_le]
      constructor <;> linarith only [low,high]
    have hit := Marking.cosine_margin.trans_le
      (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) close)
    have diff : φ i - φ k = θ i - θ k - ((m i - m k : ℤ) : ℝ)*(2*π) := by
      unfold φ
      rw [Int.cast_sub]
      ring
    rw [cos_abs,diff,cos_sub_int_mul_two_pi] at hit
    exact (gap i k ne).not_ge hit.le
  have impossible := Fintype.card_le_of_injective sector inj
  norm_num at impossible

end Thomson.DyadicGeo

end

-- GeoNear
/-!
# A closer neighbor in a prescribed tangent direction

On the near hemisphere the tangent radius increases with chord length.
Beyond the equator the vertical term alone gives the strict improvement,
even when the tangent projection vanishes at the antipode.
-/
noncomputable section
namespace Thomson.DyadicGeo
open LocalGap

private theorem near_projection {p z : Point} {σ : ℝ}
    (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) (hs : 0 < σ) (small : σ ≤ 1/100)
    (far : 7/10*σ ≤ dist p z) (near : dist p z ^ 2 ≤ 2) :
    69/100*σ ≤ ‖proj p z‖ := by
  have s2 := pow_le_pow_left₀ hs.le small 2
  have lower := pow_le_pow_left₀ (by positivity) far 2
  have upper : 0 ≤ 4 - dist p z ^ 2 - (7/10*σ)^2 := by
    linarith only [s2,near]
  have inc := mul_nonneg (sub_nonneg.mpr lower) upper
  apply (sq_le_sq₀ (show 0 ≤ 69/100*σ by positivity) (norm_nonneg (proj p z))).mp
  rw [RadialStars.proj_sq hp hz]
  linarith only [inc,mul_le_mul_of_nonneg_right s2 (sq_nonneg σ),sq_nonneg σ]

theorem closer_neighbor {p q z : Point} {σ : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (hs : 0 < σ) (small : σ ≤ 1/100)
    (lo : 999/1000*σ ≤ dist p q) (hi : dist p q ≤ 1001/1000*σ)
    (far : 7/10*σ ≤ dist p z)
    (angle : 4/5 * (‖proj p q‖ * ‖proj p z‖) ≤ inner ℝ (proj p q) (proj p z)) :
    dist q z < dist p z := by
  apply (sq_lt_sq₀ (dist_nonneg (x := q) (y := z)) (dist_nonneg (x := p) (y := z))).mp
  rw [chord_identity hp hq hz]
  rcases lt_or_ge 2 (dist p z ^ 2) with beyond|near
  · have pos : 0 < dist p q := lt_of_lt_of_le (by positivity) lo
    have vert := mul_lt_mul_of_pos_left beyond (sq_pos_of_pos pos)
    have nn : 0 ≤ 4/5 * (‖proj p q‖ * ‖proj p z‖) := by positivity
    linarith only [vert,angle,nn]
  · have qbound := proj_lower hp hq (by linarith only [hi,small])
    have qmin : 99/100*σ ≤ ‖proj p q‖ := by linarith only [lo,qbound,hs]
    have zmin := near_projection hp hz hs small far near
    have prod := mul_le_mul qmin zmin (by positivity) (norm_nonneg _)
    have vert := mul_nonneg (sq_nonneg (dist p q)) (sq_nonneg (dist p z))
    linarith only [prod,angle,vert,pow_le_pow_left₀ dist_nonneg hi 2,sq_pos_of_pos hs]

end Thomson.DyadicGeo

end

-- GeoVoronoi
/-! A covering-radius estimate requiring only a clean radial star.
The test direction z may itself be a site or antipodal to the center. -/
noncomputable section
namespace Thomson.DyadicGeo
open Real LocalGap RadialStars

variable {n : ℕ} {x : Config n} {i : Fin n} {y : Fin 6 → Fin n} {t : ℝ}

theorem star_direction (star : Star x t i y) (unit : ∀ j, ‖x j‖ = 1)
    (ht : t ≤ 1/1000) (z : Point) :
    ∃ k, (4/5) * (‖proj (x i) (x (y k))‖ * ‖proj (x i) z‖) ≤
      inner ℝ (proj (x i) (x (y k))) (proj (x i) z) := by
  let Y : Config 7 := Fin.cons z (fun k : Fin 6 => x (y k))
  obtain ⟨φ,_,dot⟩ := azimuths Y (unit i)
  let θ := fun k : Fin 6 => φ k.succ
  have en (k : Fin 6) : Y k.succ = x (y k) := by simp [Y]
  have ez : Y 0 = z := by simp [Y]
  have pos := Marking.positive_spacing i
  have budget := mul_le_mul_of_nonneg_right ht pos.le
  have shell (a : Fin 6) :
      999/1000 * spacing n ≤ dist (x i) (x (y a)) ∧
      dist (x i) (x (y a)) ≤ 1001/1000 * spacing n := by
    obtain ⟨lo,hi⟩ := abs_le.mp (star.radii a)
    constructor <;> linarith only [lo,hi,budget]
  have gap (a b : Fin 6) (ne : a ≠ b) : cos (θ a - θ b) < 51/100 := by
    have sep : 999/1000 * spacing n ≤ dist (x (y a)) (x (y b)) := by
      linarith only [star.apart a b ne,budget]
    have h := projection_separation (unit i) (unit (y a)) (unit (y b)) pos
      (shell a).1 (shell a).2 (shell b).1 (shell b).2 sep
    have d := dot a.succ b.succ
    rw [en,en] at d
    rw [d,mul_comm (51/100:ℝ)] at h
    by_contra! bad
    exact h.not_ge (mul_le_mul_of_nonneg_left bad (by positivity))
  obtain ⟨k,hk⟩ := azimuth_cover θ gap (φ 0)
  refine ⟨k,?_⟩
  have d := dot k.succ 0
  rw [en,ez] at d
  rw [d,mul_comm (4/5:ℝ)]
  exact mul_le_mul_of_nonneg_left hk (by positivity)


theorem unmarked_voronoi (unit : ∀ j, ‖x j‖ = 1) (small : spacing n ≤ 1/100)
    (ht : t ≤ 1/1000) (clear : i ∉ marked x t)
    {z : Point} (hz : ‖z‖ = 1) (least : ∀ k, dist (x i) z ≤ dist (x k) z) :
    dist (x i) z < 7/10 * spacing n := by
  obtain ⟨y,star⟩ := star_of_clear clear
  obtain ⟨a,angle⟩ := star_direction star unit ht z
  have hs := Marking.positive_spacing i
  have budget := mul_le_mul_of_nonneg_right ht hs.le
  obtain ⟨lo,hi⟩ := abs_le.mp (star.radii a)
  by_contra! far
  exact (least (y a)).not_gt (closer_neighbor (unit i) (unit (y a)) hz hs small
    (by linarith only [lo,budget]) (by linarith only [hi,budget]) far angle)

end Thomson.DyadicGeo

end

-- GeoConnected
/-! Propagation of coverage from one anchor along a connected set avoiding the marks. -/
noncomputable section
namespace Thomson.DyadicGeo
open Real Set RadialStars

/-- At distance exactly r, a minimizing site could be neither marked nor unmarked.
The continuous nearest-site distance thus stays strictly below r throughout s. -/
theorem connected_cover {n : ℕ} (x : Ground n) (t : ℝ) (hn : 0 < n)
    {s : Set Center} (hs : IsPreconnected s) {r : ℝ} (_hr : 0 < r)
    (avoid : ∀ p ∈ s, ∀ i ∈ marked x.val t, r < dist (x.val i) p.val)
    (anchor : ∃ p ∈ s, ∃ i, dist (x.val i) p.val < r)
    (cover : ∀ p : Center, ∀ i ∉ marked x.val t,
      (∀ k, dist (x.val i) p.val ≤ dist (x.val k) p.val) → dist (x.val i) p.val < r) :
    ∀ p ∈ s, ∃ i ∉ marked x.val t, dist (x.val i) p.val < r := by
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  let d (i : Fin n) (p : Center) := dist (x.val i) p.val
  let m (p : Center) := Finset.univ.inf' ne (fun i => d i p)
  have cm : Continuous m := Continuous.finset_inf'_apply (f := d) ne
    (fun i _ => continuous_const.dist continuous_subtype_val)
  have lower (p : Center) (i : Fin n) : m p ≤ d i p :=
    Finset.inf'_le (fun k => d k p) (Finset.mem_univ i)
  have attained (p : Center) : ∃ i, m p = d i p := by
    obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' ne (fun i => d i p)
    exact ⟨i,eq⟩
  have gap (p : Center) (hp : p ∈ s) : m p ≠ r := by
    obtain ⟨i,eq⟩ := attained p
    rw [eq]
    by_cases hi : i ∈ marked x.val t
    · exact (avoid p hp i hi).ne'
    · exact (cover p i hi (fun k => eq.ge.trans (lower p k))).ne
  obtain ⟨q,hq,i,hi⟩ := anchor
  have start : ∃ q ∈ s, m q < r := ⟨q,hq,(lower q i).trans_lt hi⟩
  intro p hp
  obtain ⟨k,eq⟩ := attained p
  have close : d k p < r := eq.ge.trans_lt (hs.gt_of_ne cm.continuousOn gap start hp)
  exact ⟨k,fun hk => close.not_ge (avoid p hp k hk).le,close⟩

/-- A level circle is the translate of a sphere in the two-dimensional
orthogonal complement of its axis. The degenerate radii work as well. -/
theorem circle_preconnected (z : Center) (α : ℝ) :
    IsPreconnected {p : Center | inner ℝ z.val p.val = cos α} := by
  let P : Submodule ℝ Point := (ℝ ∙ z.val)ᗮ
  have nz : z.val ≠ 0 := by
    intro h
    have hz := z.property
    rw [h,norm_zero] at hz
    exact zero_ne_one hz
  have dim : Module.finrank ℝ P = 2 := by
    let : Fact (Module.finrank ℝ Point = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
    exact Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) nz
  have rank : 1 < Module.rank ℝ P :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [dim]; decide)
  let S := Metric.sphere (0 : P) |sin α|
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere rank (0 : P) |sin α|)
  have zz : inner ℝ z.val z.val = 1 := by simp [z.property]
  have perp (u : S) : inner ℝ z.val u.val.val = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.val.property
  have onSphere (u : S) : ‖u.val.val + cos α • z.val‖ = 1 := by
    have un : ‖u.val.val‖ = |sin α| := by
      change ‖u.val‖ = _
      have hu : u.val ∈ Metric.sphere (0 : P) |sin α| := u.property
      rwa [Metric.mem_sphere, dist_zero_right] at hu
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm z.val u.val.val,
      perp u, un, norm_smul, Real.norm_eq_abs, z.property, mul_one, sq_abs, sq_abs]
    linarith only [sin_sq_add_cos_sq α]
  let F : S → Center := fun u => ⟨u.val.val + cos α • z.val,onSphere u⟩
  have cf : Continuous F := by
    have c : Continuous (fun u : S => u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (c.add continuous_const).subtype_mk onSphere
  have eq : {p : Center | inner ℝ z.val p.val = cos α} = Set.range F := by
    ext p
    constructor
    · intro hp
      change inner ℝ z.val p.val = cos α at hp
      have orth : p.val - cos α • z.val ∈ P := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        rw [inner_sub_right, real_inner_smul_right, hp, zz, mul_one, sub_self]
      let u : P := ⟨p.val - cos α • z.val,orth⟩
      have hu : u ∈ S := by
        change u ∈ Metric.sphere (0 : P) |sin α|
        rw [Metric.mem_sphere, dist_zero_right]
        change ‖p.val - cos α • z.val‖ = |sin α|
        apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm z.val p.val, hp,
          norm_smul, Real.norm_eq_abs, z.property, p.property, mul_one, sq_abs, sq_abs]
        linarith only [sin_sq_add_cos_sq α]
      exact ⟨⟨u,hu⟩,Subtype.ext (sub_add_cancel p.val (cos α • z.val))⟩
    · rintro ⟨u,rfl⟩
      change inner ℝ z.val (u.val.val + cos α • z.val) = cos α
      rw [inner_add_right, real_inner_smul_right, perp u, zz, zero_add, mul_one]
  rw [eq]
  exact isPreconnected_range cf

end Thomson.DyadicGeo

end
