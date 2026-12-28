module

public import EmailProof

@[expose] public section

/-!
# Uniform statements in both chord and great-circle distance

K and geodesicCount use the closed 1.1 ball in their own metric.
The same forward witness works for both. For lower bounds we need
only the six radial distances and separation from every other point.
-/
noncomputable section
namespace Thomson.Email
open Filter Topology Real Trade

def Geodesic {n : ℕ} (x : Config n) (η : ℝ) (i : Fin n) : Prop :=
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧ Cyclic (x i) (x ∘ y) ∧
    (∀ k, (k ≠ i ∧ arc (x i) (x k) ≤ (11 / 10) * spacing n) ↔ ∃ j, y j = k) ∧
    ∀ j, |arc (x i) (x (y j)) - spacing n| ≤ η * spacing n ∧
      |arc (x (y j)) (x (y (j+1))) - spacing n| ≤ η * spacing n

def geodesicCount (n : ℕ) (x : Ground n) (η : ℝ) := exceptions (Geodesic x.val η)
def loss (n : ℕ) := 8 * spacing n ^ 2

theorem loss_zero : Tendsto loss atTop (𝓝 0) := by
  have vanish : Tendsto spacing atTop (𝓝 0) := by
    unfold spacing
    simpa only [mul_zero] using h_zero.const_mul (√(8*π/√3))
  unfold loss
  simpa using (vanish.pow 2).const_mul 8

variable {n : ℕ} {η δ : ℝ} {x : Config n} {i : Fin n}

theorem Geodesic.mono (g : Geodesic x η i) (up : η ≤ δ) : Geodesic x δ i := by
  obtain ⟨y,inj,cyc,ball,close⟩ := g
  have t := mul_le_mul_of_nonneg_right up (spacing_nonneg n)
  exact ⟨y,inj,cyc,ball,fun j => ⟨(close j).1.trans t,(close j).2.trans t⟩⟩

theorem Geodesic.radius (g : Geodesic x η i) (unit : ∀ j, ‖x j‖ = 1)
    (pos : 0 < η) (small : η ≤ 1/10) (up : η + loss n ≤ δ) :
    Radial x δ i := by
  obtain ⟨y,inj,_,ball,close⟩ := g
  have sp := Marking.positive_spacing i
  have p : 0 < δ := by unfold loss at up; nlinarith [sq_nonneg (spacing n)]
  have radii (j : Fin 6) := abs_le.mp ((chord_close (unit i) (unit (y j)) sp.le small
    (close j).1).trans (mul_le_mul_of_nonneg_right up sp.le))
  constructor
  · intro k ne
    by_cases hit : arc (x i) (x k) ≤ 11/10 * spacing n
    · obtain ⟨j,rfl⟩ := (ball k).mp ⟨ne,hit⟩
      linarith only [(radii j).1]
    have far := arc_bounds (unit i) (unit k)
    by_contra! bad
    have near : dist (x i) (x k) ≤ spacing n :=
      bad.le.trans (by linarith only [mul_pos p sp])
    unfold loss at up
    linarith only [hit,far.2,bad,near,pow_le_pow_left₀ dist_nonneg near 3,
      mul_le_mul_of_nonneg_right up sp.le,mul_pos pos sp,sp]
  · exact ⟨y,inj,fun j => ⟨((ball _).mpr ⟨j,rfl⟩).1,by linarith only [(radii j).2]⟩⟩

theorem upper_arc (x : Ground n) (up : η + loss n ≤ δ) (small : δ ≤ 1/10) :
    geodesicCount n x δ ≤ K n x η := by
  apply exceptions_mono
  intro i good
  have g : Geodesic x.val (η + loss n) i :=
    Hexagon.arcWitness good x.property.1.2 (up.trans small)
  exact g.mono up

theorem lower_both (x : Ground n) (pos : 0 < η) (small : η ≤ 1/10)
    (up : η + loss n ≤ δ) :
    R n x δ ≤ min (K n x η) (geodesicCount n x η) := by
  have larger : η ≤ δ := by unfold loss at up; linarith [sq_nonneg (spacing n)]
  exact le_min ((radial_le_hex x (pos.le.trans larger)).trans (K_antitone x larger))
    (exceptions_mono (fun _ g => Geodesic.radius g x.property.1.2 pos small up))


variable {C₀ : ℝ}

theorem both_large (geometry : Geometry) (budget : BudgetBound C₀) (M : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, ∀ x : Ground n, ∀ ε : ℝ, 0 < ε → ε ≤ t →
      M < h n * (min (K n x ε) (geodesicCount n x ε) : ℝ) := by
  obtain ⟨u,hu,high⟩ := (geometry.counts budget).uniform (7*M)
  let d := min (u/256) cap
  have cp : 0 < cap := by norm_num [cap]
  have dp : 0 < d := lt_min (by positivity) cp
  have le : d ≤ cap := min_le_right _ _
  have small : 256*d ≤ u := by linarith only [show d ≤ u/256 from min_le_left _ _]
  have capd : 256*d/256 ≤ 1/200000 := by unfold cap at le; linarith
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [high,hex_compare (256*d) (by positivity) capd,
    loss_zero.eventually (ge_mem_nhds (half_pos dp)),eventually_gt_atTop 0]
    with n hgh cmp lossle hn
  intro x ε hp top
  have tol : ε ≤ 1/10 := by unfold cap at le; linarith
  have arc := lower_both x hp tol (show ε + loss n ≤ d by
    linarith only [top,show loss n ≤ d/2 from lossle])
  have tmp := cmp x
  rw [show 256*d/256 = d by ring,radial_eq_tail x dp.le (by unfold cap at le; linarith)] at tmp
  have cmp' : K n x (256*d) ≤ 7*min (K n x ε) (geodesicCount n x ε) :=
    tmp.trans (Nat.mul_le_mul_left _ arc)
  have cr : (K n x (256*d):ℝ) ≤ 7 * (min (K n x ε) (geodesicCount n x ε):ℝ) := by
    exact_mod_cast cmp'
  linarith only [hgh x _ (by positivity) small, mul_le_mul_of_nonneg_left cr (h_pos hn).le]

theorem both_fixed (geometry : Geometry) (budget : BudgetBound C₀) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
      1 < h n * (min (K n x ε) (geodesicCount n x ε) : ℝ) ∧
      h n * (max (K n x ε) (geodesicCount n x ε) : ℝ) ≤ B := by
  obtain ⟨u,hu,low⟩ := both_large geometry budget 1
  obtain ⟨v,hv,fix⟩ := geometry.fixed budget
  refine ⟨min u (min v (1/10)),lt_min hu (lt_min hv (by norm_num)),?_⟩
  intro ε hp top
  obtain ⟨hu',hv',strip⟩ := And.imp_right le_min_iff.mp (le_min_iff.mp top)
  refine ⟨7*256^2*C₀/(ε/2)^2,?_⟩
  filter_upwards [low,fix (ε/2) (half_pos hp) (by linarith),
    loss_zero.eventually (ge_mem_nhds (half_pos hp)),eventually_gt_atTop 0]
    with n hlow up small hn
  intro x
  have bound := max_le (K_antitone x (show ε/2 ≤ ε by linarith))
    (upper_arc x (by linarith only [show loss n ≤ ε/2 from small] : ε/2 + loss n ≤ ε) strip)
  exact ⟨hlow x ε hp hu', (mul_le_mul_of_nonneg_left (by exact_mod_cast bound)
    (h_pos hn).le).trans (up x).2⟩


theorem upper (geometry : Geometry) (budget : BudgetBound C₀) : Upper := by
  obtain ⟨v,hv,fix⟩ := geometry.fixed budget
  intro ε pos
  refine ⟨7*256^2*C₀/(min v ε)^2,?_⟩
  filter_upwards [fix _ (lt_min hv pos) (min_le_left _ _),eventually_gt_atTop 0]
    with n est hn
  intro x
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (K_antitone x (min_le_right v ε)))
    (h_pos hn).le).trans (est x).2

theorem common_budget (geometry : Geometry) (budget : BudgetBound C₀)
    {b : ℕ → ℝ} (hb : Tendsto (fun n => b n / √(n:ℝ)) atTop atTop) :
    ∃ η : ℕ → ℝ, Shrinks η ∧ Antitone η ∧
      (∀ᶠ n in atTop, ∀ x : Ground n,
        (max (K n x (η n)) (geodesicCount n x (η n)) : ℝ) ≤ b n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Ground n,
        (max (K n x (η n)) (geodesicCount n x (η n)) : ℝ) / n < ε := by
  obtain ⟨δ,shr,mono,fit,frac⟩ := (upper geometry budget).sufficient hb
  let η := fun n => δ n + loss (max 1 n)
  have to_zero : Tendsto η atTop (𝓝 0) := by
    have tend : Tendsto (fun n : ℕ => max 1 n) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_right _ _) tendsto_id
    simpa [η,Function.comp_def] using shr.2.add (loss_zero.comp tend)
  have comp : ∀ᶠ n in atTop, ∀ x : Ground n,
      (max (K n x (η n)) (geodesicCount n x (η n)) : ℝ) ≤ (K n x (δ n) : ℝ) := by
    filter_upwards [to_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/10)),eventually_ge_atTop 1] with n lim hn
    intro x
    have le : δ n ≤ η n := le_add_of_nonneg_right (by unfold loss; positivity)
    have ee : δ n + loss n ≤ η n := by simp [η, max_eq_right hn]
    have h := max_le (K_antitone x le) (upper_arc x (δ := η n) ee lim)
    exact_mod_cast h
  refine ⟨η, ⟨fun n => add_pos_of_pos_of_nonneg (shr.1 n) (by unfold loss; positivity),
    to_zero⟩,?_,?_,?_⟩
  · intro n m hnm
    apply add_le_add (mono hnm)
    have hs : max 1 n ≤ max 1 m := max_le_max le_rfl hnm
    have step : h (max 1 m) ≤ h (max 1 n) := by
      unfold h
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hs))
    have cmp : spacing (max 1 m) ≤ spacing (max 1 n) :=
      mul_le_mul_of_nonneg_left step (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spacing_nonneg _) cmp 2) (by norm_num)
  · filter_upwards [comp,(eventually_exempt_iff _ _).mpr fit] with n cmp bound
    exact fun x => (cmp x).trans (bound x)
  · intro ε pos
    filter_upwards [comp,frac ε pos] with n cmp bound
    exact fun x => (div_le_div_of_nonneg_right (cmp x) (by positivity)).trans_lt (bound x)


theorem both_vanish (geometry : Geometry) (budget : BudgetBound C₀) (η : ℕ → ℝ)
    (shr : Shrinks η) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n,
      M < h n * (min (K n x (η n)) (geodesicCount n x (η n)) : ℝ) := by
  obtain ⟨t,hp,low⟩ := both_large geometry budget M
  filter_upwards [low,shr.2.eventually (ge_mem_nhds hp)] with n test small
  exact fun x => test x _ (shr.1 n) small

end Thomson.Email
