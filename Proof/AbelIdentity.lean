module

public import AbelProfile
public import AbelScaledProjection
public import AbelSquaredProjection

@[expose] public section

/-!
# The inverse profile realizes the prescribed projection

Away from the pole the Abel identity in squared coordinates pulls back
by the strictly increasing arc map. The input vanishes beyond L, so we
can shorten the upper limit to the arc corresponding to L.
-/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory

variable {h L : ℝ} {w : ℝ → ℝ}

private theorem liftRad_squared {x : ℝ} (hx : 0 < x) (lt : x < L) :
    projection L (liftRad h L w) x =
      (1/2)*halfAbel (L^2)
        (restored (extendedSlope h (L^2)) (extendedCurve h (L^2)) (weights h w) (L^2))
        (x^2) := by
  rw [projection_square hx lt]
  apply congrArg ((1/2:ℝ)*·)
  unfold halfAbel
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [liftRad,sq_sqrt (le_trans (sq_nonneg x) hs.1.le)]

private theorem liftRad_inside (hh : 0 < h) (hl : 0 < L) (sm : h^2*L^2 < 4)
    (c : ContinuousOn w (Ioi 0)) {x : ℝ} (hx : 0 < x) (lt : x < L) :
    projection L (liftRad h L w) x = projection (psi h L) w (psi h x) := by
  have sx : 0 < x^2 := pow_pos hx 2
  have sl : x^2 < L^2 := (sq_lt_sq₀ hx.le hl.le).mpr lt
  have top : arcSquared h (L^2) = (psi h L)^2 := by rw [arcSquared,sqrt_sq hl.le]
  have low : arcSquared h (x^2) = (psi h x)^2 := by rw [arcSquared,sqrt_sq hx.le]
  have pl : psi h x < psi h L := by
    apply (sq_lt_sq₀ (psi_pos hh hx).le (psi_pos hh hl).le).mp
    rw [← low,← top]
    exact arcSquared_strictMono hh sm ⟨sx.le,sl.le⟩ ⟨sq_nonneg L,le_rfl⟩ sl
  have cf : ContinuousOn (weights h w) (Icc (x^2/2) (L^2)) :=
    (weights_cont hh c).mono (fun _ hs => (half_pos sx).trans_le hs.1)
  have mid : x^2 ∈ Ioo (x^2/2) (L^2) := ⟨half_lt_self sx,sl⟩
  rw [liftRad_squared hx lt,projection_square (psi_pos hh hx) pl,← top,← low,
    restored_abel (extendedSlope_deriv sm) (extendedCurve_cont sm)
      (extendedSlope_pos sm) cf mid,scaled_projection hh sx sl sm]
  apply congrArg ((1/2:ℝ)*·)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have pos := psi_pos hh (sqrt_pos.mpr (sx.trans hy.1))
  simp only [arcSquared,sqrt_sq pos.le,weights]

theorem liftRad_projection (hh : 0 < h) (hl : 0 < L) (sm : h^2*L^2 < 4)
    (c : ContinuousOn w (Ioi 0)) (cut : ∀ y, L ≤ y → w y = 0)
    (u : ℝ) (hu : u ∈ Ioo (0:ℝ) (π/h)) :
    projection L (liftRad h L w) (xi h u) = projection (π/h) w u := by
  obtain ⟨hx,eq⟩ := psi_xi hh hu
  have off : ∀ y, psi h L ≤ y → w y = 0 :=
    fun y hy => cut y ((psi_ge hh hl sm).trans hy)
  rw [projection_shorten (psi_pos hh hl) (psi_le_max hh L) off]
  rcases lt_or_ge (xi h u) L with lt|ge
  · rw [liftRad_inside hh hl sm c hx lt,eq]
  · have le : psi h L ≤ u := (psi_increases hh ge).trans_eq eq
    rw [projection_vanish hl ge,projection_vanish (psi_pos hh hl) le]

end Thomson.Email
