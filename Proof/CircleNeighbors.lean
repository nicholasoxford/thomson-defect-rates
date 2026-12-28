module

public import CircleFrame
public import CircleBand
public import StrainGround

@[expose] public section

/-! A six-neighbor criterion for a covered ring. -/
noncomputable section
namespace Thomson.CircleSix
open Real
open LocalGap (proj chord_identity)
variable {n : ℕ} {x : Config n} {i j : Fin n}

def nearby (x : Config n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j ≠ i ∧ dist (x i) (x j) ≤ 164/100*spacing n)

theorem mem : j ∈ nearby x i ↔ j ≠ i ∧ dist (x i) (x j) ≤ 164/100*spacing n := by
  simp [nearby]

def Regular (x : Config n) (i : Fin n) : Prop :=
  ∀ j ∈ nearby x i, 999/1000*spacing n ≤ dist (x i) (x j) ∧
    dist (x i) (x j) ≤ 1001/1000*spacing n

def Ring (x : Config n) (i : Fin n) : Prop :=
  ∀ z : Point, ‖z‖ = 1 → dist (x i) z = 82/100 * spacing n →
  ∃ j, dist (x j) z ≤ 81/100 * spacing n

theorem projection_le {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖proj p q‖ ≤ dist p q := by
  have h := RadialStars.proj_sq hp hq
  nlinarith only [h,sq_nonneg (dist p q ^ 2),norm_nonneg (proj p q),
    (dist_nonneg : 0 ≤ dist p q)]

theorem six_nearby (unit : ∀ j, ‖x j‖ = 1) (small : spacing n ≤ 1/100)
    (rg : Regular x i) (second : ∀ j ∈ nearby x i, Regular x j)
    (ring : Ring x i) : 6 ≤ (nearby x i).card := by
  have pos := Marking.positive_spacing i
  obtain ⟨θ,dot,test⟩ := frame x (unit i)
  apply six (θ := θ)
  · intro φ
    obtain ⟨z,hz,rad,matchz⟩ := test (82/100*spacing n) φ (by positivity) (by linarith)
    obtain ⟨j,hj⟩ := ring z hz rad
    have near : j ∈ nearby x i := by
      refine mem.mpr ⟨?_,?_⟩
      · rintro rfl
        linarith
      · linarith only [pos,hj,rad,dist_triangle_right (x i) (x j) z]
    obtain ⟨lo,hi⟩ := rg j near
    have eq := chord_identity (unit i) (unit j) hz
    rw [matchz] at eq
    refine ⟨j,near,probe_cos pos small lo hi rad hj dist_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (projection_le (unit i) (unit j)) (projection_le (unit i) hz)
        (norm_nonneg _) dist_nonneg) ?_⟩
    linarith only [eq]
  · intro j hj k hk ne broad
    obtain ⟨l,h⟩ := rg k hk
    obtain ⟨a,b⟩ := rg j hj
    have rim (hit : dist (x k) (x j) ≤ 164/100*spacing n) :=
      (second k hk j (mem.mpr ⟨ne, hit⟩)).2
    have eq := chord_identity (unit i) (unit k) (unit j)
    rw [dot] at eq
    refine next_cos pos small l h a b rim dist_nonneg (mul_nonneg (norm_nonneg _)
      (norm_nonneg _)) (mul_le_mul (projection_le (unit i) (unit k))
      (projection_le (unit i) (unit j)) (norm_nonneg _) dist_nonneg) ?_ broad
    linarith only [eq]

theorem radial_of_six (enough : 6 ≤ (nearby x i).card) {η : ℝ} (hη : 0 ≤ η)
    (close : ∀ j ∈ nearby x i, |dist (x i) (x j) - spacing n| ≤ η*spacing n) :
    Radial x η i := by
  constructor
  · intro j ne
    by_cases hit : j ∈ nearby x i
    · linarith only [(abs_le.mp (close _ hit)).1]
    · have far : ¬dist (x i) (x j) ≤ 164/100*spacing n := fun u => hit (mem.mpr ⟨ne,u⟩)
      linarith only [far,spacing_nonneg n,mul_nonneg hη (spacing_nonneg n)]
  · let s := nearby x i
    let v := s.orderEmbOfFin (k := s.card) rfl
    refine ⟨fun j => v (Fin.castLE enough j), ?_, ?_⟩
    · intro j k hj
      exact Fin.ext (congrArg (fun a : Fin s.card => a.val) (v.injective hj))
    · intro j
      have hj := s.orderEmbOfFin_mem rfl (Fin.castLE enough j)
      exact ⟨(mem.mp hj).1, by dsimp [v]; linarith only [(abs_le.mp (close _ hj)).2]⟩

end Thomson.CircleSix
