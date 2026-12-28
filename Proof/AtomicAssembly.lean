module

public import AtomicHankel
public import AtomicMargin
public import AtomicOrigin
public import AtomicExtension
public import GaussCoreDual
public import GaussCoreExtension
public import TailTheorem

@[expose] public section

/-! # From the Gaussian family to the Coulomb plane
The family is an explicit input. The integral coefficient and the
behavior at the pole are derived here.
-/
noncomputable section
namespace Thomson.Email.AtomicProfile
open Real MeasureTheory Set Filter Topology

variable (A : AtomicProfile)

theorem perturb_limit : Tendsto (perturb A.D) (𝓝[>] 0) (𝓝 (perturb A.D 0)) := by
  have fromH : ∀ r : ℝ, 0 ≤ r → perturb A.D r = (-1/2)*hankel (perturb A.D) (r/2) := by
    intro r hr
    rw [A.reflection (r/2) (by positivity),show (2:ℝ)*(r/2)=r by ring]
    ring
  have c : Continuous (fun r => (-1/2)*hankel (perturb A.D) (r/2)) :=
    continuous_const.mul (A.spatial.mass.hankel_cont.comp (continuous_id'.div_const _))
  rw [fromH 0 le_rfl]
  apply (c.continuousAt (x := 0)).continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (fromH r (mem_Ioi.mp hr).le).symm

theorem origin :
    Tendsto (fun r => 1/r - A.deficiency r) (𝓝[>] 0) (𝓝 (Triangle.constant/2)) := by
  rw [← A.perturb_zero]
  simpa only [deficiency,← sub_sub] using core_origin.sub A.perturb_limit

theorem dual (s : ℝ) (hs : 0 < s) :
    1 - s * hankel A.deficiency s = 2*s*A.deficiency (2*s) := by
  unfold deficiency
  rw [hankel_add core_mass A.spatial.mass,A.reflection s hs.le]
  linarith only [core_dual hs]

def plane : Plane Triangle.constant where
  Φ := A.deficiency
  finite := mass_add core_mass A.spatial.mass
  nn _ hr := A.nonnegative hr (A.spatial.parameter hr.le)
  origin := A.origin
  dual := A.dual
  bounds := A.margins fun _ hr => A.spatial.parameter hr.le

theorem tail_decay : TailDecay A.deficiency :=
  (core_extension.add A.complexData.extension).tail_decay A.plane.finite

end Thomson.Email.AtomicProfile
