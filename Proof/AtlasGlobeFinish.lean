module

public import AtlasGlobePaths
public import AtlasGlobeMatch
public import AtlasDiskWindow
public import GoelInterior

@[expose] public section

/-!
# A competitor for every sufficiently large population

The constants are chosen before the population. The sites at bounded
depth use only separation. The remaining sites use the disk comparison,
with one common lift for both members of every pair.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe
open Filter Real Planar

namespace Mesh

structure Limits (L M : ℝ) : Prop where
  good : Good M
  width : 8 ≤ L
  speed : speedConstant ≤ L
  cost : 100*hessianConstant ≤ L
  large : 4*1000000000*L ≤ M
  small : 16*strainConstant ≤ M

theorem exists_limits : ∃ L M : ℝ, Limits L M := by
  let L := max 8 (max speedConstant (100*hessianConstant))
  let M := max (max (10*CommonSide.edgeFactor) 1000000)
    (max (4*1000000000*L) (16*strainConstant))
  refine ⟨L,M,⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _)⟩,le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

variable {L M d : ℝ} {n m r : ℕ}

theorem Limits.room (b : Limits L M) (hd : M ≤ d) : 2000000*L ≤ d := by
  linarith only [b.large,b.width,hd]

theorem Limits.strain (b : Limits L M) (hd : M ≤ d) :
    strainConstant/d^2 ≤ 1/16 := by
  have p : 1 ≤ d := by linarith only [hd,b.good.2]
  have pos : 0 < d := zero_lt_one.trans_le p
  rw [div_le_iff₀ (by positivity)]
  linarith only [hd,b.small,mul_le_mul_of_nonneg_left p pos.le]

variable (g : Mesh m n) (b : Limits L M)

theorem path_input (b : Limits L M) : g.PathInput M L := by
  intro y mem u hu
  exact g.paths (g.deep_at b.good mem.2) (g.room_at b.good mem.2) b.speed hu

theorem lift_taylor (b : Limits L M) {y : Center} (mem : y ∈ g.samples M) :
    DiskTaylor (g.scaled y) (g.cuts.d y) hessianConstant L := by
  have deep := g.deep_at b.good mem.2
  exact ⟨hessianConstant_pos.le,by linarith only [b.width],b.cost,b.room mem.2,
    fun _ hu => (g.scaled_deriv deep hu).differentiableAt,fun _ hu => g.linear_deriv deep hu⟩

theorem inside (hm : 2*(cost m+1) ≤ (4:ℝ)^r) :
    Interior ((g.tiles b.good (g.path_input b)).param hm)
      (2*M) (1/10000) strainConstant 1000000000 := by
  intro i
  let y := g.entry b.good i
  have mem : y ∈ g.samples M := g.entry_mem b.good i
  have eq := g.depth_entry b.good (g.path_input b) hm i
  rcases le_total (g.cuts.d y) (2*M) with shallow | high
  · exact Or.inl ⟨eq.le.trans shallow,g.guard b.good (g.path_input b) hm i⟩
  right
  obtain ⟨matchData⟩ := g.disk_match b.good (g.path_input b) hm b.large i high
  have deep := g.deep_at b.good mem.2
  have fit : g.Fits y 0 := by
    rw [Fits,norm_zero]
    exact div_nonneg (g.cuts.nonneg y) (by norm_num)
  have costBound := g.strain_cost deep fit
  refine ⟨matchData.window (H := hessianConstant) (g := g.strain y 0) ?_ b.width
    (g.strain_det deep fit) (costBound.trans (b.strain mem.2)) ?_ (g.strain_metric deep fit)⟩
  · rw [eq]
    exact g.lift_taylor b mem
  · rw [eq]
    exact costBound

end Mesh

theorem cut_charts : CutCharts := by
  obtain ⟨L,M,b⟩ := Mesh.exists_limits
  obtain ⟨m,N,h⟩ := eventually_mesh
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (2*(cost m+1)) (by norm_num : (1:ℝ) < 4)
  refine ⟨M+3584,cost m,L,Mesh.strainConstant,1000000000,2*M,1/10000,r,hr.le,
    by unfold cost; positivity, by linarith only [b.width],
    Mesh.strainConstant_pos.le,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨g⟩ := h n hn
  exact ⟨g.level,g.count b.good,g.cuts,g.tiles b.good (g.path_input b),g.inside b hr.le⟩

theorem atlas : Email.Atlas Planar.concrete := cut_charts.atlas
theorem upper :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ n : ℕ in atTop,
      ∃ y : Config n, Feasible y ∧ Kernel.remainder y Triangle.constant ≤ G*n :=
  cut_charts.upper

end Thomson.Competitor.Cylinder.Globe

#print axioms Thomson.Competitor.Cylinder.Globe.cut_charts
#print axioms Thomson.Competitor.Cylinder.Globe.atlas
#print axioms Thomson.Competitor.Cylinder.Globe.upper

