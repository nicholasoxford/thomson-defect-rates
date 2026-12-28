module

public import DyadicGeoCircles

@[expose] public section

/-!
# Admissible circles from disjoint caps at unmarked sites
Rather than using the areas of radially projected facets, retain just
chord disks of radius 1.8h at the unmarked sites. The separation condition
alone already puts their union above three quarters of total area.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} {t M H : ℝ}

def patches (x : Ground n) (t : ℝ) : Set Center :=
  ⋃ i ∈ (marked x.val t)ᶜ, disk (site x i) (9/40*h n)

theorem patches_compact (x : Ground n) (t : ℝ) : IsCompact (patches x t) := by
  let : CompactSpace Center := Spherical.compact_sphere
  apply (Finset.finite_toSet _).isCompact_biUnion
  intro i _
  exact (isClosed_le continuous_const (height_cont (site x i))).isCompact

theorem spacing_lower (hn : 0 < n) (ht' : t < 1/100000) :
    18/5*h n < (1-t)*spacing n := by
  have root : √(3:ℝ) ≤ 7/4 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have coeff : 37/10 ≤ √(8*π/√3) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),le_div_iff₀ (by positivity)]
    linarith only [root,pi_gt_d2]
  unfold spacing
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (h_pos hn)
  exact lt_of_lt_of_le (by norm_num : (18:ℝ)/5 < 999/1000*(37/10))
    (mul_le_mul (by linarith only [ht']) coeff (by norm_num) (by linarith only [ht']))

theorem patch_disjoint (x : Ground n) (hn : 0 < n) (ht' : t < 1/100000) :
    (↑((marked x.val t)ᶜ) : Set (Fin n)).PairwiseDisjoint
      (fun i => disk (site x i) (9/40*h n)) := by
  intro i hi j _ ne
  have hp := h_pos hn
  have clear : i ∉ marked x.val t := Finset.mem_compl.mp hi
  have sep := (spacing_lower hn ht').trans_le ((unmarked clear).1.1 j ne.symm)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have a : dist (x.val i) z.val ≤ 8*(9/40*h n) :=
    (disk_mem (site x i) z (by positivity : 0 ≤ 9/40*h n)).mp hz
  have b : dist (x.val j) z.val ≤ 8*(9/40*h n) :=
    (disk_mem (site x j) z (by positivity : 0 ≤ 9/40*h n)).mp hz'
  rw [dist_comm] at b
  linarith only [dist_triangle (x.val i) z.val (x.val j),a,b,sep]

theorem patch_area (x : Ground n) (hn : 0 < n) (ht' : t < 1/100000) (small : h n ≤ 1/8) :
    round.real (patches x t) = ((marked x.val t)ᶜ.card:ℝ) * (81/100*(h n)^2) := by
  have hp := h_pos hn
  have area (i : Fin n) : round.real (disk (site x i) (9/40*h n)) = 81/100*(h n)^2 := by
    rw [disk_mass _ (by positivity) (by linarith)]
    ring
  rw [patches,measureReal_biUnion_finset (patch_disjoint x hn ht') (fun _ _ => disk_meas _ _)]
  simp_rw [area,Finset.sum_const,nsmul_eq_mul]

theorem mark_count (x : Ground n) (ht : 0 ≤ t) (ht' : t < 1/100000)
    (few : (D (errors n x) t : ℝ) ≤ M / h n) :
    ((marked x.val t).card:ℝ) ≤ 7 * (M / h n) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left few (by norm_num : (0:ℝ) ≤ 7))
  change _ ≤ 7 * (D (cappedErrors n x) t : ℝ)
  rw [radial_eq_tail x ht ht']
  exact_mod_cast marked_card (x := x.val) x.property.1.2 (by linarith : t ≤ 1/1000)

theorem patch_lower (x : Ground n) (hn : 0 < n) (ht : 0 ≤ t) (ht' : t < 1/100000)
    (hm : 1 ≤ M) (small : M*h n ≤ 1/100)
    (few : (D (errors n x) t : ℝ) ≤ M / h n) :
    3/4 ≤ round.real (patches x t) := by
  have hp := h_pos hn
  have sh : h n ≤ 1/8 := by
    linarith only [mul_le_mul_of_nonneg_right hm hp.le,small]
  have count : ((marked x.val t).card:ℝ) + ((marked x.val t)ᶜ.card:ℝ) = n := by
    exact_mod_cast (show (marked x.val t).card + (marked x.val t)ᶜ.card = n by
      rw [Finset.card_add_card_compl,Fintype.card_fin])
  have upper := mul_le_mul_of_nonneg_right (mark_count x ht ht' few) (sq_nonneg (h n))
  rw [show 7*(M/h n)*h n^2 = 7*(M*h n) by field_simp] at upper
  rw [patch_area x hn ht' sh]
  linarith only [congrArg (fun y : ℝ => (h n)^2*y) count,scale_eq hn,upper,small]

def angle (M H : ℝ) := testRadius (2*M) H

theorem angle_range (hm : 1 ≤ M) (hh : 1 ≤ H) :
    0 < angle M H ∧ angle M H ≤ 1/10 := radius_range (by linarith) hh

/-- Clearance is required in chord distance, throughout the circle. -/
def Free (x : Ground n) (t H α : ℝ) (z : Center) : Prop :=
  (∃ v : Center, ∃ i ∉ marked x.val t,
    dist (x.val i) v.val ≤ 9/5*h n ∧ inner ℝ z.val v.val = cos α) ∧
  ∀ v : Center, inner ℝ z.val v.val = cos α →
    ∀ i ∈ marked x.val t, H*h n < dist (x.val i) v.val

theorem free_period (x : Ground n) (hn : 0 < n) (ht : 0 ≤ t) (ht' : t < 1/100000)
    (hm : 1 ≤ M) (hh : 1 ≤ H) (small : M*h n ≤ 1/100)
    (thin : H*h n ≤ angle M H) (few : (D (errors n x) t : ℝ) ≤ M / h n)
    {g : Center → ℝ} (mg : Measurable g) (ig : Integrable g round)
    (quant : ∀ z, Free x t H (angle M H) z → ∃ k : ℤ,
      |CapLip.average (angle M H) g z| = |(k:ℝ)*(π/3)-2*π*cos (angle M H)|) :
    Period (angle M H) g := by
  have hp := h_pos hn
  have mp : 0 < M := by linarith
  have hp' : 0 < H := by linarith
  obtain ⟨ha,hs⟩ := angle_range hm hh
  have size : ((marked x.val t).card:ℝ) * (2*angle M H*(H*h n)) ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_right (mark_count x ht ht' few) (by positivity :
      0 ≤ 2*angle M H*(H*h n))).trans
    unfold angle testRadius
    apply le_of_eq
    field_simp
    ring
  apply period_of_circles (p := site x) (patches_compact x t)
    (patch_lower x hn ht ht' hm small few) ha hs (by positivity) thin size mg ig
  rintro z ⟨v,hv,e⟩ clear
  obtain ⟨i,hi,me⟩ := mem_iUnion₂.mp hv
  have d : dist (x.val i) v.val ≤ 8*(9/40*h n) :=
    (disk_mem (site x i) v (by positivity)).mp me
  exact quant z ⟨⟨v,i,Finset.mem_compl.mp hi,by linarith only [d],e⟩,clear⟩


/-- Remaining construction stated directly on the circles meeting a
1.8h cap around an unmarked site. No probability estimate on that set
is an input, and no conditions are imposed on the disk it bounds. -/
def FieldInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    1 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ (g : Center → ℝ) (A : Spherical.Modes ℕ), Measurable g ∧ Integrable g round ∧
          (∀ z, Free x t H (angle M H) z → ∃ k : ℤ,
            |CapLip.average (angle M H) g z| = |(k:ℝ)*(π/3)-2*π*cos (angle M H)|) ∧
          Resolution A x t (L*h n) j B (angle M H) g

theorem connection_of_field (fields : FieldInput) : Connection := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,bp,lp,wp,tp,ev⟩ := fields M hm
  obtain ⟨ha,hs⟩ := angle_range hm hh
  have small : Tendsto (fun n => M * h n) atTop (𝓝 0) := by
    simpa using h_zero.const_mul M
  have thin : Tendsto (fun n => H * h n) atTop (𝓝 0) := by
    simpa using h_zero.const_mul H
  refine ⟨angle M H,B,L,w,min τ (1/200000),ha,hs,bp,lp,wp,by positivity,?_⟩
  filter_upwards [ev,eventually_gt_atTop 0,
    small.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    thin.eventually (ge_mem_nhds ha)] with n field hn sm t₀
  intro x t ht top few j range
  obtain ⟨g,A,mg,ig,per,res⟩ := field x t ht (top.trans (min_le_left _ _)) few j range
  exact ⟨g,A,free_period x hn ht.le (by linarith only [top,min_le_right τ (1/200000)])
    hm hh sm t₀ few mg ig per,res⟩

theorem geometry_of_field (fields : FieldInput) : Geometry :=
  geometry_of_connection (connection_of_field fields)

end Thomson.DyadicGeo
