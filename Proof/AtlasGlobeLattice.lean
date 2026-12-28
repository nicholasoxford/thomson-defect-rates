module

public import AtlasGlobeArea

@[expose] public section

/-!
# Closed lattice tiles and disjoint open representatives

The site selection uses the full closed parallelogram to give
pointwise coverage. For area disjointness it suffices that the first
representative lies in the open parallelogram.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe
open Real MeasureTheory Set Planar

abbrev OpenSquare := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

theorem open_subset : OpenSquare ⊆ unitSquare :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem centered_open : centered = (volume.restrict OpenSquare).map reference := by
  have same : Ico (0:ℝ) 1 =ᵐ[volume] Ioo (0:ℝ) 1 :=
    Ico_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm
  have law : volume.restrict (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) = volume.restrict OpenSquare :=
    Measure.restrict_congr_set (Measure.set_prod_ae_eq same same)
  have m : Measurable (fun x : Grid => x - latticeMap (1/2,1/2)) :=
    measurable_id.sub measurable_const
  rw [centered,para,Measure.map_map m latticeMap_continuous.measurable,law]
  rfl

theorem centered_in_tile : ∀ᵐ x ∂centered, x ∈ tile := by
  rw [unit_law]
  exact ae_restrict_mem tile_compact.measurableSet

theorem node_add (i j : Index) : node (i+j) = node i+node j := by
  ext <;> simp [node,site] <;> ring

theorem node_sub (i j : Index) : node (i-j) = node i-node j := by
  rw [eq_sub_iff_add_eq,←node_add,sub_add_cancel]

theorem reference_shift (p : Grid) (i : Index) :
    reference (p+((i.1:ℝ),(i.2:ℝ))) = reference p + node i := by
  rw [reference,reference,latticeMap_add,latticeMap_index]
  abel

private theorem reference_surjective (z : Grid) : ∃ p : Grid, reference p = z := by
  let a := √(2/√3)
  let b := 2*z.2/(a*√3)
  have pa : 0 < a := by unfold a; positivity
  have second : a*√3*b = 2*z.2 := by
    unfold b
    field_simp
  refine ⟨(z.1/a-b/2+1/2,b+1/2),?_⟩
  apply Prod.ext
  · change a*(z.1/a-b/2+1/2+(b+1/2)/2)-a*(1/2+1/2/2) = z.1
    field_simp
    ring
  · change a*√3*(b+1/2)/2-a*√3*(1/2)/2 = z.2
    linarith only [second]

theorem lattice_cover (z : Grid) :
    ∃ i : Index, ∃ u ∈ tile, z = u + node i := by
  obtain ⟨p,rfl⟩ := reference_surjective z
  let i := (⌊p.1⌋,⌊p.2⌋)
  let q : Grid := p - ((i.1:ℝ),(i.2:ℝ))
  have fract (x : ℝ) : x - (⌊x⌋:ℝ) ∈ Icc (0:ℝ) 1 := by
    exact ⟨sub_nonneg.mpr (Int.floor_le x),by linarith only [Int.lt_floor_add_one x]⟩
  refine ⟨i,reference q,⟨q,⟨fract _,fract _⟩,rfl⟩,?_⟩
  rw [←reference_shift]
  unfold q
  rw [sub_add_cancel]

theorem lattice_scaled {h : ℝ} (hh : 0 < h) (z : Grid) :
    ∃ i : Index, ∃ u ∈ tile, z + h • (-u) = h • node i := by
  obtain ⟨i,u,hu,e⟩ := lattice_cover (h⁻¹ • z)
  have eq := congrArg (fun w : Grid => h • w) e
  change h • (h⁻¹ • z) = h • (u+node i) at eq
  rw [smul_inv_smul₀ hh.ne',smul_add] at eq
  exact ⟨i,u,hu,by rw [eq,smul_neg]; abel⟩

private theorem interior_int {x y : ℝ} {k : ℤ} (a : x ∈ Ioo (0:ℝ) 1)
    (b : y ∈ Icc (0:ℝ) 1) (e : x = y+(k:ℝ)) : k = 0 := by
  have lo : (-1:ℝ) < k := by linarith only [a.1,b.2,e]
  have hi : (k:ℝ) < 1 := by linarith only [a.2,b.1,e]
  have l : (-1:ℤ) < k := by exact_mod_cast lo
  have u : k < 1 := by exact_mod_cast hi
  omega

theorem lattice_unique {p v : Grid} {i : Index} (a : p ∈ OpenSquare) (b : v ∈ tile)
    (e : reference p = v + node i) : reference p = v := by
  obtain ⟨q,hq,rfl⟩ := b
  rw [←reference_shift] at e
  have same := reference_inj e
  have x := interior_int (k := i.1) a.1 hq.1 (congrArg Prod.fst same)
  have y := interior_int (k := i.2) a.2 hq.2 (congrArg Prod.snd same)
  rw [x,y] at same
  simp only [Int.cast_zero,Prod.mk_zero_zero,add_zero] at same
  exact congrArg reference same

end Thomson.Competitor.Cylinder.Globe
