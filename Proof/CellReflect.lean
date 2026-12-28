module

public import CellCentered

@[expose] public section

/-! # Central symmetry of the half-open lattice cell -/
noncomputable section
namespace Thomson.Competitor.Planar
open Real Set MeasureTheory

theorem centered_reflect : centered.map Neg.neg = centered := by
  let box : Set Vec := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1
  let closed : Set Vec := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let rev : Vec → Vec := fun u => (1,1) - u
  have mr : Measurable rev := (show Continuous rev from continuous_const.sub continuous_id).measurable
  have eq : volume.restrict box = volume.restrict closed := by
    have e : Ico (0:ℝ) 1 =ᵐ[volume] Icc (0:ℝ) 1 := Ico_ae_eq_Icc
    exact Measure.restrict_congr_set (Measure.set_prod_ae_eq e e)
  have pre : rev ⁻¹' closed = closed := by
    ext u
    simp only [rev,closed,mem_preimage,mem_prod,Prod.fst_sub,Prod.snd_sub,mem_Icc]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have inv : (volume.restrict box).map rev = volume.restrict box := by
    have hm : MeasurableSet closed := measurableSet_Icc.prod measurableSet_Icc
    have h := Measure.restrict_map (μ := volume) mr hm
    have hv : volume.map rev = volume := Measure.map_sub_left_eq_self volume (1,1)
    rw [hv,pre] at h
    rw [eq,h.symm]
  let tr : Vec → Vec := fun y => y - latticeMap (1/2,1/2)
  have mt : Measurable tr := (show Continuous tr from continuous_id.sub continuous_const).measurable
  let f := tr ∘ latticeMap
  have mf : Measurable f := mt.comp latticeMap_continuous.measurable
  have h : centered = (volume.restrict box).map f :=
    Measure.map_map mt latticeMap_continuous.measurable
  have comm : Neg.neg ∘ f = f ∘ rev := by
    funext x
    ext <;> simp [f,tr,rev,latticeMap] <;> ring
  rw [h,Measure.map_map measurable_neg mf,comm,← Measure.map_map mf mr,inv]

end Thomson.Competitor.Planar
