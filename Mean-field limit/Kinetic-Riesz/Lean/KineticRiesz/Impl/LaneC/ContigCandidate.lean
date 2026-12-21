module

public import KineticRiesz.Impl.LaneC.PositionEnergy
public import KineticRiesz.Impl.LaneC.GibbsAssembly
public import KineticRiesz.Impl.LaneC.ContigDefsTypes
public import KineticRiesz.LaneE.ProdLaw
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Private implementation of the complete candidate at manuscript line 3166.
There is no assumed partition bound and no change to the temperature range.
The declaration is not a frozen anchor. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Contig
open MeasureTheory Set Filter
open KineticRiesz.Impl.LaneC.Radial
open scoped ENNReal

variable {d : ℕ} {f₀ : Phase d → ℝ}

theorem project_density (hf : IsProbDensity f₀) :
    AEMeasurable (spatialDensityL f₀) (volume : Measure (Pos d)) ∧
      (densMeas f₀).map Prod.fst = volume.withDensity (spatialDensityL f₀) := by
  have h : AEMeasurable (fun z => ENNReal.ofReal (f₀ z))
      ((volume : Measure (Pos d)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aestronglyMeasurable.aemeasurable
  refine ⟨h.lintegral_prod_right',?_⟩
  ext A hA
  rw [Measure.map_apply measurable_fst hA,densMeas,withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA]
  have he : Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Pos d)) := by ext z; simp
  rw [he,Measure.volume_eq_prod,setLIntegral_prod _ h.restrict,Measure.restrict_univ]
  rfl

theorem cor_contig_candidate : cor_contig_type := by
  intro d s hs0 hs f₀ hf₀ hρ hlog β B hβ
  obtain ⟨M,hM,hρ⟩ := hρ
  let ρ : Measure (Pos d) := volume.withDensity (spatialDensityL f₀)
  let : IsProbabilityMeasure (densMeas f₀) := KineticRiesz.LaneE.densMeas_isProbabilityMeasure hf₀
  obtain ⟨hm,hπ⟩ := project_density hf₀
  let : IsProbabilityMeasure ρ := by
    change IsProbabilityMeasure (volume.withDensity (spatialDensityL f₀))
    rw [← hπ]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hd : 0 < d := by exact_mod_cast (show 0 < (d : ℝ) by linarith)
  let : NeZero d := ⟨hd.ne'⟩
  have hzero : ∀ x : Pos d, ρ {x} = 0 := by
    intro x
    change (volume.withDensity (spatialDensityL f₀)) {x} = 0
    exact measure_singleton x
  have hρb : ρ ≤ M • volume := by
    calc
      ρ ≤ volume.withDensity (fun _ : Pos d => M) := withDensity_mono hρ
      _ = _ := withDensity_const _
  have hlog' : s = 0 → ∃ R : ℝ, ∀ᵐ x ∂ρ, ‖x‖ ≤ R := by
    intro H
    obtain ⟨R,hR⟩ := hlog H
    refine ⟨R,(ae_withDensity_iff' hm).mpr ?_⟩
    filter_upwards [hR] with x hx
    exact fun hne => le_of_not_gt fun hgt => hne (hx hgt)
  have hfin : ∀ᵐ x : Pos d, spatialDensityL f₀ x < ∞ :=
    hρ.mono fun _ hx => hx.trans_lt hM
  have hp : ∀ x : Pos d, meanPot s f₀ x = ∫ y, val s ‖x-y‖ ∂ρ := by
    intro x
    rw [show ρ = volume.withDensity (spatialDensityL f₀) from rfl,
      integral_withDensity_eq_integral_toReal_smul₀ hm hfin,meanPot]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul,mul_comm,rieszPotential,val]
  have hI : selfEnergy s f₀ = ∫ x, meanPot s f₀ x ∂ρ := by
    rw [show ρ = volume.withDensity (spatialDensityL f₀) from rfl,
      integral_withDensity_eq_integral_toReal_smul₀ hm hfin,selfEnergy]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul,mul_comm])
  obtain ⟨C,K,H⟩ := position_control measurable_fst hπ hzero hρb hM.ne hs0 hs hlog' hp hI β hβ
  exact contig_of_control (β := β) hs0 hf₀ (C := C) (K := K) H

end KineticRiesz.Impl.LaneC.Contig
