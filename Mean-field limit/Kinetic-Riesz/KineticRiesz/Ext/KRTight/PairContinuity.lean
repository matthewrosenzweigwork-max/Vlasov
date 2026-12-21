module
public import KineticRiesz.Ext.KRTight.Response
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff
public import KineticRiesz.Frozen.LaneE.IsTestFamily
public import KineticRiesz.Frozen.LaneE.Pairing

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

open FourierTransform TemperedDistribution
theorem tag_pairing_continuous (d : ℕ) (q : ℝ) :
    Continuous (fun p : Hq d q × 𝓢(PhaseE d, ℂ) =>
      KineticRiesz.Fluct.pairing (p.1 : 𝓢'(PhaseE d, ℂ)) p.2) := by
  have hc : Continuous (fun p : Hq d q × 𝓢(PhaseE d, ℂ) =>
      BesselPotentialSpace.toLpₗᵢ (PhaseE d) ℂ (-q) 2 p.1) :=
    (LinearIsometryEquiv.continuous _).comp continuous_fst
  simp only [BesselPotentialSpace.toLpₗᵢ_apply] at hc
  unfold KineticRiesz.Fluct.pairing
  refine Complex.continuous_re.comp (f := fun p : Hq d q × 𝓢(PhaseE d, ℂ) => (p.1 : 𝓢'(PhaseE d, ℂ)) p.2) ?_
  let μ := (volume : Measure (PhaseE d))
  let r : ℝ≥0∞ := (1 - (2 : ℝ≥0∞)⁻¹)⁻¹
  have hp : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨one_le_two⟩
  have hr : Fact (1 ≤ r) := by simp [fact_iff, r]
  have hh : ENNReal.HolderConjugate 2 r := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  let s := fun x : PhaseE d => (((1 + ‖x‖ ^ 2) ^ (q / 2) : ℝ) : ℂ)
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ r μ →L[ℂ] ℂ :=
    (ContinuousLinearMap.lsmul ℂ ℂ).flip.lpPairing μ 2 r
  let B := fourierCLM ℂ 𝓢(PhaseE d,ℂ) ∘L (SchwartzMap.smulLeftCLM ℂ s) ∘L
    fourierInvCLM ℂ 𝓢(PhaseE d,ℂ)
  simp only [toDistr_eq]
  change Continuous (fun p : Hq d q × 𝓢(PhaseE d,ℂ) => L p.1.toLp
    (SchwartzMap.toLpCLM ℂ ℂ r μ (B p.2)))
  exact (L.continuous.comp hc).clm_apply
    ((SchwartzMap.toLpCLM ℂ ℂ r μ).continuous.comp (B.continuous.comp continuous_snd))

#print axioms tag_pairing_continuous
end KineticRiesz.Pro.Fluct
