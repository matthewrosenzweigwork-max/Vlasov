module
public import KineticRiesz.Pro.ClassForceBoth
public import KineticRiesz.Pro.ClassPairData
public import KineticRiesz.Pro.ClassOrder
/-! Deterministic estimates needed for the projected part of TC-7. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {d n : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
variable {K : E → E → Pos d} {L : E → E → Pos d →L[ℝ] ℝ}
variable {A B C M : ℝ≥0∞}

structure Bounds (μ ν : Measure E) (P : E → E → ℝ) (B C M : ℝ≥0∞) : Prop where
  center : IsCentered μ ν P
  meas : Measurable (Function.uncurry P)
  joint : eLpNorm (Function.uncurry P) 2 (μ.prod ν) ≤ B
  row : ∀ᵐ x ∂μ, eLpNorm (P x) 2 ν ≤ C
  col : ∀ᵐ y ∂ν, eLpNorm (fun x => P x y) 2 μ ≤ C
  sup : ∀ᵐ p ∂μ.prod ν, ‖P p.1 p.2‖ₑ ≤ M

lemma project_top (hK : Measurable (Function.uncurry K))
    (hky : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A)
    (hl : ∀ᵐ p ∂μ.prod ρ, ‖L p.1 p.2‖ₑ ≤ M) :
    ∀ᵐ p ∂ν.prod ρ, ‖project μ (act K L) p.1 p.2‖ₑ ≤ A * M := by
  have hz : ∀ᵐ z ∂ρ, ∀ᵐ x ∂μ, ‖L x z‖ₑ ≤ M :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hl)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hky,Measure.quasiMeasurePreserving_snd.ae hz]
    with p hp hq
  have hm : Measurable (fun x => K x p.1) := hK.comp (measurable_id.prodMk measurable_const)
  refine (enorm_integral_le_lintegral_enorm _).trans ?_

  refine le_trans ?_ (mul_le_mul_left hp M)
  rw [← lintegral_mul_const _ hm.enorm]
  refine lintegral_mono_ae (hq.mono fun x hx => ?_)
  exact (ContinuousLinearMap.le_opENorm (L x p.2) (K x p.1)).trans
    ((mul_le_mul_left hx _).trans_eq (mul_comm _ _))

theorem project_bounds (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hc : IsCentered ν ρ (project μ (act K L)))
    (hkx : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hky : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A)
    (hb : eLpNorm (Function.uncurry L) 2 (μ.prod ρ) ≤ B)
    (hr : ∀ᵐ x ∂μ, eLpNorm (L x) 2 ρ ≤ C)
    (hl : ∀ᵐ z ∂ρ, eLpNorm (fun x => L x z) 2 μ ≤ C)
    (hm : ∀ᵐ p ∂μ.prod ρ, ‖L p.1 p.2‖ₑ ≤ M) :
    Bounds ν ρ (project μ (act K L)) (A*B) (A*C) (A*M) := by
  exact ⟨hc,project_meas μ (act_meas hK hL),
    (project_two hK hL hkx hky).trans (mul_le_mul_right hb _),
    project_rows hK hL hky hr,
    hl.mono fun z hz => (project_columns hK hL hkx hky z).trans (mul_le_mul_right hz _),
    project_top hK hky hm⟩

#print axioms project_bounds
end KineticRiesz.Pro.Class.Triple
