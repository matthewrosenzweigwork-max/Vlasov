module

public import KineticRiesz.Impl.LaneH.GibbsUltra.FillTransport
public import KineticRiesz.LaneH.GibbsObserved

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Set KineticRiesz KineticRiesz.LaneH
open scoped ENNReal

/-- The conditional fill preserves each finite domination constant. This keeps
all fixed-size interaction integrals meaningful for the actual smoothed law. -/
theorem fillLaw_le_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P Q : Measure α} [IsFiniteMeasure P] {T : α → β} (hT : Measurable T)
    {c : ℝ≥0∞} (hc : Q ≤ c • P) : fillLaw P T Q ≤ c • P := by
  have hd := Measure.map_mono hc hT
  rw [Measure.map_smul c hT.aemeasurable] at hd
  have hm := Measure.measurable_rnDeriv (Q.map T) (P.map T)
  have hr : (Q.map T).rnDeriv (P.map T) ≤ᵐ[P.map T] fun _ => c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm ?_
    intro E hE _
    rw [setLIntegral_const, mul_comm]
    exact (Measure.setLIntegral_rnDeriv_le E).trans (by
      simpa only [Measure.smul_apply,smul_eq_mul,mul_comm] using hd E)
  have ha : ∀ᵐ z ∂P, (Q.map T).rnDeriv (P.map T) (T z) ≤ c := ae_of_ae_map hT.aemeasurable hr
  unfold fillLaw
  exact (withDensity_mono ha).trans_eq (withDensity_const _)

theorem fillLaw_integrable_of_le_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P Q : Measure α} [IsFiniteMeasure P] {T : α → β} (hT : Measurable T)
    {c : ℝ≥0∞} (hc : Q ≤ c • P) (hcfin : c ≠ ⊤) {g : α → ℝ} (hg : Integrable g P) :
    Integrable g (fillLaw P T Q) :=
  (hg.smul_measure hcfin).mono_measure (fillLaw_le_smul hT hc)

theorem fillLaw_modEnergy_integrable {d N : ℕ} {s : ℝ} (hs : 0 < s)
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hW : ModEnergyWellDefined s f₀)
    (hN : 1 ≤ N) {Q : Measure (Config d N)} {D : Phase d → Phase d}
    (hD : Measurable D) {c : ℝ≥0∞} (hc : Q ≤ c • prodLaw f₀ N) (hcfin : c ≠ ⊤) :
    Integrable (modEnergy (N := N) s f₀) (fillLaw (prodLaw f₀ N) (fun Z i => D (Z i)) Q) := by
  have := KineticRiesz.Impl.LaneF.restore_densMeas_isProb hf
  have : IsProbabilityMeasure (prodLaw f₀ N) := by unfold prodLaw; infer_instance
  exact fillLaw_integrable_of_le_smul
    (Measurable.of_eval fun i => hD.comp (measurable_pi_apply i)) hc hcfin
    (integral_modEnergy_prodLaw hs hf hW hN).1

end KineticRiesz.Impl.LaneH.GibbsUltra
