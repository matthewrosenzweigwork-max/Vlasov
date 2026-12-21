module
public import KineticRiesz.Pro.MainCDeleteC
public import KineticRiesz.Pro.MainCFineSum
public import KineticRiesz.Pro.MainPBound
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Impl.LaneE.Criterion

theorem combine_errors {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U C S G R : X → ℝ} {A B D : ℝ}
    (hUC : Measurable fun x => U x - C x)
    (hS : ∀ᵐ x ∂μ, S x = C x - G x + R x)
    (hA : ∫⁻ x, ‖U x - C x‖ₑ ∂μ ≤ ENNReal.ofReal A)
    (hB : eLpNorm G 2 μ ≤ ENNReal.ofReal B)
    (hD : ∫⁻ x, ‖R x‖ₑ ∂μ ≤ ENNReal.ofReal D) :
    ∫⁻ x, ‖U x - S x‖ₑ ∂μ ≤ ENNReal.ofReal A + (ENNReal.ofReal B + ENNReal.ofReal D) := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top ((hB.trans_lt ENNReal.ofReal_lt_top).ne)
  have hG : ∫⁻ x, ‖G x‖ₑ ∂μ ≤ ENNReal.ofReal B := by
    rw [← eLpNorm_one_eq_lintegral_enorm hm]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hB
  refine le_trans ?_ (add_le_add hA (add_le_add hG hD))
  rw [← lintegral_add_left' hm.aemeasurable.enorm,← lintegral_add_left hUC.enorm]
  refine lintegral_mono_ae ?_
  filter_upwards [hS] with x hx
  rw [show U x - S x = U x - C x + (G x - R x) by rw [hx]; ring]
  exact (enorm_add_le _ _).trans (add_le_add le_rfl enorm_sub_le)

theorem endpoint_meas (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr : 0 < r) (hg : ContDiff ℝ 1 (f t)) (ha : Continuous (aAt a₀ Zf t))
    (ha0 : ∀ x, 0 ≤ aAt a₀ Zf t x) (hb : 0 < b) :
    Measurable fun z : Config d N => ustat (fluct (Kr K χ r) (f t)) z -
      fineC K χ ψ r b f (aAt a₀ Zf) t z := by
  have hk := (Kr_continuous hχ hK2.continuousOn hr).measurable
  have hf := measurable_fluct hg hk (measurable_force hg.continuous.measurable hk)
  have hc : Continuous (fun z => ψ (aAt a₀ Zf t z / b)) :=
    hψ.1.continuousOn.comp_continuous (ha.div_const _) (fun z => div_nonneg (ha0 _) hb.le)
  simp_rw [fineC_ustat]
  exact (measurable_ustat hf).sub (measurable_ustat (rawPair_meas hk (hc.measurable.smul (deletedVelocity_meas hg))))

#print axioms combine_errors
#print axioms endpoint_meas
end Fine
end KineticRiesz.Pro.MainC
