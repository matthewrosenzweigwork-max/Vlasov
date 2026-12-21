module
public import KineticRiesz.Pro.MainCJ

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

/-- Integral Minkowski at exponent two, by Tonelli with two
independent copies of the integration variable. -/
theorem minkowski_two {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} [SFinite ν] [SFinite μ]
    {F : X → Y → ℝ} (hF : Measurable (Function.uncurry F))
    {B : X → ℝ≥0∞} (hB : Measurable B) (h : ∀ x, eLpNorm (F x) 2 μ ≤ B x) :
    eLpNorm (fun y => ∫ x, F x y ∂ν) 2 μ ≤ ∫⁻ x, B x ∂ν := by
  have hrow (x) : Measurable (F x) := hF.comp measurable_prodMk_left
  have hcol (y) : Measurable (fun x => F x y) := hF.comp measurable_prodMk_right
  have hJ : StronglyMeasurable (fun y => ∫ x, F x y ∂ν) :=
    hF.stronglyMeasurable.integral_prod_left
  refine ennreal_le_of_sq_le_sq ?_
  rw [← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hJ.aestronglyMeasurable]
  let W := fun y (q : X × X) => ‖F q.1 y‖ₑ * ‖F q.2 y‖ₑ
  have hW : Measurable (Function.uncurry W) :=
    (hF.comp (measurable_snd.fst.prodMk measurable_fst)).enorm.mul
      (hF.comp (measurable_snd.snd.prodMk measurable_fst)).enorm
  calc ∫⁻ y, ‖∫ x, F x y ∂ν‖ₑ ^ 2 ∂μ ≤ ∫⁻ y, ∫⁻ q, W y q ∂ν.prod ν ∂μ := by
        refine lintegral_mono fun y => ?_
        have hcol' := (hcol y).enorm.aemeasurable (μ := ν)
        unfold W
        rw [lintegral_prod_mul hcol' hcol',← sq]
        exact pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2
    _ = ∫⁻ q, ∫⁻ y, W y q ∂μ ∂ν.prod ν := lintegral_lintegral_swap hW.aemeasurable
    _ ≤ ∫⁻ q, B q.1 * B q.2 ∂ν.prod ν := by
        refine lintegral_mono fun q => ?_
        refine le_trans ?_ (mul_le_mul' (h q.1) (h q.2))
        rw [eLpNorm_two_eq (hrow q.1),eLpNorm_two_eq (hrow q.2)]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
          (hrow q.1).enorm.aemeasurable (hrow q.2).enorm.aemeasurable
    _ = (∫⁻ x, B x ∂ν)^2 := by rw [lintegral_prod_mul hB.aemeasurable hB.aemeasurable,sq]

#print axioms minkowski_two
end KineticRiesz.Pro.MainC
