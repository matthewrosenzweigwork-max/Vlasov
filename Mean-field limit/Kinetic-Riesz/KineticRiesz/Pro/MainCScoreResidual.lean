module
public import KineticRiesz.Pro.MainCScoreScale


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

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem centered_residual {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {k W D : Phase d → Phase d → ℝ} (hk : IsCentered μ μ k)
    (hW : StronglyMeasurable (Function.uncurry W)) {M : ℝ} (hM : ∀ z y, |W z y| ≤ M)
    (hD : Measurable (Function.uncurry D)) (he : ∀ z y, D z y = k z y - W z y + ∫ u, W z u ∂μ) :
    IsCentered μ μ (fun z y => k z y - recenter μ W z y) ∧
    eLpNorm (Function.uncurry (fun z y => k z y - recenter μ W z y)) 2 (μ.prod μ) ≤
      2 * eLpNorm (Function.uncurry D) 2 (μ.prod μ) := by
  refine ⟨isCentered_sub μ hk (recenter_props hW M hM).2.2,?_⟩
  have hR : Integrable (fun z => ∫ y, W z y ∂μ) μ :=
    integrable_of_sm_bound hW.integral_prod_right M (fun z => abs_integral_le_of_bound (hM z))
  have hL (y : Phase d) : Integrable (fun z => W z y) μ :=
    integrable_of_sm_bound (hW.comp_measurable measurable_prodMk_right) M (fun z => hM z y)
  have hid : Function.uncurry (fun z y => k z y - recenter μ W z y) =ᵐ[μ.prod μ]
      fun p => D p.1 p.2 - ∫ z, D z p.2 ∂μ := by
    have h1 : ∀ᵐ p ∂μ.prod μ, ∫ z, k z p.2 ∂μ = 0 :=
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hk.2.2
    have h2 : ∀ᵐ p ∂μ.prod μ, Integrable (fun z => k z p.2) μ :=
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hk.1.prod_left_ae
    filter_upwards [h1,h2] with p hzero hi
    simp only [he,Function.uncurry,recenter]
    rw [integral_add (f := fun z => k z p.2 - W z p.2) (hi.sub (hL p.2)) hR, integral_sub hi (hL _), hzero]
    ring
  rw [eLpNorm_congr_ae hid]
  have h := eLpNorm_sub_average (μ := μ) (ν := μ) (p := 2) (by norm_num) hD
  rw [ENNReal.ofReal_ofNat] at h
  exact h

theorem scoreR_diff {g a : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (hk : Measurable (Kr K χ r)) [IsProbabilityMeasure (densMeas g)]
    {B : ℝ} (hB : ∀ y, ‖Kr K χ r y‖ ≤ B) (ψ : ℝ → ℝ) (b : ℝ) (z y : Phase d) :
    scoreR (Kr K χ r) g (fun x => velScore g x - regScore ψ b a g x) z y =
      fluct (Kr K χ r) g z y - pairG K χ ψ r b 1 false g a z y +
        ∫ u, pairG K χ ψ r b 1 false g a z u ∂densMeas g := by
  rw [fluct_eq_scoreR hg hn]
  simp only [pairG,Bool.false_eq_true,ite_false,mul_one,regScore,scoreR,inner_sub_right]
  rw [integral_inner_force hg hn hk _ hB,inner_sub_left _ _ (ψ _ • _)]
  ring

#print axioms centered_residual
#print axioms scoreR_diff
end KineticRiesz.Pro.MainC
