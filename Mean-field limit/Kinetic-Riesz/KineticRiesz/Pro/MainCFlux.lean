module
public import KineticRiesz.Pro.MainCIBP
public import KineticRiesz.Pro.MainCL2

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

theorem velocity_ibp {g U : Phase d → ℝ} (hg : ContDiff ℝ 1 g) (hgp : IsProbDensity g)
    (hU : LocallyLipschitz U) (hUi : Integrable U (densMeas g))
    (c : Pos d → Pos d) (hi : Integrable (fun x => fderiv ℝ U x (0,c x.1)) (densMeas g))
    (hf : Integrable (fun x => fderiv ℝ g x (0,c x.1) / g x * U x) (densMeas g)) :
    ∫ x, fderiv ℝ U x (0,c x.1) ∂densMeas g =
      -(∫ x, fderiv ℝ g x (0,c x.1) / g x * U x ∂densMeas g) := by
  have hfin : ∀ᵐ x ∂(volume : Measure (Phase d)), ENNReal.ofReal (g x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm := hg.continuous.measurable.ennreal_ofReal
  rw [densMeas,integrable_withDensity_iff_integrable_smul' hm hfin] at hi hf hUi
  rw [densMeas,integral_withDensity_eq_integral_toReal_smul hm hfin,
    integral_withDensity_eq_integral_toReal_smul hm hfin]
  simp only [ENNReal.toReal_ofReal (hgp.1 _),smul_eq_mul] at hi hf hUi ⊢
  let A := fun x : Phase d => g x * fderiv ℝ U x (0,c x.1)
  let B' := fun x : Phase d => g x * (fderiv ℝ g x (0,c x.1) / g x * U x)
  have hd : (A + B') =ᵐ[volume] fun x => fderiv ℝ (g * U) x (0,c x.1) := by
    filter_upwards [ae_differentiableAt_of_locallyLipschitz volume hU] with x hx
    simp only [A,B',Pi.add_apply,fderiv_mul (hg.differentiable one_ne_zero x) hx,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    by_cases hz : g x = 0
    · simp [Glaeser.fderiv_eq_zero_of_nonneg hgp.1 hz,hz]
    rw [← mul_assoc,mul_div_cancel₀ _ hz,mul_comm _ (U x)]
  have hmult : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1 * q.2) := by fun_prop
  have hl : LocallyLipschitz (g * U) :=
    hmult.locallyLipschitz.comp (hg.locallyLipschitz.prodMk hU)
  have hi' : Integrable (A+B') := hi.add hf
  have hzero := velocity_zero hl c hUi (hi'.congr hd)
  rw [eq_neg_iff_add_eq_zero,← integral_add hi hf]
  exact (integral_congr_ae hd).trans hzero

#print axioms velocity_ibp
end KineticRiesz.Pro.MainC
