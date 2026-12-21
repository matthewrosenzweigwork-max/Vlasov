module
public import KineticRiesz.Ext.KRTight.Complex
public import KineticRiesz.Ext.KRTight.Transport

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem transport_empirical_second (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ, ∀ t ∈ Icc (0:ℝ) T, ∀ ξ : PhaseE d,
      eLpNorm (fun Z : Config d N => ((Real.sqrt N)⁻¹ : ℂ) *
        ∑ i, (planeDeriv ξ (Z i) ((Z i).2, vlasovForce K (f t) (Z i).1) -
          ∫ y, planeDeriv ξ y (y.2,vlasovForce K (f t) y.1) ∂densMeas (f t)))
        2 (prodLaw (f t) N) ≤ B * ENNReal.ofReal (1 + ‖ξ‖^2) := by
  obtain ⟨A,hA,ha⟩ := transport_second hd hK2 hs hKb hr hw hf hsol
  obtain ⟨C,hC⟩ := force_bounds hd hs hK2 hKb hr hw T.2 hsol
  refine ⟨2*A,by finiteness,?_⟩
  intro N t ht ξ
  have hp := isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
    (KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol ht)
  have hc : Continuous (fun y => planeDeriv ξ y (y.2, vlasovForce K (f t) y.1)) := by
    have hfc := (hC t ht).2.continuous
    unfold planeDeriv plane
    fun_prop
  obtain ⟨hg,hb⟩ := ha t ht ξ
  rw [mul_assoc]
  exact (complex_empirical_second hp hc.measurable hg N).trans (mul_le_mul_right hb _)

#print axioms transport_empirical_second
end KineticRiesz.Pro.Fluct
