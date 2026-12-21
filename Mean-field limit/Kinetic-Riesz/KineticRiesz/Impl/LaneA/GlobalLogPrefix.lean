module
public import KineticRiesz.Impl.LaneA.GlobalLog
public import KineticRiesz.Impl.LaneA.WeakLengthDeriv
public import KineticRiesz.Impl.LaneA.WeakTimeRoll
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

variable {N : ℝ}

variable {c r : ℝ}

theorem restrict_solution (h : IsWeightedCharSol K w f₀ T f Φ) (hS : S ≤ T) :
    IsWeightedCharSol K w f₀ S f Φ := by
  have hi : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS
  obtain ⟨D,hD⟩ := h.weighted
  exact ⟨fun t ht => h.force_integrable t (hi ht),h.flow_zero,
    fun t ht => h.flow_continuous t (hi ht),
    fun z t ht => (h.flow_ode z t (hi ht)).mono hi,
    fun t ht => h.nonneg t (hi ht),fun t ht => h.pushforward t (hi ht),
    fun t ht => h.regular t (hi ht),D,fun t ht => hD t (hi ht)⟩

theorem log_prefix (hd : 2 ≤ d) (he : EqRange d 0)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds 0 CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (ht : 0 ≤ T) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ S ≤ T, ∀ f Φ, IsWeightedCharSol K w f₀ S f Φ →
      ∀ t ∈ Icc 0 S, IsProbabilityMeasure ((density (f t)).map Prod.fst) ∧
      (density (f t)).map Prod.fst ≤ ENNReal.ofReal C • volume ∧
      ∀ x, ‖vlasovForce K (f t) x‖ ≤ D := by
  have : NeZero d := ⟨by omega⟩
  have hm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
  obtain ⟨C,hC,hcap⟩ := sheet_upper hw hl
  obtain ⟨D,hD,hcost⟩ := log_force_cost hd hk hm hC
  obtain ⟨R,hR,hinc⟩ := log_velocity hd he hr hk hw hl ht
  have hr0 := zero_le_one.trans hR
  have hc0 := zero_le_one.trans hC
  refine ⟨C*R^d,D*R,by positivity,by positivity,?_⟩
  intro S hst f Φ h t hu
  have hmp := weighted_mp hd he hr hk hw h hu
  obtain ⟨B,hB⟩ := h.weighted
  obtain ⟨_,_,hρ⟩ := density_shear_bound hd hw
    (fun t ht => (h.regular t ht).1.continuous.measurable) (fun t ht => (hB t ht).1)
  obtain ⟨u,hreg,hn,heq,_⟩ := hρ t hu
  let ζ := (density (f t)).map Prod.fst
  have hsp : (density f₀).map (fun z => (Φ t z).1) = ζ := by
    unfold ζ density
    rw [← h.pushforward t hu,Measure.map_map measurable_fst hmp.measurable]
    rfl
  have : IsProbabilityMeasure ζ := by
    rw [← hsp]
    constructor
    rw [Measure.map_apply (show Measurable (fun z => (Φ t z).1) from hmp.measurable.fst) MeasurableSet.univ,
      preimage_univ,density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hl.1.2.1 (ae_of_all _ hl.1.1),hl.1.2.2,ENNReal.ofReal_one]
  have hh := hcap _ hmp R hR (hinc S hst f Φ h t hu)
  refine ⟨this,by change ζ ≤ _;rw [←hsp];exact Measure.le_iff.mpr hh,?_⟩
  have hb : ∀ᵐ y, u y ≤ C * R ^ d := by
    apply density_le hreg (by positivity)
    change ζ = ofRho u at heq
    rw [← heq,← hsp];exact hh
  intro x
  rw [(force_represents hm (h.regular t hu).1.continuous.measurable (h.nonneg t hu)
    (h.force_integrable t hu) x).2]
  exact hcost R hR ζ inferInstance u hreg hn heq hb x

end KineticRiesz.Impl.LaneA.WeakEnvelope
