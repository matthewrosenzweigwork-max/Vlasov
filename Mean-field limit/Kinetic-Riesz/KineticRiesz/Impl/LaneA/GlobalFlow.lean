module
public import KineticRiesz.Impl.LaneA.GlobalCaps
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

variable {μ₀ : Measure (Z d)} {A P : ℝ}

theorem weighted_flow [NeZero d] (hd : 2 ≤ d) (hs0 : 0 ≤ s) (he : EqRange d s)
    (c : ℝ) (hw : IsAdmissibleWeight w) (hl : IsLengthAdmissible w f₀) :
    ∃ M C : ℝ, ∀ S f Φ, IsWeightedCharSol (kScale s c) w f₀ S f Φ →
       FlowData s c S (density f₀) Φ M C := by
  obtain ⟨hprob,h2,M,hM,hm⟩ := length_caps hw hl
  obtain ⟨C,hC,hcap⟩ := sheet_upper hw hl
  obtain ⟨hr,B,hb⟩ := Consequences.scaled_force (d:=d) hs0 c
  have hv : Measurable (kScale (d:=d) s c) := by unfold kScale rieszForce;fun_prop
  refine ⟨M,C,?_⟩
  intro S f Φ h
  obtain ⟨L,D,hL,hD⟩ := weightedCharSol_force_lip_bdd hd hr hb
    (by linarith [ForceC1.one_add_lt_of_eqRange he]) hw h
  have hmp (t) (ht : t ∈ Icc (0:ℝ) S) := weighted_mp hd he hr hb hw h ht
  refine ⟨hM,hC,hprob,h2,hm,charFlow_jointContinuousOn hL h.flow_zero h.flow_ode,hmp,
    fun t ht A hA hinc => Measure.le_iff.mpr (hcap _ (hmp t ht) A hA hinc),h.flow_zero,?_,
    (D:ℝ),D.2,?_⟩
  · intro z t ht
    have hj := (force_represents hv (h.regular t ht).1.continuous.measurable (h.nonneg t ht)
      (h.force_integrable t ht) (X Φ t z)).2
    rw [← show (density f₀).map (Φ t) = density (f t) from h.pushforward t ht,
      Measure.map_map measurable_fst (h.flow_continuous _ ht).measurable,
      integral_map (f := fun y : E d => kScale s c (X Φ t z - y)) (measurable_fst.comp (h.flow_continuous _ ht).measurable).aemeasurable
        (hv.comp (show Measurable (fun y : E d => X Φ t z - y) by fun_prop)).aestronglyMeasurable] at hj
    have ho := h.flow_ode z t ht
    change HasDerivWithinAt (fun u => Φ u z)
      (V Φ t z,vlasovForce (kScale s c) (f t) (X Φ t z)) _ _ at ho
    rw [hj] at ho
    exact ho
  · intro z t ht u hu
    have h1 := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => V Φ t z) (f' := fun t => vlasovForce (kScale s c) (f t) (X Φ t z)) (C := D)
      (fun x hx => charFlow_hasDeriv_snd h.flow_ode z hx)
      (fun x hx => hD x hx _) hu ht
    rwa [Real.norm_eq_abs] at h1

end KineticRiesz.Impl.LaneA.WeakEnvelope
