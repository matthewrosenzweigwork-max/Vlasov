module
public import KineticRiesz.Impl.LaneA.GlobalLogShell
public import KineticRiesz.Impl.LaneA.GlobalLogBound
public import KineticRiesz.Impl.LaneA.GlobalLogDecomp
public import KineticRiesz.Impl.LaneA.GlobalLogPrefix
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

variable {u : Z 2 → ℝ} {W : Z 2 → ℝ}

theorem log_gradient (hd : 2 ≤ d) (he : EqRange d 0)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds 0 CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hT : 0 ≤ T) (hD : 0 ≤ D) :
    ∃ J : ℝ,0 ≤ J ∧ ∀ S ∈ Icc 0 T,∀ f Φ, IsWeightedCharSol K w f₀ S f Φ →
      (∀ t ∈ Icc 0 S,∀ x, ‖vlasovForce K (f t) x‖ ≤ D) →
      ∀ a : ℝ → ℝ, Continuous a → (∀ t,0 ≤ a t) →
      (∀ t ∈ Icc 0 S,LipschitzWith (a t).toNNReal (vlasovForce K (f t))) →
      ∀ z, ‖fderiv ℝ (f S) z‖ ≤ J * Real.exp (∫ u in (0:ℝ)..S, 1+a u) * shearWeight w S z := by
  obtain ⟨C,hC,hf,hg,_⟩ := length_derivatives hw hl
  let R := (1+T)*(∫ t in (0:ℝ)..T,D)
  obtain ⟨I,hI,hj⟩ := weight_radius hw R
  have hi0 := zero_le_one.trans hI
  refine ⟨C*I,by positivity,?_⟩
  intro S hs f Φ h hF a ha hp hx
  have hS := right_mem_Icc.mpr hs.1
  obtain ⟨hinj,he',hlbl,_⟩ := weighted_labels hd hr hk he hw hl hs.1 h
  have hab : ∀ᵐ t ∂volume.restrict (Ioo 0 S),
      LipschitzWith (a t).toNNReal (vlasovForce K (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hx _ (mem_Icc_of_Ioo ht)
  have hg' := flow_inverse_gap hs.1 h hinj (ha.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hp hab
  have habe : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ∀ x, ‖vlasovForce K (f t) x‖ ≤ D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hF _ (mem_Icc_of_Ioo ht)
  have hdisp : ∀ x, ‖((Φ S x).1-S • (Φ S x).2,(Φ S x).2)-x‖ ≤ R := by
    intro x
    apply (flow_displacement (a₁:=fun _ => D) hs.1 h (integrableOn_const measure_Ioo_lt_top.ne)
      (fun _ => hD) habe x).trans
    unfold R
    simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact mul_le_mul (add_le_add le_rfl hs.2) (mul_le_mul_of_nonneg_right hs.2 hD)
      (mul_nonneg hs.1 hD) (by positivity)
  have hl1 : 1 ≤ Real.exp (∫ u in (0:ℝ)..S,1+a u) :=
    Real.one_le_exp (intervalIntegral.integral_nonneg hs.1 (fun t _ => add_nonneg zero_le_one (hp t)))
  exact (transported_gradient hw hC hI hl1 hj he' hg' hdisp hl.2.1 hf hg (h.regular S hS).1 hlbl).2

end KineticRiesz.Impl.LaneA.WeakEnvelope
