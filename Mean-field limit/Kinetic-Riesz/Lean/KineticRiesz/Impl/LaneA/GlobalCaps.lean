module
public import KineticRiesz.Impl.LaneA.GlobalLogAll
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

def kScale (s c : ℝ) (x : E d) := c • rieszForce s x

def X (Φ : ℝ → Z d → Z d) (t : ℝ) (z : Z d) := (Φ t z).1
def V (Φ : ℝ → Z d → Z d) (t : ℝ) (z : Z d) := (Φ t z).2

structure FlowData (s c S : ℝ) (μ₀ : Measure (Z d)) (Φ : ℝ → Z d → Z d)
    (M C : ℝ) : Prop where
  cm : 0 ≤ M
  cc : 1 ≤ C
  prob : IsProbabilityMeasure μ₀
  second : Integrable (fun z => ‖z.2‖ ^ 2) μ₀
  bound : μ₀ ≤ ENNReal.ofReal M • volume
  joint : ContinuousOn (fun p : ℝ × Z d => Φ p.1 p.2) (Icc (0:ℝ) S ×ˢ univ)
  mp : ∀ t ∈ Icc 0 S,MeasurePreserving (Φ t) volume volume
  space : ∀ t ∈ Icc 0 S,∀ A : ℝ, 1 ≤ A → (∀ z, ‖V Φ t z-z.2‖ ≤ A-1) →
    μ₀.map (X Φ t) ≤ ENNReal.ofReal (C*A^d) • volume
  init : ∀ z, Φ 0 z = z
  ode : ∀ z,∀ t ∈ Icc 0 S, HasDerivWithinAt (fun u => Φ u z)
    (V Φ t z, ∫ y, kScale s c (X Φ t z-X Φ t y) ∂μ₀) (Icc 0 S) t
  vlip : ∃ G : ℝ,0 ≤ G ∧ ∀ z, ∀ t ∈ Icc 0 S,∀ u ∈ Icc 0 S,
    ‖V Φ t z-V Φ u z‖ ≤ G*|t-u|

theorem length_caps (hw : IsAdmissibleWeight w) (hl : IsLengthAdmissible w f₀) :
    IsProbabilityMeasure (density f₀) ∧ Integrable (fun z => ‖z.2‖ ^ 2) (density f₀) ∧
      ∃ M : ℝ, 0 ≤ M ∧ density f₀ ≤ ENNReal.ofReal M • volume := by
  obtain ⟨A,hA,hu,_,_⟩ := length_derivatives hw hl
  obtain ⟨D,hD,h⟩ := sheet_local hw hu
  let W := ∫⁻ y : Z d, ENNReal.ofReal (w y)
  have ht : W ≠ ⊤ := by
    unfold W
    rw [Measure.volume_eq_prod,lintegral_prod_symm' _ hw.2.1.continuous.measurable.ennreal_ofReal]
    exact lintegral_weight_ne_top hw
  refine ⟨⟨?_⟩,?_,(D*W).toReal, ENNReal.toReal_nonneg,?_⟩
  · rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hl.1.2.1 (ae_of_all _ hl.1.1),hl.1.2.2,ENNReal.ofReal_one]
  · unfold density
    rw [integrable_withDensity_iff_integrable_smul' hl.2.1.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hl.1.1 _),smul_eq_mul]
    refine (hw.2.2.2.const_mul A).mono'
      (hl.2.1.continuous.mul (continuous_snd.norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hl.1.1 _) (sq_nonneg _))]
    apply (mul_le_mul_of_nonneg_right (hu z) (sq_nonneg _)).trans
    nlinarith [mul_nonneg hA (hw.1 z).le]
  · rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hD ht)]
    apply Measure.le_iff.mpr
    intro E hE
    rw [density,withDensity_apply _ hE, Measure.smul_apply,smul_eq_mul,← setLIntegral_const]
    apply lintegral_mono
    intro z
    exact (h 1 z z.2 (by simp)).trans (mul_le_mul' le_rfl (lintegral_mono fun y => by
      unfold sheet; split <;> simp))

end KineticRiesz.Impl.LaneA.WeakEnvelope
