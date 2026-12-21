module
public import KineticRiesz.Impl.LaneA.WeakAdapter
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

theorem shear_budget {C : ℝ} {B : ℝ≥0} {u : Z d → ℝ} (hm : Measurable K)
    (hw : IsAdmissibleWeight w) (hr : ContDiff ℝ 1 u) (hn : ∀ z, 0 ≤ u z)
    (hu : ∀ z, u z ≤ C * shearWeight w t z)
    (hu' : ∀ z, ‖fderiv ℝ u z‖ ≤ C * shearWeight w t z)
    (hb : ∀ y, (∫⁻ z : Z d, ‖K (z.1 - y)‖ₑ * ENNReal.ofReal (C * shearWeight w t z)) ≤ B) :
    WeightBudget K u B := by
  refine ⟨hm,hr,hn,B.coe_nonneg,?_⟩
  intro y
  let A := fun z : Z d => C * shearWeight w t z * ‖K (z.1-y)‖
  have hA : Measurable A := by
    have hw' : Continuous w := hw.2.1.continuous
    have hw'' : Continuous (shearWeight w t) := by
      unfold shearWeight
      fun_prop
    exact (measurable_const.mul hw''.measurable).mul (hm.comp (measurable_fst.sub measurable_const)).norm
  have hnA (z) : 0 ≤ A z := mul_nonneg ((hn z).trans (hu z)) (norm_nonneg _)
  have hB : (∫⁻ z, ENNReal.ofReal (A z)) ≤ B := by
    apply le_trans _ (hb y)
    apply lintegral_mono
    intro z
    dsimp only [A]
    rw [ENNReal.ofReal_mul' (norm_nonneg _),ofReal_norm,mul_comm]
  refine ⟨A,?_,?_,fun z => mul_le_mul_of_nonneg_right (hu z) (norm_nonneg _),
    fun z => mul_le_mul_of_nonneg_right (hu' z) (norm_nonneg _)⟩
  · refine ⟨hA.aestronglyMeasurable,?_⟩
    change (∫⁻ z, ‖A z‖ₑ) < ⊤
    simp_rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hnA _)]
    exact hB.trans_lt ENNReal.coe_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnA) hA.aestronglyMeasurable]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hB

end KineticRiesz.Impl.LaneA.WeakEnvelope
