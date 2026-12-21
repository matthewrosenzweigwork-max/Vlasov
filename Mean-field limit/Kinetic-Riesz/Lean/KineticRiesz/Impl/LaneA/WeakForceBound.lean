module
public import KineticRiesz.Impl.LaneA.WeakUniform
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


variable {ζ : Measure (E d)} {C D : ℝ}

def forceBudget (d : ℕ) (s C : ℝ) := 2 + C * ∫ y : E d, a (s+2) y

theorem bump_bound [IsProbabilityMeasure ζ] (hs : 0 ≤ s) (hsd : s + 2 < (d : ℝ))
    (hC : 0 ≤ C) (hρ : ζ ≤ ENNReal.ofReal C • volume) (x : E d) :
    Integrable (fun y => hazard s (x-y)) ζ ∧ bump s ζ x ≤ forceBudget d s C := by
  have ha : Integrable (fun y => a (s+2) (x-y)) (ENNReal.ofReal C • volume) :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable
      (a_int (by linarith) hsd)).smul_measure ENNReal.ofReal_ne_top
  have hi := ha.mono_measure hρ
  have hmeas : Measurable (fun y => hazard s (x-y)) :=
    measurable_const.add ((measurable_const.sub measurable_id).norm.pow_const _)
  have h2 : Integrable (fun y => 2 + a (s+2) (x-y)) ζ := (integrable_const _).add hi
  have h1 : Integrable (fun y => hazard s (x-y)) ζ := by
    apply h2.mono' hmeas.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (hazard_nonneg _ _)]
    exact hazard_le hs _
  refine ⟨h1,(integral_mono h1 h2 (fun y => hazard_le hs _)).trans ?_⟩
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,forceBudget]
  apply add_le_add_right
  apply (integral_mono_measure hρ (ae_of_all _ fun y => a_nonneg _ _) ha).trans
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul,integral_sub_left_eq_self]

theorem force_bound [NeZero d] [IsProbabilityMeasure ζ] {H : E d → E d}
    (hs : 0 ≤ s) (hsd : s + 2 < (d : ℝ))
    (hC : 0 ≤ C) (hρ : ζ ≤ ENNReal.ofReal C • volume) (hK : boundedKernel s D K)
    (he : ∀ x, represents K H ζ x) :
    (∀ x, ‖H x‖ ≤ 2 * D * forceBudget d s C) ∧
      LipschitzWith (Real.toNNReal (2 * D * forceBudget d s C)) H := by
  have : NullSingletonClass ζ := ⟨fun x => le_antisymm
    ((hρ {x}).trans (by simp)) bot_le⟩
  have hs' (x) : x ∈ safe s K H ζ := ⟨(bump_bound hs hsd hC hρ x).1,he x⟩
  have h' (x) := mul_le_mul_of_nonneg_left (bump_bound hs hsd hC hρ x).2 hK.1
  constructor
  · intro x
    have h := safe_size hK (hs' x)
    linarith [h' x,norm_nonneg (H x)]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (safe_pair hK (hs' x) (hs' y)).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    apply le_trans _ (Real.le_coe_toNNReal _)
    linarith [h' x,h' y]

end KineticRiesz.Impl.LaneA.WeakEnvelope
