module
public import KineticRiesz.Impl.LaneA.WeakDominate
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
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

variable {p q P A N R a₀ r z : ℝ}

variable {C M : ℝ} {u : E d → ℝ}

theorem force_cost [NeZero d] (hs : 0 ≤ s) (ht : 1+s < (d:ℝ)) (hq : (d:ℝ) < q)
    (ha : 1 ≤ A) (hu : Normalized p M u) (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hk : KernelBounds s CK K) (hm : Measurable K)
    (hc : HasCost d s q p) (hb : ∀ᵐ x, u x ≤ C * A ^ d)
    (x : E d) :
    ‖∫ y, K (x-y) ∂ofRho u‖ ≤ (max CK 1 * expense d s q C) * M * A := by
  have h0 : 0 < max CK 1 := lt_max_of_lt_right one_pos
  have h1 := one_pos.trans_le hM
  have h2 := dominate_kernel hk hc hC ha hM hu.nn hb x
  obtain ⟨hi,he⟩ := majorant_cost hs ht hq (one_pos.trans_le ha) hu hM C x
  have hint : Integrable (fun y => u y • K (x-y)) :=
    (hi.const_mul (max CK 1 * M)).mono'
      (hu.reg.smul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable h2
  unfold ofRho
  rw [integral_withDensity_eq_integral_toReal_smul hu.reg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hu.nn _)]
  calc
    _ ≤ ∫ y, ‖u y • K (x-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (max CK 1 * M) * majorant s q A C p M u x y :=
      integral_mono_ae hint.norm (hi.const_mul _) h2
    _ = (max CK 1 * M) * ∫ y, majorant s q A C p M u x y := integral_const_mul _ _
    _ ≤ (max CK 1 * M) * (A * expense d s q C) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem field_cost (hd : 2 ≤ d) (hs : 0 ≤ s) (ht : 1+s < (d:ℝ))
    (hK : KernelBounds s CK K) (hm : Measurable K) (hp : 1 < p)
    (he : edge d s ≤ p) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, 1 ≤ A → ∀ μ : Measure (E d), IsProbabilityMeasure μ →
      ∀ u : E d → ℝ, Measurable u → (∀ x,0 ≤ u x) → μ = ofRho u →
      MemLp u (ENNReal.ofReal p) volume → (∀ᵐ x, u x ≤ C * A ^ d) →
      ∀ x, ‖∫ y, K (x-y) ∂μ‖ ≤ D * (1 + rnorm p u) * A := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q,hq,hc⟩ := sharp_cost hd hs ht he
  refine ⟨max CK 1 * expense d s q C,?_,?_⟩
  · have h : 0 ≤ ∫ y : E d, edgeProfile s q y := integral_nonneg (fun y => profile_nn ..)
    have h0 : 0 < max CK 1 := lt_max_of_lt_right one_pos
    have h1 := one_pos.trans_le hC
    unfold expense
    positivity
  intro A ha μ hμ u hu hn hμ' hL hb x
  have hM : 1 ≤ 1 + rnorm p u := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hB := normalized (one_pos.trans hp) (one_pos.trans_le hM) hu hn hμ' hL
    (le_add_of_nonneg_left zero_le_one)
  rw [hμ']
  exact force_cost hs ht hq ha hB hM hC hK hm hc hb x

end KineticRiesz.Impl.LaneA.WeakEnvelope
