module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory InformationTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem norm_integral_bounded {g : α → ℝ} {B : ℝ}
    (hg : IsBoundedTest g) (hB : ∀ x, |g x| ≤ B) (P : Measure α) [IsProbabilityMeasure P] :
    |∫ x, g x ∂P| ≤ B := by
  refine abs_integral_le_integral_abs.trans ?_
  exact (integral_mono (bounded_prob_integrable hg P).abs (integrable_const B) hB).trans_eq (by simp)

theorem weighted_test_integrable {g r : α → ℝ} {P : Measure α}
    {B : ℝ} (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hr : Integrable r P) :
    Integrable (fun x => r x * g x) P :=
  (hr.abs.mul_const B).mono' (hr.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))

/-- This is the quantitative parameter-law change caused by conditioning.
Only an L¹ likelihood change is needed, with no lower bound on individual
conditional success probabilities. -/
theorem bounded_test_change_reference (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {g : α → ℝ} {B : ℝ}
    (hg : Measurable g) (hB0 : 0 ≤ B) (hB : ∀ x, |g x| ≤ B) :
    |(∫ x, g x ∂P) - ∫ x, g x ∂Q| ≤ B * ∫ x, |(P.rnDeriv Q x).toReal - 1| ∂Q := by
  let ρ := fun x => (P.rnDeriv Q x).toReal
  have hρ : Integrable ρ Q := Measure.integrable_toReal_rnDeriv
  have hgI : Integrable g Q := bounded_prob_integrable ⟨hg,B,hB0,hB⟩ Q
  have hρg := weighted_test_integrable hg hB hρ
  have hdiff : Integrable (fun x => ρ x - 1) Q := hρ.sub (integrable_const 1)
  have hEq : ((∫ x, g x ∂P) - ∫ x, g x ∂Q) = ∫ x, (ρ x - 1) * g x ∂Q := by
    rw [← integral_toReal_rnDeriv_mul hPQ,← integral_sub hρg hgI]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    change ρ x * g x - g x = (ρ x - 1) * g x
    ring
  rw [hEq]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (weighted_test_integrable hg hB hdiff).abs (hdiff.abs.const_mul B)
    (fun x => ?_)).trans_eq (integral_const_mul _ _)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)).trans_eq (mul_comm _ _)

variable [TopologicalSpace α] [TopologicalSpace β] [OpensMeasurableSpace (α × β)]

/-- The actual parameter-block mixture converges against every bounded
continuous joint test: conditioned parameter reweighting is harmless in L¹. -/
theorem kernel_joint_narrow
    (π : Measure α) (πn : ℕ → Measure α) [IsProbabilityMeasure π] [∀ n, IsProbabilityMeasure (πn n)]
    (κ : Kernel α β) (κn : ℕ → Kernel α β) [IsMarkovKernel κ] [∀ n, IsMarkovKernel (κn n)]
    (hπ : ∀ n, πn n ≪ π)
    (hπL : Tendsto (fun n => ∫ x, |((πn n).rnDeriv π x).toReal - 1| ∂π) atTop (𝓝 0))
    (hκ : ∀ᵐ x ∂π, ∀ g : β →ᵇ ℝ, Tendsto (fun n => ∫ y, g y ∂(κn n x)) atTop
      (𝓝 (∫ y, g y ∂(κ x))))
    (G : (α × β) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, G z ∂(πn n ⊗ₘ κn n)) atTop (𝓝 (∫ z, G z ∂(π ⊗ₘ κ))) := by
  let F := fun n x => ∫ y, G (x,y) ∂(κn n x)
  let f := fun x => ∫ y, G (x,y) ∂(κ x)
  have hG : IsBoundedTest (fun z => G z) := boundedContinuous_test G
  have hm (n : ℕ) : Measurable (F n) := (bounded_kernel_test hG (κn n)).1
  have hF (n : ℕ) (x : α) : |F n x| ≤ ‖G‖ := by
    apply norm_integral_bounded
    · exact ⟨hG.1.comp measurable_prodMk_left,‖G‖,norm_nonneg _,fun y => G.norm_coe_le_norm _⟩
    · exact fun y => G.norm_coe_le_norm _
  have ht : ∀ᵐ x ∂π, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    filter_upwards [hκ] with x hx
    let i : C(β, α × β) := ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩
    exact hx (G.compContinuous i)
  have hIn : Tendsto (fun n => ∫ x, F n x ∂π) atTop (𝓝 (∫ x, f x ∂π)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖G‖) (fun n => (hm n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (hF n)) ht
  have hD : Tendsto (fun n => |(∫ x, F n x ∂(πn n)) - ∫ x, F n x ∂π|) atTop (𝓝 0) := by
    have h := hπL.const_mul ‖G‖
    rw [mul_zero] at h
    exact squeeze_zero (fun n => abs_nonneg _) (fun n =>
      bounded_test_change_reference _ _ (hπ n) (hm n) (norm_nonneg _) (hF n)) h
  have hD' : Tendsto (fun n => (∫ x, F n x ∂(πn n)) - ∫ x, F n x ∂π) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hD)
  have hDone := hD'.add hIn
  simp only [sub_add_cancel,zero_add] at hDone
  have hP (n : ℕ) : (∫ z, G z ∂(πn n ⊗ₘ κn n)) = ∫ x, F n x ∂(πn n) :=
    Measure.integral_compProd (bounded_prob_integrable hG _)
  have hLim : (∫ z, G z ∂(π ⊗ₘ κ)) = ∫ x, f x ∂π :=
    Measure.integral_compProd (bounded_prob_integrable hG _)
  simpa only [hP,hLim] using hDone

end KineticRiesz.Impl.LaneH.SlowUltra
