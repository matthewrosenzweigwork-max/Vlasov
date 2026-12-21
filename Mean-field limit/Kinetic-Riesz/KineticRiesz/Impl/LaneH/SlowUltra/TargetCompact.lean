module

public import KineticRiesz.Impl.LaneH.GavgEnergy
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal

variable {d : ℕ}

def avgShift (μ : Measure (Pos d)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Pos d → F) (v : Pos d) : F :=
  ∫ u, p (v - u) ∂μ

theorem avgShift_hasFDeriv (μ : Measure (Pos d)) [IsFiniteMeasure μ]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : Pos d → F} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) (x : Pos d) :
    HasFDerivAt (avgShift μ p) (avgShift μ (fderiv ℝ p) x) x := by
  have hp' : Continuous (fderiv ℝ p) := hp.continuous_fderiv (by simp)
  obtain ⟨B₀,hB₀⟩ := hp.continuous.bounded_above_of_compact_support hc
  obtain ⟨B₁,hB₁⟩ := hp'.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  have hInt : ∀ x : Pos d, Integrable (fun u => p (x - u)) μ := by
    intro x
    exact (integrable_const B₀).mono' (hp.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ (fun u => hB₀ (x-u)))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := univ)
    (F := fun x u => p (x - u)) (F' := fun x u => fderiv ℝ p (x-u)) (bound := fun _ => B₁)
    (by simp) (Eventually.of_forall (fun x => (hInt x).1)) (hInt x)
    (hp'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ (fun u x _ => hB₁ (x-u))) (integrable_const B₁) (ae_of_all _ (fun u x _ => ?_))
  have h := ((hp.differentiable (by simp) (x-u)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const u))
  rwa [ContinuousLinearMap.comp_id] at h

theorem avgShift_contDiff_nat (μ : Measure (Pos d)) [IsFiniteMeasure μ] (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {p : Pos d → F}, ContDiff ℝ ∞ p → HasCompactSupport p → ContDiff ℝ k (avgShift μ p) := by
  induction k with
  | zero =>
    intro F _ _ _ p hp hc
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 (fun x => (avgShift_hasFDeriv μ hp hc x).continuousAt)
  | succ k ih =>
    intro F _ _ _ p hp hc
    exact (contDiff_succ_iff_hasFDerivAt (n := k)).2
      ⟨_,ih (hp.fderiv_right (by simp)) (hc.fderiv (𝕜 := ℝ)),avgShift_hasFDeriv μ hp hc⟩

theorem avgShift_contDiff (μ : Measure (Pos d)) [IsFiniteMeasure μ]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : Pos d → F} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    ContDiff ℝ ∞ (avgShift μ p) :=
  contDiff_infty.2 fun n => avgShift_contDiff_nat μ n hp hc

/-- The exact compact target is a smooth compact probability law.
Only the original packet's bounded incoming velocities are needed. -/
theorem fCirc_compact {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M)
    (hc : IsProbDens c) (hp : IsProbDens p)
    (hcs : ContDiff ℝ ∞ c) (hps : ContDiff ℝ ∞ p)
    (hcsp : ∀ x, 1 ≤ ‖x‖ → c x = 0) (hpsp : ∀ x, 1 ≤ ‖x‖ → p x = 0) :
    IsProbDensity (fCirc c p G₀ U) ∧ ContDiff ℝ ∞ (fCirc c p G₀ U) ∧
      HasCompactSupport (fCirc c p G₀ U) := by
  let μ := (densMeas G₀).map U
  have : IsProbabilityMeasure (densMeas G₀) := isProbabilityMeasure_densMeas hG
  have : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hpK : HasCompactSupport p := by
    refine (isCompact_closedBall (0 : Pos d) 1).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h
    exact hx (hpsp x (by rw [mem_closedBall_zero_iff] at h; linarith))
  have he : fCirc c p G₀ U = fun z => c z.1 * avgShift μ p z.2 := funext (fCirc_eq hGm hG.1 hU hps.continuous)
  refine ⟨isProbDensity_fCirc hGm hG.1 hU hc hp hps.continuous,?_,?_⟩
  · rw [he]
    exact (hcs.comp contDiff_fst).mul ((avgShift_contDiff μ hps hpK).comp contDiff_snd)
  · have hb := map_compl_closedBall_eq_zero hGm hU (fun z hz => hUb z (subset_tsupport _ hz))
    have ha : ∀ᵐ u ∂μ, u ∈ Metric.closedBall 0 M := hb
    change IsCompact (tsupport (fCirc c p G₀ U))
    have hK := (isCompact_closedBall (0 : Pos d) 1).prod (isCompact_closedBall (0 : Pos d) (1+M))
    refine hK.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall))
    intro z hz
    have hx : z.1 ∈ Metric.closedBall (0 : Pos d) 1 := by
      by_contra hn
      have heq := hcsp z.1 (by rw [mem_closedBall_zero_iff] at hn; linarith)
      exact hz (by simp only [he,heq,zero_mul])
    refine ⟨hx,?_⟩
    by_contra hn
    rw [mem_closedBall_zero_iff] at hn
    have hu : (∫ u, p (z.2-u) ∂μ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ha] with u hu
      rw [mem_closedBall_zero_iff] at hu
      have hr := norm_add_le (z.2 - u) u
      rw [sub_add_cancel] at hr
      exact hpsp _ (by linarith)
    exact hz (by simp only [he,avgShift,hu,mul_zero])

end KineticRiesz.Impl.LaneH.SlowUltra
