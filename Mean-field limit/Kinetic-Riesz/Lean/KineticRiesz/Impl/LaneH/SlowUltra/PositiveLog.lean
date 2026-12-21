module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositivePacketTarget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open scoped ContDiff
variable {d : ℕ}

theorem radial_sqrt_le (x : Pos d) : Real.sqrt (1+‖x‖^2) ≤ 1+‖x‖ := by
  exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [norm_nonneg x]⟩

/-- The positive packet's exact target has at most linear logarithmic growth,
even when its distribution of velocity shifts is singular. -/
theorem fCirc_log_linear {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hM : 0 ≤ M) (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M)
    (hc : RadialKind true c) (hp : RadialKind true p)
    (hpc : ∀ x, 0 < c x) (hpp : ∀ x, 0 < p x) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, |Real.log (fCirc c p G₀ U z)| ≤ C*(1+‖z‖) := by
  obtain ⟨A,hA⟩ := hc.2.2.2 rfl
  obtain ⟨B,hB⟩ := hp.2.2.2 rfl
  have hAp : 0 < A := pos_of_mul_pos_left (by rw [← hA]; exact hpc 0) (Real.exp_pos _).le
  have hBp : 0 < B := pos_of_mul_pos_left (by rw [← hB]; exact hpp 0) (Real.exp_pos _).le
  have hJp : 0 < A*B := mul_pos hAp hBp
  let μ := (densMeas G₀).map U
  have : IsProbabilityMeasure (densMeas G₀) := isProbabilityMeasure_densMeas hG
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hU).2 ‹_›
  have hb := map_compl_closedBall_eq_zero hGm hU (fun z hz => hUb z (subset_tsupport _ hz))
  have hMb : ∀ᵐ u ∂μ, ‖u‖ ≤ M := by
    filter_upwards [hb] with u hu
    exact mem_closedBall_zero_iff.1 hu
  have hlim (x : Pos d) : p x ≤ B := by
    rw [hB]
    exact mul_le_of_le_one_right hBp.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
  have hint (v : Pos d) : Integrable (fun u => p (v-u)) μ := by
    apply (integrable_const (μ := μ) B).mono ((hp.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    exact ae_of_all _ fun u => by
      change ‖p (v-u)‖ ≤ ‖B‖
      rw [Real.norm_of_nonneg (hpp _).le, Real.norm_of_nonneg hBp.le]
      exact hlim _
  refine ⟨|Real.log (A*B)|+M+3, by positivity, fun z => ?_⟩
  have hx : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hv : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  let S := 1+‖z‖
  let T := 1+‖z‖+M
  have hic : A*Real.exp (-S) ≤ c z.1 := by
    rw [hA]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by dsimp [S]; linarith [radial_sqrt_le z.1])) hAp.le
  have hic' : c z.1 ≤ A := by
    rw [hA]
    exact mul_le_of_le_one_right hAp.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
  have hip : B*Real.exp (-T) ≤ ∫ u, p (z.2-u) ∂μ := calc
    _ = ∫ _u, B*Real.exp (-T) ∂μ := by simp
    _ ≤ _ := integral_mono_ae (integrable_const _) (hint z.2) (by
      filter_upwards [hMb] with u hu
      rw [hB]
      apply mul_le_mul_of_nonneg_left _ hBp.le
      apply Real.exp_le_exp.2
      dsimp [T]
      have hdist := norm_sub_le z.2 u
      linarith [radial_sqrt_le (z.2-u)])
  have hip' : (∫ u, p (z.2-u) ∂μ) ≤ B := calc
    _ ≤ ∫ _u, B ∂μ := integral_mono (hint z.2) (integrable_const _) (fun _ => hlim _)
    _ = _ := by simp
  have hlower : A*B*Real.exp (-(S+T)) ≤ fCirc c p G₀ U z := by
    rw [fCirc_eq hGm hG.1 hU hp.continuous, neg_add, Real.exp_add]
    change _ ≤ c z.1 * ∫ u, p (z.2-u) ∂μ
    calc
      _ = (A*Real.exp (-S))*(B*Real.exp (-T)) := by ring
      _ ≤ _ := mul_le_mul hic hip (by positivity) (hpc _).le
  have hupper : fCirc c p G₀ U z ≤ A*B := by
    rw [fCirc_eq hGm hG.1 hU hp.continuous]
    change c z.1 * (∫ u, p (z.2-u) ∂μ) ≤ _
    exact mul_le_mul hic' hip' ((by positivity : (0:ℝ) ≤ B*Real.exp (-T)).trans hip) hAp.le
  have hpos : 0 < fCirc c p G₀ U z := (mul_pos hJp (Real.exp_pos _)).trans_le hlower
  have hlo := Real.log_le_log (mul_pos hJp (Real.exp_pos (-(S+T)))) hlower
  have hhi := Real.log_le_log hpos hupper
  rw [Real.log_mul hJp.ne' (Real.exp_pos _).ne', Real.log_exp] at hlo
  apply abs_le.mpr
  dsimp [S,T] at hlo
  have habs := abs_nonneg (Real.log (A*B))
  have hmul : 0 ≤ (|Real.log (A*B)|+M+1)*‖z‖ := mul_nonneg (by positivity) (norm_nonneg _)
  constructor
  · linarith [neg_abs_le (Real.log (A*B))]
  · linarith [le_abs_self (Real.log (A*B)), norm_nonneg z]

end KineticRiesz.Impl.LaneH.SlowUltra
