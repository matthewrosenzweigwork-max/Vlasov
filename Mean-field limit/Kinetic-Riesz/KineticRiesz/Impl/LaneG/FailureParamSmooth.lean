module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# th:failure, F20 (d = 1): smoothness of a convolution of a smooth bounded function with a weighted pushforward (lane G)

For `ψ : E → G` smooth with all derivatives bounded, an integrable weight `w` and a strongly measurable `u`,
`v ↦ ∫ w y • ψ (v - u y) dμ(y)` is `C^n` for every `n` (induction on `n` through `hasFDerivAt_integral_of_dominated_of_fderiv_le`;
the derivative is the same kind of integral with `ψ` replaced by `fderiv ψ`). This is the smoothness of
`P ↦ law(P + U₋)` for a smooth compactly supported density of `P` and an arbitrary (not necessarily absolutely continuous)
law of `U₋`; consumer: `failF δ s` is `C^∞` for `d = 1` (`FailureTripleCc`).

Unconditional; Mathlib only. Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.ParamSmooth

open MeasureTheory Set Filter Topology

theorem contDiff_integral_smul_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {w : Y → ℝ} (hw : Integrable w μ)
    {u : Y → E} (hu : AEStronglyMeasurable u μ) (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {ψ : E → G},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → (∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ C) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun v => ∫ y, w y • ψ (v - u y) ∂μ) := by
  induction n with
  | zero =>
    intro G _ _ _ ψ hψ hb
    obtain ⟨C, hC⟩ := hb 0
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_of_dominated (bound := fun y => ‖w y‖ * C) (fun v => ?_) (fun v => ?_) ?_ ?_
    · exact hw.aestronglyMeasurable.smul
        (hψ.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hu))
    · refine Eventually.of_forall fun y => ?_
      rw [norm_smul]
      have := hC (v - u y)
      rw [norm_iteratedFDeriv_zero] at this
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    · exact hw.norm.mul_const C
    · exact Eventually.of_forall fun y =>
        continuous_const.smul (hψ.continuous.comp (continuous_id.sub continuous_const))
  | succ n ih =>
    intro G _ _ _ ψ hψ hb
    obtain ⟨C1, hC1⟩ := hb 1
    have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
    have hψ1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right le_rfl
    have hder : ∀ z, ‖fderiv ℝ ψ z‖ ≤ C1 := fun z => by
      have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := ψ) (x := z) (n := 0)
      rw [norm_iteratedFDeriv_zero] at h
      rw [h]
      exact hC1 z
    have hdiff : ∀ v, HasFDerivAt (fun v => ∫ y, w y • ψ (v - u y) ∂μ)
        (∫ y, w y • fderiv ℝ ψ (v - u y) ∂μ) v := by
      intro v
      have hmeas : ∀ (v : E), AEStronglyMeasurable (fun y => w y • ψ (v - u y)) μ := fun v =>
        hw.aestronglyMeasurable.smul
          (hψ.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hu))
      have hmeas' : ∀ (v : E), AEStronglyMeasurable (fun y => w y • fderiv ℝ ψ (v - u y)) μ := fun v =>
        hw.aestronglyMeasurable.smul
          (hψ1.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hu))
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun v y => w y • ψ (v - u y))
        (F' := fun v y => w y • fderiv ℝ ψ (v - u y)) (bound := fun y => ‖w y‖ * C1)
        (s := univ) Filter.univ_mem (Eventually.of_forall fun x => hmeas x) ?_ ?_ ?_ ?_ ?_
      · have hbd : ∃ C, ∀ x, ‖ψ x‖ ≤ C := by
          obtain ⟨C0, hC0⟩ := hb 0
          exact ⟨C0, fun x => by simpa [norm_iteratedFDeriv_zero] using hC0 x⟩
        obtain ⟨C0, hC0⟩ := hbd
        refine Integrable.mono' (hw.norm.mul_const C0) (hmeas v) (Eventually.of_forall fun y => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hC0 _) (norm_nonneg _)
      · exact hmeas' v
      · exact Eventually.of_forall fun y x _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hder _) (norm_nonneg _)
      · exact hw.norm.mul_const C1
      · refine Eventually.of_forall fun y x _ => ?_
        have h1 : HasFDerivAt (fun v : E => v - u y) (ContinuousLinearMap.id ℝ E) x :=
          (hasFDerivAt_id x).sub_const (u y)
        have h2 := ((hψd (x - u y)).hasFDerivAt.comp x h1).const_smul (w y)
        exact h2
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun v => (hdiff v).differentiableAt, by simp, ?_⟩
    have hfd : fderiv ℝ (fun v => ∫ y, w y • ψ (v - u y) ∂μ) =
        fun v => ∫ y, w y • fderiv ℝ ψ (v - u y) ∂μ := funext fun v => (hdiff v).fderiv
    rw [hfd]
    refine ih hψ1 fun j => ?_
    obtain ⟨C, hC⟩ := hb (j + 1)
    exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

end KineticRiesz.Impl.LaneG.ParamSmooth
