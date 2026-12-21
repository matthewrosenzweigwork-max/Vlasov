module
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology ContinuousLinearMap
open scoped Convolution ContDiff
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d : ℕ}

theorem derivative_convolution {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : Pos d → Pos d} (hc : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (L : Pos d →L[ℝ] Y →L[ℝ] W) {g : Pos d → Y} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (j : ℕ) :
    ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (f ⋆[L, volume] g) y‖ ≤ C := by
  induction j generalizing Y W with
  | zero =>
    have h := hg.continuous.integrable_of_hasCompactSupport (μ:=volume) hs
    refine ⟨∫ x, ‖L.flip‖ * ‖g x‖ * B, fun y => ?_⟩
    rw [norm_iteratedFDeriv_zero, ← convolution_flip]
    refine norm_integral_le_of_norm_le ((h.norm.const_mul _).mul_const _)
      (Eventually.of_forall fun x => ?_)
    exact (L.flip.le_opNorm₂ (g x) (f (y-x))).trans
      (mul_le_mul_of_nonneg_left (hb _) (by positivity))
  | succ j ih =>
    have he : fderiv ℝ (f ⋆[L, volume] g) =
        (f ⋆[precompR (Pos d) L, volume] (fderiv ℝ g)) := by
      ext1 x
      exact (hs.hasFDerivAt_convolution_right L hc.locallyIntegrable
        (hg.of_le (by simp)) x).fderiv
    simp_rw [← norm_iteratedFDeriv_fderiv,he]
    exact ih _ (hg.fderiv_right (by simp)) (hs.fderiv ℝ)

theorem smooth_uniform {f : Pos d → Pos d} (hf : UniformContinuous f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Pos d → Pos d, ContDiff ℝ ∞ g ∧
      (∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C) ∧ ∀ y, ‖g y - f y‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  let φ : ContDiffBump (0:Pos d) := ⟨δ/2,δ,by positivity,by linarith⟩
  let L : ℝ →L[ℝ] Pos d →L[ℝ] Pos d := lsmul ℝ ℝ
  refine ⟨φ.normed volume ⋆[L, volume] f,
    φ.hasCompactSupport_normed.contDiff_convolution_left L
      (φ.contDiff_normed (n:=⊤)) hf.continuous.locallyIntegrable,?_,fun y => ?_⟩
  · rw [← convolution_flip]
    exact derivative_convolution hf.continuous hb L.flip
      (φ.contDiff_normed (n:=⊤)) φ.hasCompactSupport_normed
  · rw [← dist_eq_norm]
    exact φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
      fun _ hy => (h hy).le
#print axioms smooth_uniform
end KineticRiesz.Pro.Tagged
