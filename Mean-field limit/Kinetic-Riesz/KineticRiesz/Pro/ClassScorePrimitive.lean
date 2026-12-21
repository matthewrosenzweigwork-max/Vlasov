module

public import KineticRiesz.Impl.LaneF.ScoreBounds
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

def scoreWeight (c L : ℝ) (χ : ℝ → ℝ) (u : ℝ) :=
  c * expNegInvGlue u * χ (L*u) * (u^2)⁻¹

def scorePrimitive (c L : ℝ) (χ : ℝ → ℝ) (r : ℝ) :=
  ∫ u in (0 : ℝ)..r, scoreWeight c L χ u

theorem scoreWeight_cont (c L : ℝ) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) :
    Continuous (scoreWeight c L χ) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases hu : u = 0
  · subst u
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have h1 : Continuous (fun r : ℝ => L*r) := by fun_prop
    filter_upwards [h1.continuousAt.eventually (gt_mem_nhds
      (by norm_num : L*(0:ℝ) < 1/2))] with r hr
    simp [scoreWeight, hχ0 _ hr.le]
  · exact ((continuous_const.mul (show ContDiff ℝ ((1:ℕ∞) : WithTop ℕ∞) expNegInvGlue from expNegInvGlue.contDiff).continuous).mul
      (hχ.comp (continuous_const.mul continuous_id))).continuousAt.mul
        ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hu))

theorem scorePrimitive_zero {c L r : ℝ} {χ : ℝ → ℝ} (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hL : 0 ≤ L) (hr : L*r ≤ 1/2) : scorePrimitive c L χ r = 0 := by
  unfold scorePrimitive
  have hz : ∀ u ∈ uIcc 0 r, scoreWeight c L χ u = 0 := by
    intro u hu
    have hmax : L * max 0 r ≤ 1/2 := by
      rw [mul_max_of_nonneg _ _ hL, mul_zero]
      exact max_le (by norm_num) hr
    have hi := (mul_le_mul_of_nonneg_left hu.2 hL).trans hmax
    simp [scoreWeight, hχ0 _ hi]
  rw [intervalIntegral.integral_congr hz]
  simp

/-- Derivative in each velocity fibre. At a zero of the bump the primitive
is locally constant, so no derivative of the back-transport is used there. -/
theorem scorePrimitive_diff {c L : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hL : 0 ≤ L)
    {g : Pos d → ℝ} (hg : Continuous g) (hd : ∀ v, 0 < g v → DifferentiableAt ℝ g v)
    (v : Pos d) :
    HasFDerivAt (fun v => scorePrimitive c L χ (g v)) (scoreWeight c L χ (g v) • fderiv ℝ g v) v := by
  by_cases hv : 0 < g v
  · have hw := scoreWeight_cont c L hχ hχ0
    have hder : HasDerivAt (scorePrimitive c L χ) (scoreWeight c L χ (g v)) (g v) :=
      intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
        (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
    exact hder.comp_hasFDerivAt v (hd v hv).hasFDerivAt
  · have hcut := (mul_nonpos_of_nonneg_of_nonpos hL (not_lt.mp hv)).trans_lt
      (by norm_num : (0 : ℝ) < 1/2)
    have hsame : (fun v => scorePrimitive c L χ (g v)) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [(hg.const_mul L).continuousAt.eventually (gt_mem_nhds hcut)] with u hu
      exact scorePrimitive_zero hχ0 hL hu.le
    have hz : scoreWeight c L χ (g v) = 0 := by simp [scoreWeight, hχ0 _ hcut.le]
    rw [hz, zero_smul]
    exact (hasFDerivAt_const (0:ℝ) v).congr_of_eventuallyEq hsame

end KineticRiesz.Pro.Class
