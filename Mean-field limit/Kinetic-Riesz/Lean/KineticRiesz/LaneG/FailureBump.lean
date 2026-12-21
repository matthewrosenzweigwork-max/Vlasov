module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# th:failure, node F5a: smooth bump densities

`bumpE a ρ x = expNegInvGlue (ρ² - ‖x - a‖²)`: smooth, nonnegative, positive exactly on the open
ball `B(a,ρ)`, zero outside; normalised versions have integral one. Used for the radial centre and
boost densities, `π`, `ϑ` (on `ℝ`) and the cap density (F5b). Source l.5822-5824, 5841-5853
("smooth densities", "positive in a small ball about zero and vanishing outside").
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The smooth bump on the ball `B(a,ρ)`. -/
@[expose] def bumpE (a : E) (ρ : ℝ) (x : E) : ℝ := expNegInvGlue (ρ ^ 2 - ‖x - a‖ ^ 2)

theorem contDiff_bumpE (a : E) (ρ : ℝ) {n : ℕ∞} : ContDiff ℝ n (bumpE a ρ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).comp
    (contDiff_id.sub contDiff_const)))

omit [InnerProductSpace ℝ E] in
theorem bumpE_nonneg (a : E) (ρ : ℝ) (x : E) : 0 ≤ bumpE a ρ x := expNegInvGlue.nonneg _

omit [InnerProductSpace ℝ E] in
theorem bumpE_pos {a : E} {ρ : ℝ} {x : E} (hx : ‖x - a‖ < ρ) : 0 < bumpE a ρ x :=
  expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg (x - a)])

omit [InnerProductSpace ℝ E] in
theorem bumpE_eq_zero {a : E} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} (hx : ρ ≤ ‖x - a‖) : bumpE a ρ x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

omit [InnerProductSpace ℝ E] in
theorem bumpE_ne_zero_iff {a : E} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} : bumpE a ρ x ≠ 0 ↔ ‖x - a‖ < ρ := by
  constructor
  · intro h; by_contra h'; exact h (bumpE_eq_zero hρ (not_lt.1 h'))
  · intro h; exact (bumpE_pos h).ne'

omit [InnerProductSpace ℝ E] in
theorem support_bumpE_subset {a : E} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Function.support (bumpE a ρ) ⊆ Metric.closedBall a ρ := fun x hx => by
  rw [Metric.mem_closedBall, dist_eq_norm]; exact ((bumpE_ne_zero_iff hρ).1 hx).le

omit [InnerProductSpace ℝ E] in
theorem tsupport_bumpE_subset {a : E} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tsupport (bumpE a ρ) ⊆ Metric.closedBall a ρ :=
  closure_minimal (support_bumpE_subset hρ) Metric.isClosed_closedBall

omit [InnerProductSpace ℝ E] in
theorem bumpE_le (a : E) (ρ : ℝ) (x : E) : bumpE a ρ x ≤ expNegInvGlue (ρ ^ 2) :=
  expNegInvGlue.monotone (by nlinarith [norm_nonneg (x - a)])

variable [FiniteDimensional ℝ E]

theorem hasCompactSupport_bumpE (a : E) {ρ : ℝ} (hρ : 0 ≤ ρ) : HasCompactSupport (bumpE a ρ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a ρ) (support_bumpE_subset hρ)

variable [MeasurableSpace E] [BorelSpace E]

theorem integral_bumpE_pos (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (a : E) {ρ : ℝ} (hρ : 0 < ρ) : 0 < ∫ x, bumpE a ρ x ∂μ :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := a)
    (contDiff_bumpE a ρ (n := 0)).continuous (hasCompactSupport_bumpE a hρ.le)
    (fun x => bumpE_nonneg a ρ x) (bumpE_pos (by simpa using hρ)).ne'

/-- Normalised bump: a probability density for `μ`. -/
@[expose] def nbumpE (μ : Measure E) (a : E) (ρ : ℝ) (x : E) : ℝ :=
  (∫ y, bumpE a ρ y ∂μ)⁻¹ * bumpE a ρ x

theorem integral_nbumpE (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (a : E) {ρ : ℝ} (hρ : 0 < ρ) : ∫ x, nbumpE μ a ρ x ∂μ = 1 := by
  simp only [nbumpE]
  rw [integral_const_mul, inv_mul_cancel₀ (integral_bumpE_pos μ a hρ).ne']

theorem nbumpE_nonneg (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (a : E) {ρ : ℝ} (hρ : 0 < ρ) (x : E) : 0 ≤ nbumpE μ a ρ x :=
  mul_nonneg (inv_nonneg.2 (integral_bumpE_pos μ a hρ).le) (bumpE_nonneg a ρ x)

theorem nbumpE_ne_zero_iff (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (a : E) {ρ : ℝ} (hρ : 0 < ρ) {x : E} : nbumpE μ a ρ x ≠ 0 ↔ ‖x - a‖ < ρ := by
  simp only [nbumpE, ne_eq, mul_eq_zero, inv_eq_zero, (integral_bumpE_pos μ a hρ).ne', false_or]
  exact bumpE_ne_zero_iff hρ.le

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem contDiff_nbumpE (μ : Measure E) (a : E) (ρ : ℝ) {n : ℕ∞} : ContDiff ℝ n (nbumpE μ a ρ) :=
  contDiff_const.mul (contDiff_bumpE a ρ)

omit [BorelSpace E] in
theorem hasCompactSupport_nbumpE (μ : Measure E) (a : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasCompactSupport (nbumpE μ a ρ) :=
  (hasCompactSupport_bumpE a hρ).mul_left

end KineticRiesz.Impl.LaneG.Failure
