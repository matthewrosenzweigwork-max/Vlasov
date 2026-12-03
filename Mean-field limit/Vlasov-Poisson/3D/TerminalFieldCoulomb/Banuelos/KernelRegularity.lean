import Mathlib
import TerminalFieldCoulomb.Banuelos.EuclideanStrong
import TerminalFieldCoulomb.Banuelos.ConvolutionL2

open MeasureTheory Set Metric Convolution ContinuousLinearMap FourierTransform
open scoped ENNReal

/-!
# Decision-independent kernel facts for Bañuelos Thm 7.2 (analytic wave 7)

* `hL2_of_fourier_bound`: for a real kernel `K ∈ L²` whose `L²` Fourier transform (complexified `K`,
  Mathlib normalisation) is bounded by `A` a.e., the exact `hL2` hypothesis of `weak_one_one_euclid`
  and `strong_p_lt_two_euclid` holds with this `A` (through `l2_multiplier_bound_real`).
* `measurable_of_differentiableAt_off_zero`: a kernel that is differentiable off `0` is measurable.
* `norm_gradient_eq_norm_fderiv`: the operator norm of `fderiv` is the gradient norm.
* the reflected kernel `reflect K x = K (-x)`: measurability, `L²` norm, differentiability off `0`,
  and the gradient bound.
-/

namespace TerminalFieldCoulomb.Banuelos
variable {n : ℕ}

/-- `K ∈ L²` (real) gives the finiteness of the `lintegral` of `‖K‖ₑ²` used by `weak_one_one_euclid`. -/
theorem lintegral_enorm_sq_ne_top_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : α → ℝ} (hK : MemLp K 2 μ) : ∫⁻ t, ‖K t‖ₑ ^ 2 ∂μ ≠ ∞ := by
  rw [lintegral_sq_eq_eLpNorm_sq hK.aestronglyMeasurable]
  exact ENNReal.pow_ne_top hK.eLpNorm_ne_top

/-- Conversely, finiteness of `∫⁻ ‖K‖ₑ²` and measurability give `K ∈ L²`. -/
theorem memLp_two_of_lintegral_enorm_sq_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : α → ℝ} (hKm : AEStronglyMeasurable K μ) (h : ∫⁻ t, ‖K t‖ₑ ^ 2 ∂μ ≠ ∞) : MemLp K 2 μ := by
  rw [memLp_iff, eLpNorm_two_eq_real hKm]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h

/-- **Discharge of `hL2` from a bounded Fourier transform.**  For real `K ∈ L²` whose `L²` Fourier
transform of the complexified kernel has a representative `G` with `‖G‖ ≤ A` a.e., the `L²`
operator bound holds with constant `A`, in exactly the form consumed by `weak_one_one_euclid` and
`strong_p_lt_two_euclid`. -/
theorem hL2_of_fourier_bound {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : MemLp K 2 volume)
    {G : EuclideanSpace ℝ (Fin n) → ℂ}
    (hG : G =ᵐ[volume] ⇑(𝓕 (hK.ofReal.toLp (fun x => (K x : ℂ)) :
      Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 volume) : Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 volume))
    {A : ℝ} (hA : ∀ᵐ ξ, ‖G ξ‖ ≤ A) :
    ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g volume → MemLp g 2 volume →
      eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume ≤ ENNReal.ofReal A * eLpNorm g 2 volume :=
  fun _g hg1 hg2 => l2_multiplier_bound_real hK.aestronglyMeasurable hK.ofReal hg1 hg2 hG hA

/-- The bound `A` of `hL2_of_fourier_bound` is automatically nonnegative. -/
theorem nonneg_of_ae_fourier_bound {G : EuclideanSpace ℝ (Fin n) → ℂ} {A : ℝ}
    (hA : ∀ᵐ ξ, ‖G ξ‖ ≤ A) : 0 ≤ A := by
  obtain ⟨ξ, hξ⟩ := hA.exists
  exact (norm_nonneg _).trans hξ

/-- A kernel differentiable off the origin is measurable (no separate `Measurable K` hypothesis). -/
theorem measurable_of_differentiableAt_off_zero {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X) : Measurable K :=
  measurable_of_continuousOn_compl_singleton 0 fun X hX => (hdiff X hX).continuousAt.continuousWithinAt

/-- More generally, continuity off the origin suffices. -/
theorem measurable_of_continuousAt_off_zero {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ∀ X, X ≠ 0 → ContinuousAt K X) : Measurable K :=
  measurable_of_continuousOn_compl_singleton 0 fun X hX => (hc X hX).continuousWithinAt

/-- The operator norm of the Fréchet derivative equals the norm of the gradient (inner product space). -/
theorem norm_gradient_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : E → ℝ) (X : E) : ‖gradient K X‖ = ‖fderiv ℝ K X‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

/-- The gradient bound in `fderiv` form is the same as in gradient form. -/
theorem fderiv_bound_iff_gradient_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : E → ℝ) (r : E → ℝ) :
    (∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ r X) ↔ (∀ X, X ≠ 0 → ‖gradient K X‖ ≤ r X) := by
  simp only [norm_gradient_eq_norm_fderiv]

/-- The reflected kernel `K̃(x) = K(-x)`. -/
def reflect {E : Type*} [Neg E] (K : E → ℝ) : E → ℝ := fun x => K (-x)

theorem reflect_reflect {E : Type*} [InvolutiveNeg E] (K : E → ℝ) : reflect (reflect K) = K := by
  funext x; simp [reflect]

theorem measurable_reflect {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : Measurable K) :
    Measurable (reflect K) := hK.comp measurable_neg

theorem lintegral_enorm_sq_reflect (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫⁻ t, ‖reflect K t‖ₑ ^ 2 = ∫⁻ t, ‖K t‖ₑ ^ 2 := by
  simp only [reflect]
  exact lintegral_neg_eq_self (fun t => ‖K t‖ₑ ^ 2)

theorem memLp_reflect {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : MemLp K 2 volume) :
    MemLp (reflect K) 2 volume :=
  hK.comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem differentiableAt_reflect {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X) :
    ∀ X, X ≠ 0 → DifferentiableAt ℝ (reflect K) X := fun X hX =>
  (hdiff (-X) (neg_ne_zero.2 hX)).comp X differentiableAt_id.neg

theorem norm_fderiv_reflect {K : EuclideanSpace ℝ (Fin n) → ℝ} (X : EuclideanSpace ℝ (Fin n))
    (h : DifferentiableAt ℝ K (-X)) :
    ‖fderiv ℝ (reflect K) X‖ = ‖fderiv ℝ K (-X)‖ := by
  have : fderiv ℝ (reflect K) X = -fderiv ℝ K (-X) := by
    have := fderiv_comp X (g := K) (f := fun x => -x) h differentiableAt_id.neg
    show fderiv ℝ (K ∘ fun x => -x) X = _
    rw [this, fderiv_fun_neg]
    ext v; simp
  rw [this, norm_neg]

/-- The gradient bound is inherited by the reflected kernel. -/
theorem reflect_grad_bound {K : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ}
    (hdiff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X)
    (hgrad : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹) :
    ∀ X, X ≠ 0 → ‖fderiv ℝ (reflect K) X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹ := fun X hX => by
  rw [norm_fderiv_reflect X (hdiff (-X) (neg_ne_zero.2 hX))]
  simpa using hgrad (-X) (neg_ne_zero.2 hX)

end TerminalFieldCoulomb.Banuelos
