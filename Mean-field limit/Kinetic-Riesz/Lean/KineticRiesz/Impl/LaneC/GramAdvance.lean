module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Positive-exponential control for a small, centered pair kernel. Only an
UPPER pointwise bound is needed. In particular the kernel may diverge
to minus infinity on approach to the diagonal. The inverse system size
η is fixed for the entire elimination, not updated when particles leave.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {W : X → X → ℝ} {a η : ℝ}

structure Small (μ : Measure X) (W : X → X → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  size : a ≤ 1 / 8
  meas : Measurable (Function.uncurry W)
  symm : ∀ x y, W x y = W y x
  upper : ∀ x y, W x y ≤ a
  avg : ∀ x, ∫ y, W x y ∂μ = 0
  sqInt : ∀ x, Integrable (fun y => W x y ^ 2) μ
  sq : ∀ x, ∫ y, W x y ^ 2 ∂μ ≤ a ^ 2

def gram (μ : Measure X) (W : X → X → ℝ) (x z : X) : ℝ :=
  ∫ y, W x y * W z y ∂μ

def step (μ : Measure X) (W : X → X → ℝ) (η : ℝ) (x z : X) : ℝ :=
  W x z + 4 * η * gram μ W x z

omit [IsProbabilityMeasure μ] in
theorem Small.row (h : Small μ W a) (x : X) : Measurable (W x) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

theorem Small.rowInt (h : Small μ W a) (x : X) : Integrable (W x) μ := by
  refine ((integrable_const (1 : ℝ)).add (h.sqInt x)).mono'
    (h.row x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖W x y‖ ≤ 1 + W x y ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (W x y - 1), sq_nonneg (W x y + 1)]

theorem abs_prod_le (u v : ℝ) : |u * v| ≤ (u ^ 2 + v ^ 2) / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]

omit [IsProbabilityMeasure μ] in
theorem Small.productInt (h : Small μ W a) (x z : X) :
    Integrable (fun y => W x y * W z y) μ := by
  refine (((h.sqInt x).add (h.sqInt z)).div_const 2).mono'
    ((h.row x).mul (h.row z)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  exact abs_prod_le _ _

omit [IsProbabilityMeasure μ] in
theorem Small.gramBound (h : Small μ W a) (x z : X) : |gram μ W x z| ≤ a ^ 2 := by
  unfold gram
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (h.productInt x z).norm
    (((h.sqInt x).add (h.sqInt z)).div_const 2) (fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact abs_prod_le _ _
  · change ∫ y, (W x y ^ 2 + W z y ^ 2) / 2 ∂μ ≤ a ^ 2
    rw [integral_div, integral_add (h.sqInt x) (h.sqInt z)]
    linarith [h.sq x, h.sq z]

theorem Small.gramMeas (h : Small μ W a) : Measurable (Function.uncurry (gram μ W)) := by
  have hm : Measurable (fun p : (X × X) × X => W p.1.1 p.2 * W p.1.2 p.2) :=
    (h.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (h.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem Small.gramAvg (h : Small μ W a) (x : X) :
    ∫ z, gram μ W x z ∂μ = 0 := by
  have hm : Measurable (fun p : X × X => W p.1 p.2 ^ 2) := h.meas.pow_const _
  have hi : Integrable (fun p : X × X => W p.1 p.2 ^ 2) (μ.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨ae_of_all _ h.sqInt, Integrable.of_bound
        (hm.aestronglyMeasurable (μ := μ.prod μ)).norm.integral_prod_right' (a ^ 2) (ae_of_all _ fun z => ?_)⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact h.sq z
  have hp : Integrable (fun p : X × X => W x p.2 * W p.1 p.2) (μ.prod μ) := by
    refine ((((h.sqInt x).comp_snd μ).add hi).div_const 2).mono'
      (((h.row x).comp measurable_snd).mul h.meas).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact abs_prod_le _ _
  unfold gram
  rw [integral_integral_swap (f := fun z y => W x y * W z y) hp]
  have hz (y : X) : (∫ z, W z y ∂μ) = 0 := by
    rw [show (fun z => W z y) = W y by funext z; exact h.symm z y]
    exact h.avg y
  simp only [integral_const_mul, hz, mul_zero, integral_zero]

theorem advance_sq {δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (u v : ℝ) (hv : |v| ≤ δ) :
    a * (u + v) ^ 2 ≤ (a + δ) * (u ^ 2 + a * δ) := by
  have h₁ : u * v ≤ |u| * δ := (le_abs_self _).trans
    ((abs_mul u v).le.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _)))
  have h₂ : v ^ 2 ≤ δ ^ 2 := (sq_abs v).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) hv 2)
  have h₃ := mul_nonneg hδ (sq_nonneg (|u| - a))
  have h₄ := sq_abs u
  have he : δ * |u| ^ 2 = δ * u ^ 2 := by rw [h₄]
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left h₂ ha.le]

theorem Small.advance (h : Small μ W a) (hη : 0 ≤ η) (hle : a + η / 16 ≤ 1 / 8) :
    Small μ (step μ W η) (a + η / 16) := by
  have ha := h.pos
  have hb : a ^ 2 ≤ 1 / 64 := by nlinarith [h.size]
  have hstep : Measurable (Function.uncurry (step μ W η)) :=
    h.meas.add (measurable_const.mul h.gramMeas)
  have hinc (x z : X) : |4 * η * gram μ W x z| ≤ η / 16 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 * η by positivity)]
    exact (mul_le_mul_of_nonneg_left ((h.gramBound x z).trans hb)
      (show 0 ≤ 4 * η by positivity)).trans (by linarith)
  have hs (x z : X) : a * step μ W η x z ^ 2 ≤
      (a + η / 16) * (W x z ^ 2 + a * (η / 16)) :=
    advance_sq ha (by positivity) _ _ (hinc x z)
  have hg (x : X) : Integrable (fun z => (a + η / 16) *
      (W x z ^ 2 + a * (η / 16))) μ :=
    ((h.sqInt x).add (integrable_const _)).const_mul _
  have hi (x : X) : Integrable (fun z => step μ W η x z ^ 2) μ := by
    have hm : Measurable (step μ W η x) := hstep.comp (measurable_const.prodMk measurable_id)
    refine ((hg x).div_const a).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_div_iff₀' ha).2 (hs x z)
  refine ⟨by positivity, hle, hstep, ?_, ?_, ?_, hi, ?_⟩
  · intro x z
    have he : gram μ W x z = gram μ W z x :=
      integral_congr_ae (ae_of_all _ fun y => mul_comm (W x y) (W z y))
    unfold step
    rw [he, h.symm x z]
  · intro x z
    exact add_le_add (h.upper x z) (le_of_abs_le (hinc x z))
  · intro x
    have hrow : Measurable (gram μ W x) := h.gramMeas.comp (measurable_const.prodMk measurable_id)
    have hgi : Integrable (gram μ W x) μ := Integrable.of_bound hrow.aestronglyMeasurable
      (a ^ 2) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h.gramBound x z)
    unfold step
    rw [integral_add (h.rowInt x) (hgi.const_mul _), integral_const_mul, h.avg, h.gramAvg,
        mul_zero, add_zero]
  · intro x
    have H := integral_mono ((hi x).const_mul a) (hg x) (hs x)
    rw [integral_const_mul, integral_const_mul, integral_add (h.sqInt x) (integrable_const _),
      integral_const, probReal_univ, one_smul] at H
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left (h.sq x) (show 0 ≤ a + η / 16 by positivity)]

end KineticRiesz.Impl.LaneC.Elimination

