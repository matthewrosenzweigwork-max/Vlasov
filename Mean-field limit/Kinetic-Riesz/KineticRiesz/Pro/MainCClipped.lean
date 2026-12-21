module
public import KineticRiesz.Pro.MainCFixedAJ

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S V : X → ℝ} {l D M' : ℝ}

noncomputable def clipLoss (l v s : ℝ) : ℝ≥0∞ := if l < |s| then ‖v‖ₑ else 0

theorem clipLoss_le (hl : 0 < l) (hD : 0 < D) (v s : ℝ) :
    clipLoss l v s ≤ ENNReal.ofReal D⁻¹ * ‖v‖ₑ^2 +
      ENNReal.ofReal (D / (l/2)) * ENNReal.ofReal (|s|-l/2) := by
  unfold clipLoss
  split
  next h =>
    rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    rcases le_total |v| D with hv|hv
    · refine hv.trans ((le_add_of_nonneg_left (by positivity)).trans' ?_)
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hD.le
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith)))
      rw [le_inv_mul_iff₀ hD,sq]
      exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  · exact zero_le

theorem clipLoss_meas (hS : Measurable S) (hV : Measurable V) :
    Measurable (fun x => clipLoss l (V x) (S x)) :=
  hV.enorm.ite (measurableSet_lt measurable_const hS.abs) measurable_const

theorem clipLoss_integral (hl : 0 < l) (hD : 0 < D)
    (hV : Measurable V) (hM : 0 ≤ M') (h₂ : eLpNorm V 2 μ ≤ ENNReal.ofReal M') (S : X → ℝ) :
    ∫⁻ x, clipLoss l (V x) (S x) ∂μ ≤
      ENNReal.ofReal (D⁻¹ * M'^2) +
      ENNReal.ofReal (D/(l/2)) * ∫⁻ x, ENNReal.ofReal (|S x|-l/2) ∂μ := by
  refine (lintegral_mono fun x => clipLoss_le hl hD (V x) (S x)).trans ?_
  rw [lintegral_add_left (show Measurable (fun x => ENNReal.ofReal D⁻¹ * ‖V x‖ₑ ^ 2)
      from measurable_const.mul (hV.enorm.pow_const 2)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hV.aestronglyMeasurable,
    ENNReal.ofReal_mul (inv_nonneg.mpr hD.le),ENNReal.ofReal_pow hM]
  exact add_le_add (mul_le_mul_right (pow_le_pow_left' h₂ 2) _) le_rfl

theorem polynomial_clip (hl : 0 < l) (hD : 0 < D)
    (hV : Measurable V) (hM : 0 ≤ M') (h₂ : eLpNorm V 2 μ ≤ ENNReal.ofReal M')
    {j : ℕ} (hj : 1 ≤ j) (hS : Measurable S) (hC : 0 ≤ C)
    (hmom : eLpNorm S j μ ≤ ENNReal.ofReal C) :
    ∫⁻ x, clipLoss l (V x) (S x) ∂μ ≤
      ENNReal.ofReal (D⁻¹ * M'^2 + D * (C / (l/2))^j) := by
  have hl' : 0 < l/2 := by positivity
  refine (clipLoss_integral hl hD hV hM h₂ S).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_right (lintegral_mono fun x =>
    ofReal_posPart_le (S x) _ hl' j hj) _)).trans ?_
  rw [lintegral_mul_const _ (hS.enorm.pow_const j),← KineticRiesz.Impl.LemMom.eLpNorm_nat_pow
    _ _ hS.aestronglyMeasurable j hj]
  refine (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' hmom j) _) _)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_pow hC,
    ← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos (pow_pos hl' _),← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 2
  rw [div_pow C (l/2) j,show (l/2)^j = (l/2)^(j-1) * (l/2) by
    rw [← pow_succ, Nat.sub_add_cancel hj]]
  ring

#print axioms polynomial_clip
end KineticRiesz.Pro.MainC
