module
public import KineticRiesz.Impl.LaneM.Grad.ZfixResample
public import KineticRiesz.Impl.LemMom
public import KineticRiesz.Pro.MainCUstatL1

/-! Weighted deletion, lines 3013–3029. All resampling is on the full product,
including the case of retaining the two fixed sources in the shifts. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
variable {L : ℝ}

def clipCostAt (L : ℝ) (S V : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if L < |S| then |V| else 0)

lemma clipCostAt_eq (L S V : ℝ) :
    clipCostAt L S V = ‖V‖ₑ * (if L < |S| then 1 else 0) := by
  unfold clipCostAt
  split <;> simp [Real.enorm_eq_ofReal_abs]

lemma clip_factor (hL : 0 < L) (x y : ℝ) :
    (if L < |x| then (1:ℝ≥0∞) else 0) ≤
      (if L/2 < |y| then 1 else 0) + ENNReal.ofReal (2/L)*‖x-y‖ₑ := by
  split_ifs with hx hy hy
  · exact le_add_right le_rfl
  · rw [zero_add,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.one_le_ofReal.mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith [abs_sub_abs_le_abs_sub x y]
  · exact bot_le
  · exact bot_le

lemma clip_factor_sq (hL : 0 < L) (y : ℝ) :
    (if L/2 < |y| then (1:ℝ≥0∞) else 0) ≤
      (ENNReal.ofReal (2/L))^2*‖y‖ₑ^2 := by
  rw [← mul_pow]
  split_ifs with h
  · refine one_le_pow₀ ?_
    rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.one_le_ofReal.mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith
  · exact bot_le

lemma deleted_indicator (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (del : Finset (Fin N)) (w F : Config d N → ℝ≥0∞)
    (hw : Measurable w) (hF : Measurable F)
    (hs : ∀ x y, w (zdMap del x y) = w x) {B : ℝ≥0∞}
    (hb : ∀ x, (∫⁻ y, F (zdMap del x y) ∂Measure.pi fun _ => μ) ≤ B) :
    ∫⁻ x, w x * F x ∂Measure.pi (fun _ => μ) ≤ (∫⁻ x, w x ∂Measure.pi fun _ => μ)*B := by
  let P : Measure (Config d N) := Measure.pi (fun _ => μ)
  have hm : MeasurePreserving (fun p : Config d N × Config d N => zdMap del p.1 p.2)
      (P.prod P) P := by
    have he : (fun p : Config d N × Config d N => zdMap del p.1 p.2) =
        (fun p : Config d N × Config d N => resample del p.1 p.2) ∘ Prod.swap := by
      funext p i
      simp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap]
      by_cases hi : i ∈ del
      · rw [zdMap_of_mem hi,resample_of_mem _ _ hi]
      · rw [zdMap_of_notMem hi,resample_of_not_mem _ _ hi]
    rw [he]
    exact (measurePreserving_resample (fun _ : Fin N => μ) del).comp
        (Measure.measurePreserving_swap (μ := P) (ν := P))
  rw [← hm.lintegral_comp (show Measurable (fun x => w x * F x) from hw.mul hF),lintegral_prod _ (show Measurable (fun p : Config d N × Config d N => w (zdMap del p.1 p.2) * F (zdMap del p.1 p.2)) from (hw.mul hF).comp hm.measurable).aemeasurable,
    ← lintegral_mul_const _ hw]
  refine lintegral_mono fun x => ?_
  simp only [hs]
  rw [lintegral_const_mul _ (show Measurable (fun y => F (zdMap del x y)) from hF.comp (measurable_zdMap del x))]
  exact mul_le_mul_right (hb x) _

lemma weighted_delete (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (del : Finset (Fin N)) (w : Config d N → ℝ≥0∞) (S R : Config d N → ℝ)
    (hw : Measurable w) (hR : Measurable R)
    (hs : ∀ x y, w (zdMap del x y) = w x) (hL : 0 < L) {B : ℝ≥0∞}
    (hb : ∀ x, eLpNorm (fun y => R (zdMap del x y)) 2 (Measure.pi fun _ => μ) ≤ B) :
    ∫⁻ x, w x * (if L < |S x| then 1 else 0) ∂Measure.pi (fun _ => μ) ≤
      (∫⁻ x, w x ∂Measure.pi fun _ => μ) * ((ENNReal.ofReal (2/L))^2 * B^2) +
      ENNReal.ofReal (2/L) * ∫⁻ x, w x * ‖S x-R x‖ₑ ∂Measure.pi (fun _ => μ) := by
  let F := fun x => (if L/2 < |R x| then (1:ℝ≥0∞) else 0)
  have hF : Measurable F := Measurable.ite (measurableSet_lt measurable_const hR.abs)
    measurable_const measurable_const
  have hfb (x) : (∫⁻ y, F (zdMap del x y) ∂Measure.pi (fun _ => μ)) ≤
      (ENNReal.ofReal (2/L))^2 * B^2 := by
    refine (lintegral_mono fun y => clip_factor_sq hL (R (zdMap del x y))).trans ?_
    have hr : Measurable (fun y => R (zdMap del x y)) := hR.comp (measurable_zdMap del x)
    rw [lintegral_const_mul' _ _ (by finiteness),
      Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hr.aestronglyMeasurable]
    exact mul_le_mul_right (pow_le_pow_left₀ bot_le (hb x) 2) _
  refine le_trans ?_ (add_le_add (deleted_indicator μ del w F hw hF hs hfb) le_rfl)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left (show Measurable (fun x => w x * F x) from hw.mul hF)]
  refine lintegral_mono fun x => ?_
  refine (mul_le_mul_right (clip_factor hL (S x) (R x)) (w x)).trans ?_
  rw [mul_add,mul_left_comm (w x) (ENNReal.ofReal (2/L))]

end KineticRiesz.Pro.MainC
