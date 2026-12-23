module

public import KineticRiesz.Impl.LaneI.X7gIC3Aux
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# X7g IC.3a, integrability layer (source l.8935-8968)

Integrability of the Serre-stress integrand on the three product spaces needed by the Fubini steps of
`serreStress_props`: fixed `x` on `(0,1] x R^d` (variables `(u,y)`), all `(x,u,y)`, and the two-variable
version `(x,y)`.  The kernel is any measurable `a` with `|a y| <= |y|^(-alpha)`, `alpha < d`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Fub

open MeasureTheory Set Metric KineticRiesz.Impl.LaneI.X7gIC3Aux

variable {d : ℕ}

/-- The measure `du` on `(0,1]`. -/
noncomputable abbrev UI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

theorem integrableOn_ball_rpow (hd : 1 ≤ d) {α : ℝ} (hα : α < d) (r : ℝ) :
    IntegrableOn (fun y : Pos d => ‖y‖ ^ (-α)) (ball (0 : Pos d) r) := by
  have hfin : Module.finrank ℝ (Pos d) = d := by simp
  refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure (Pos d)))
    (f := fun y : Pos d => ‖y‖ ^ (-α)) (C := 1) (α := α) (r := r)
    (by rw [hfin]; exact hd) (by rw [hfin]; exact hα) ?_ ?_
  · refine Filter.Eventually.of_forall (fun y => ?_)
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

/-- The majorant `|y|^(-alpha) 1_{|y| <= 2R}`. -/
noncomputable def hker (α R : ℝ) (y : Pos d) : ℝ :=
  (closedBall (0 : Pos d) (2 * R)).indicator (fun y : Pos d => ‖y‖ ^ (-α)) y

theorem hker_nonneg (α R : ℝ) (y : Pos d) : 0 ≤ hker α R y := by
  unfold hker
  exact Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) y

theorem measurable_hker (α R : ℝ) : Measurable (hker (d := d) α R) :=
  (measurable_norm.pow_const _).indicator measurableSet_closedBall

theorem integrable_hker (hd : 1 ≤ d) {α : ℝ} (hα : α < d) (R : ℝ) : Integrable (hker (d := d) α R) := by
  unfold hker
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact (integrableOn_ball_rpow hd hα (2 * R + 1)).mono_set
    (closedBall_subset_ball (by linarith))

theorem hker_eq {α R : ℝ} {y : Pos d} (hy : ‖y‖ ≤ 2 * R) : hker α R y = ‖y‖ ^ (-α) := by
  unfold hker
  exact Set.indicator_of_mem (by simpa using hy) _

theorem ae_u_mem {β : Type*} [MeasurableSpace β] (μ : Measure β) [SFinite μ] :
    ∀ᵐ p ∂(UI.prod μ), p.1 ∈ Ioc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

/-- Fixed `x`: the stress integrand is integrable on `(0,1] x R^d` (variables `(u,y)`). -/
theorem integrable_fixed (hd : 1 ≤ d) {α : ℝ} (hα : α < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) {a : Pos d → ℝ} (ha : Measurable a)
    (hab : ∀ y, |a y| ≤ ‖y‖ ^ (-α)) (x : Pos d) :
    Integrable (fun q : ℝ × Pos d =>
      a q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))) (UI.prod volume) := by
  obtain ⟨R, hR0, hR⟩ := support_radius hρc
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hρc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hg : Integrable (fun q : ℝ × Pos d => (M * M) * (1 * hker α R q.2)) (UI.prod volume) :=
    (((integrable_const (1 : ℝ)).mul_prod (integrable_hker hd hα R))).const_mul (M * M)
  refine Integrable.mono' hg ?_ ?_
  · have h1 : Continuous fun q : ℝ × Pos d => ρ (x + (1 - q.1) • q.2) :=
      hρ.comp (continuous_const.add ((continuous_const.sub continuous_fst).smul continuous_snd))
    have h2 : Continuous fun q : ℝ × Pos d => ρ (x - q.1 • q.2) :=
      hρ.comp (continuous_const.sub (continuous_fst.smul continuous_snd))
    exact ((ha.comp measurable_snd).mul (h1.measurable.mul h2.measurable)).aestronglyMeasurable
  · filter_upwards [ae_u_mem (volume : Measure (Pos d))] with q hq
    have hu : q.1 ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hq
    by_cases h0 : ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2) = 0
    · rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hM0) (by rw [one_mul]; exact hker_nonneg _ _ _)
    · have hy := segment_bound hR hu h0
      rw [hker_eq hy, one_mul, Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := (hM (x + (1 - q.1) • q.2))
      have h2 := (hM (x - q.1 • q.2))
      rw [Real.norm_eq_abs] at h1 h2
      calc |a q.2| * (|ρ (x + (1 - q.1) • q.2)| * |ρ (x - q.1 • q.2)|)
          ≤ ‖q.2‖ ^ (-α) * (M * M) :=
            mul_le_mul (hab _) (mul_le_mul h1 h2 (abs_nonneg _) hM0) (by positivity)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = M * M * ‖q.2‖ ^ (-α) := by ring

/-- All `(x,u,y)`: the stress integrand is integrable on `R^d x ((0,1] x R^d)`. -/
theorem integrable_triple (hd : 1 ≤ d) {α : ℝ} (hα : α < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) {a : Pos d → ℝ} (ha : Measurable a)
    (hab : ∀ y, |a y| ≤ ‖y‖ ^ (-α)) :
    Integrable (fun p : Pos d × (ℝ × Pos d) =>
      a p.2.2 * (ρ (p.1 + (1 - p.2.1) • p.2.2) * ρ (p.1 - p.2.1 • p.2.2)))
      (volume.prod (UI.prod volume)) := by
  obtain ⟨R, hR0, hR⟩ := support_radius hρc
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hρc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport hρc
  have h1 : Continuous fun p : Pos d × (ℝ × Pos d) => ρ (p.1 + (1 - p.2.1) • p.2.2) :=
    hρ.comp (continuous_fst.add ((continuous_const.sub (continuous_fst.comp continuous_snd)).smul
      (continuous_snd.comp continuous_snd)))
  have h2 : Continuous fun p : Pos d × (ℝ × Pos d) => ρ (p.1 - p.2.1 • p.2.2) :=
    hρ.comp (continuous_fst.sub ((continuous_fst.comp continuous_snd).smul
      (continuous_snd.comp continuous_snd)))
  have hmeasG : AEStronglyMeasurable (fun p : Pos d × (ℝ × Pos d) =>
      a p.2.2 * (ρ (p.1 + (1 - p.2.1) • p.2.2) * ρ (p.1 - p.2.1 • p.2.2)))
      (volume.prod (UI.prod volume)) :=
    ((ha.comp (measurable_snd.comp measurable_snd)).mul
      (h1.measurable.mul h2.measurable)).aestronglyMeasurable
  have hmeasH : Measurable (fun p : Pos d × (ℝ × Pos d) =>
      M * (hker α R p.2.2 * |ρ (p.1 - p.2.1 • p.2.2)|)) :=
    measurable_const.mul (((measurable_hker α R).comp (measurable_snd.comp measurable_snd)).mul
      (continuous_abs.comp h2).measurable)
  have hH : Integrable (fun p : Pos d × (ℝ × Pos d) =>
      M * (hker α R p.2.2 * |ρ (p.1 - p.2.1 • p.2.2)|)) (volume.prod (UI.prod volume)) := by
    rw [integrable_prod_iff' hmeasH.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun q => ?_), ?_⟩
    · have : Integrable (fun x : Pos d => |ρ (x - q.1 • q.2)|) :=
        (hρi.comp_sub_right (q.1 • q.2)).abs
      exact (this.const_mul (hker α R q.2)).const_mul M
    · have key : ∀ q : ℝ × Pos d, ∫ x : Pos d, ‖M * (hker α R q.2 * |ρ (x - q.1 • q.2)|)‖ =
          M * hker α R q.2 * ∫ x : Pos d, |ρ x| := by
        intro q
        have e1 : ∀ x : Pos d, ‖M * (hker α R q.2 * |ρ (x - q.1 • q.2)|)‖ =
            (M * hker α R q.2) * |ρ (x - q.1 • q.2)| := by
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM0 (mul_nonneg (hker_nonneg _ _ _)
            (abs_nonneg _))), ← mul_assoc]
        simp_rw [e1]
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun x : Pos d => |ρ x|) (q.1 • q.2)
      simp_rw [key]
      exact ((((integrable_const (1 : ℝ)).mul_prod (integrable_hker hd hα R)).const_mul M).mul_const
        (∫ x : Pos d, |ρ x|)).congr (Filter.Eventually.of_forall (fun q => by simp [mul_assoc]))
  refine Integrable.mono' hH hmeasG ?_
  have hae : ∀ᵐ p ∂(volume.prod (UI.prod volume) : Measure (Pos d × (ℝ × Pos d))),
      p.2.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_u_mem (volume : Measure (Pos d)))
  filter_upwards [hae] with p hq
  have hu : p.2.1 ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hq
  by_cases h0 : ρ (p.1 + (1 - p.2.1) • p.2.2) * ρ (p.1 - p.2.1 • p.2.2) = 0
  · rw [h0, mul_zero, norm_zero]
    exact mul_nonneg hM0 (mul_nonneg (hker_nonneg _ _ _) (abs_nonneg _))
  · have hy := segment_bound hR hu h0
    rw [hker_eq hy, Real.norm_eq_abs, abs_mul, abs_mul]
    have h1' := hM (p.1 + (1 - p.2.1) • p.2.2)
    rw [Real.norm_eq_abs] at h1'
    calc |a p.2.2| * (|ρ (p.1 + (1 - p.2.1) • p.2.2)| * |ρ (p.1 - p.2.1 • p.2.2)|)
        ≤ ‖p.2.2‖ ^ (-α) * (M * |ρ (p.1 - p.2.1 • p.2.2)|) :=
          mul_le_mul (hab _) (mul_le_mul_of_nonneg_right h1' (abs_nonneg _))
            (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = M * (‖p.2.2‖ ^ (-α) * |ρ (p.1 - p.2.1 • p.2.2)|) := by ring

/-- Two-variable version: `(x,y) |-> a(y) rho1(x + e y) w(x)` is integrable when `rho1`, `w` are
continuous with compact support and `|e| = 1`. -/
theorem integrable_pair (hd : 1 ≤ d) {α : ℝ} (hα : α < d) {ρ w : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hw : Continuous w) (hwc : HasCompactSupport w) {e : ℝ}
    (he : |e| = 1) {a : Pos d → ℝ} (ha : Measurable a) (hab : ∀ y, |a y| ≤ ‖y‖ ^ (-α)) :
    Integrable (fun p : Pos d × Pos d => a p.2 * (ρ (p.1 + e • p.2) * w p.1))
      (volume.prod volume) := by
  obtain ⟨R, hR0, hR⟩ := support_radius hρc
  obtain ⟨R', hR0', hR'⟩ := support_radius hwc
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hρc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have hg : Integrable (fun p : Pos d × Pos d => M * (|w p.1| * hker α (R + R') p.2))
      (volume.prod volume) :=
    (hwi.abs.mul_prod (integrable_hker hd hα (R + R'))).const_mul M
  have h1 : Continuous fun p : Pos d × Pos d => ρ (p.1 + e • p.2) :=
    hρ.comp (continuous_fst.add (continuous_snd.const_smul e))
  refine Integrable.mono' hg ?_ (Filter.Eventually.of_forall (fun p => ?_))
  · exact ((ha.comp measurable_snd).mul (h1.measurable.mul
      (hw.measurable.comp measurable_fst))).aestronglyMeasurable
  · by_cases h0 : ρ (p.1 + e • p.2) * w p.1 = 0
    · rw [h0, mul_zero, norm_zero]
      exact mul_nonneg hM0 (mul_nonneg (abs_nonneg _) (hker_nonneg _ _ _))
    · have hρ1 : ρ (p.1 + e • p.2) ≠ 0 := left_ne_zero_of_mul h0
      have hw1 : w p.1 ≠ 0 := right_ne_zero_of_mul h0
      have hyR : ‖p.2‖ ≤ 2 * (R + R') := by
        have hx := hR' _ hw1
        have hz := hR _ hρ1
        have hey : ‖e • p.2‖ = ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs, he, one_mul]
        have : ‖e • p.2‖ ≤ ‖p.1 + e • p.2‖ + ‖p.1‖ := by
          calc ‖e • p.2‖ = ‖(p.1 + e • p.2) - p.1‖ := by rw [add_sub_cancel_left]
            _ ≤ ‖p.1 + e • p.2‖ + ‖p.1‖ := norm_sub_le _ _
        linarith
      rw [hker_eq hyR, Real.norm_eq_abs, abs_mul, abs_mul]
      have h1' := hM (p.1 + e • p.2)
      rw [Real.norm_eq_abs] at h1'
      calc |a p.2| * (|ρ (p.1 + e • p.2)| * |w p.1|)
          ≤ ‖p.2‖ ^ (-α) * (M * |w p.1|) :=
            mul_le_mul (hab _) (mul_le_mul_of_nonneg_right h1' (abs_nonneg _))
              (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = M * (|w p.1| * ‖p.2‖ ^ (-α)) := by ring

end KineticRiesz.Impl.LaneI.X7gIC3Fub
