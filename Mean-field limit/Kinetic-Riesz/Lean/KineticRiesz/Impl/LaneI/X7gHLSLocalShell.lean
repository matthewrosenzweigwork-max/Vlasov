module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneI.X7gHLSLocalCalc
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

/-!
# X7g IC.6.3b: local shell bound by layer cake

For `4 ≤ d`, `0 < ρ`, a measurable `g : Pos d → ℝ≥0∞`, and `m` such that every closed-ball
average of `g` about `x` (radius `R > 0`, centred closed balls, Lebesgue measure) is at most `m`:

  `∫_{|x-y|<ρ} |x-y|^{-3} g(y) dy ≤ vol(B_1) · (d/(d-3)) · ρ^{d-3} · m`.

The kernel is written `ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ))`, as in `hls_bilinear`.
Route: `|z|^{-3} = ∫_{t>0} 1{t < |z|^{-3}} dt` (layer cake in ENNReal form, `layer_const`),
Tonelli (`lintegral_lintegral_swap`), the t-slice `{y : t < |x-y|^{-3}} ∩ ball(x,ρ)` lies in
`closedBall(x, min(ρ, t^{-1/3}))`, then the scalar identity `local_layer_integral` (IC.6.3a).
The hypothesis `hm` is the maximal-function property; IC.6.2b instantiates it with `maxFn`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set Metric
open scoped ENNReal

/-- Layer-cake slice for a constant weight: `∫_{t>0} 1{t < a} c dt = c · ofReal a`. -/
theorem layer_const (c : ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), (Iio a).indicator (fun _ => c) t = c * ENNReal.ofReal a := by
  rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]

/-- IC.6.3b: local shell bound, ball-average form. -/
theorem local_shell_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (x : KineticRiesz.Pos d)
    {g : KineticRiesz.Pos d → ℝ≥0∞} (hg : Measurable g) {m : ℝ≥0∞}
    (hm : ∀ R : ℝ, 0 < R →
      (volume (closedBall x R))⁻¹ * ∫⁻ y in closedBall x R, g y ≤ m) :
    ∫⁻ y in ball x ρ, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * g y
      ≤ volume (ball (0 : KineticRiesz.Pos d) 1)
        * ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 3) * ρ ^ ((d : ℝ) - 3)) * m := by
  have hD : (3 : ℝ) < (d : ℝ) := by exact_mod_cast (show 3 < d by omega)
  -- scaling of closed balls
  have hvol : ∀ R : ℝ, 0 ≤ R →
      volume (closedBall x R)
        = ENNReal.ofReal (R ^ d) * volume (ball (0 : KineticRiesz.Pos d) 1) := by
    intro R hR
    rw [Measure.addHaar_closedBall volume x hR, finrank_euclideanSpace_fin]
  -- closed-ball averages dominate the integral over the closed ball
  have hclosed : ∀ R : ℝ, 0 < R →
      ∫⁻ y in closedBall x R, g y ≤ volume (closedBall x R) * m := by
    intro R hR
    have h0 : volume (closedBall x R) ≠ 0 := (measure_closedBall_pos volume x hR).ne'
    have h1 : volume (closedBall x R) ≠ ∞ := measure_closedBall_lt_top.ne
    calc ∫⁻ y in closedBall x R, g y
        = volume (closedBall x R) * ((volume (closedBall x R))⁻¹ * ∫⁻ y in closedBall x R, g y) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
      _ ≤ volume (closedBall x R) * m := by
          gcongr
          exact hm R hR
  have ham : Measurable (fun y : KineticRiesz.Pos d => ‖x - y‖ ^ (-3 : ℝ)) := by
    have : Measurable (fun y : KineticRiesz.Pos d => ‖x - y‖) := by fun_prop
    exact this.pow_const _
  -- layer-cake identity for each y
  have hLHS : ∀ y : KineticRiesz.Pos d, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * g y
      = ∫⁻ t in Ioi (0 : ℝ), (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t := by
    intro y
    rw [layer_const, mul_comm]
  -- joint measurability for Tonelli
  have hmeasF : Measurable (fun p : KineticRiesz.Pos d × ℝ =>
      (Iio (‖x - p.1‖ ^ (-3 : ℝ))).indicator (fun _ => g p.1) p.2) := by
    have hS : MeasurableSet {p : KineticRiesz.Pos d × ℝ | p.2 < ‖x - p.1‖ ^ (-3 : ℝ)} :=
      measurableSet_lt measurable_snd (ham.comp measurable_fst)
    have heq : (fun p : KineticRiesz.Pos d × ℝ =>
        (Iio (‖x - p.1‖ ^ (-3 : ℝ))).indicator (fun _ => g p.1) p.2)
        = {p : KineticRiesz.Pos d × ℝ | p.2 < ‖x - p.1‖ ^ (-3 : ℝ)}.indicator (fun p => g p.1) := by
      funext p
      by_cases h : p.2 < ‖x - p.1‖ ^ (-3 : ℝ)
      · rw [Set.indicator_of_mem (show p.2 ∈ Iio (‖x - p.1‖ ^ (-3 : ℝ)) from h),
          Set.indicator_of_mem (show p ∈ {p : KineticRiesz.Pos d × ℝ | p.2 < ‖x - p.1‖ ^ (-3 : ℝ)} from h)]
      · rw [Set.indicator_of_notMem (show p.2 ∉ Iio (‖x - p.1‖ ^ (-3 : ℝ)) from h),
          Set.indicator_of_notMem (show p ∉ {p : KineticRiesz.Pos d × ℝ | p.2 < ‖x - p.1‖ ^ (-3 : ℝ)} from h)]
    rw [heq]
    exact (hg.comp measurable_fst).indicator hS
  have hswap : ∫⁻ y in ball x ρ, ∫⁻ t in Ioi (0 : ℝ),
        (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in ball x ρ,
        (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t :=
    lintegral_lintegral_swap (f := fun y t =>
      (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t) hmeasF.aemeasurable
  -- pointwise t-slice bound
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ y in ball x ρ, (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t
        ≤ volume (closedBall x (min ρ (t ^ (-(1 / 3 : ℝ))))) * m := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hRpos : 0 < min ρ (t ^ (-(1 / 3 : ℝ))) := lt_min hρ (Real.rpow_pos_of_pos ht0 _)
    have hpw : ∀ y ∈ ball x ρ,
        (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t
          ≤ (closedBall x (min ρ (t ^ (-(1 / 3 : ℝ))))).indicator g y := by
      intro y hy
      by_cases h : t < ‖x - y‖ ^ (-3 : ℝ)
      · have hsy : 0 < ‖x - y‖ := by
          rcases (norm_nonneg (x - y)).lt_or_eq with h' | h'
          · exact h'
          · exfalso
            rw [← h', Real.zero_rpow (by norm_num)] at h
            exact absurd h (not_lt.2 ht0.le)
        have hle1 : ‖x - y‖ ≤ ρ := by
          have h' := mem_ball.1 hy
          rw [dist_eq_norm, norm_sub_rev] at h'
          exact h'.le
        have hle2 : ‖x - y‖ ≤ t ^ (-(1 / 3 : ℝ)) := by
          have h3 : (‖x - y‖ ^ (-3 : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ t ^ (-(1 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos ht0 h.le (by norm_num)
          rw [← Real.rpow_mul hsy.le] at h3
          have e : (-3 : ℝ) * (-(1 / 3 : ℝ)) = 1 := by norm_num
          rw [e, Real.rpow_one] at h3
          exact h3
        have hyc : y ∈ closedBall x (min ρ (t ^ (-(1 / 3 : ℝ)))) := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
          exact le_min hle1 hle2
        rw [Set.indicator_of_mem (show t ∈ Iio (‖x - y‖ ^ (-3 : ℝ)) from h),
          Set.indicator_of_mem hyc]
      · rw [Set.indicator_of_notMem (show t ∉ Iio (‖x - y‖ ^ (-3 : ℝ)) from h)]
        exact zero_le
    calc ∫⁻ y in ball x ρ, (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t
        ≤ ∫⁻ y in ball x ρ, (closedBall x (min ρ (t ^ (-(1 / 3 : ℝ))))).indicator g y :=
          setLIntegral_mono (hg.indicator measurableSet_closedBall) hpw
      _ ≤ ∫⁻ y, (closedBall x (min ρ (t ^ (-(1 / 3 : ℝ))))).indicator g y :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in closedBall x (min ρ (t ^ (-(1 / 3 : ℝ)))), g y :=
          lintegral_indicator measurableSet_closedBall _
      _ ≤ volume (closedBall x (min ρ (t ^ (-(1 / 3 : ℝ))))) * m := hclosed _ hRpos
  -- scalar integral (IC.6.3a) and its ENNReal form
  have hV : ∫ t in Ioi (0 : ℝ), min ρ (t ^ (-(1 / 3 : ℝ))) ^ (d : ℝ)
      = (d : ℝ) / ((d : ℝ) - 3) * ρ ^ ((d : ℝ) - 3) :=
    local_layer_integral hD hρ
  have hVpos : 0 < (d : ℝ) / ((d : ℝ) - 3) * ρ ^ ((d : ℝ) - 3) :=
    mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hρ _)
  have hIint : IntegrableOn (fun t : ℝ => min ρ (t ^ (-(1 / 3 : ℝ))) ^ (d : ℝ)) (Ioi (0 : ℝ)) := by
    by_contra hnot
    have h0 : ∫ t in Ioi (0 : ℝ), min ρ (t ^ (-(1 / 3 : ℝ))) ^ (d : ℝ) = 0 := integral_undef hnot
    rw [hV] at h0
    exact absurd h0 hVpos.ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => min ρ (t ^ (-(1 / 3 : ℝ))) ^ (d : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have ht0 : (0 : ℝ) < t := ht
      exact Real.rpow_nonneg (le_min hρ.le (Real.rpow_nonneg ht0.le _)) _
  have hoflint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min ρ (t ^ (-(1 / 3 : ℝ))) ^ (d : ℝ))
      = ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 3) * ρ ^ ((d : ℝ) - 3)) := by
    rw [← hV, ofReal_integral_eq_lintegral_ofReal hIint hnn]
  have hmeasT : Measurable (fun t : ℝ => ENNReal.ofReal (min ρ (t ^ (-(1 / 3 : ℝ))) ^ (d : ℝ))) := by
    fun_prop
  calc ∫⁻ y in ball x ρ, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * g y
      = ∫⁻ y in ball x ρ, ∫⁻ t in Ioi (0 : ℝ),
          (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t :=
        lintegral_congr fun y => hLHS y
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in ball x ρ,
          (Iio (‖x - y‖ ^ (-3 : ℝ))).indicator (fun _ => g y) t := hswap
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), volume (closedBall x (min ρ (t ^ (-(1 / 3 : ℝ))))) * m :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min ρ (t ^ (-(1 / 3 : ℝ))) ^ (d : ℝ))
          * (volume (ball (0 : KineticRiesz.Pos d) 1) * m) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht0 : (0 : ℝ) < t := ht
        have hR : 0 ≤ min ρ (t ^ (-(1 / 3 : ℝ))) := le_min hρ.le (Real.rpow_nonneg ht0.le _)
        rw [hvol _ hR, Real.rpow_natCast, mul_assoc]
    _ = ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 3) * ρ ^ ((d : ℝ) - 3))
          * (volume (ball (0 : KineticRiesz.Pos d) 1) * m) := by
        rw [lintegral_mul_const _ hmeasT, hoflint]
    _ = volume (ball (0 : KineticRiesz.Pos d) 1)
          * ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 3) * ρ ^ ((d : ℝ) - 3)) * m := by
        ring

end KineticRiesz.Impl.LaneI.X7gHLS
