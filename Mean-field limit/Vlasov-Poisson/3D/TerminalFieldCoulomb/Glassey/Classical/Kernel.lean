import Mathlib
import TerminalFieldCoulomb.Frozen.CoulombForce

/-!
# Elementary bounds for the Coulomb kernel

Elementary estimates for `∫ ρ(y) K(x - y) dy` with `K = coulombForce`, `‖K(w)‖ = ‖w‖⁻²`, for a
bounded density `ρ` supported in a ball:

* `field_bound`: `‖∫ ρ K(x - ·)‖ ≤ M · kernelConst R` if `|ρ| ≤ M` and `ρ = 0` off `ball 0 R`;
* `field_lipschitz`: if moreover `ρ` is `Λ`-Lipschitz, the field is `2 Λ kernelConst R`-Lipschitz.

These are the (non-sharp) bounds used for uniqueness (supporting estimate `g_uniqueness`); they are not
Glassey's interpolation estimate (4.22) nor the log-Lipschitz estimate (4.23).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

/-- `‖w‖⁻²`, with value `0` at `0`: the modulus of the Coulomb kernel. -/
noncomputable def invSq (w : Space) : ℝ := (‖w‖ ^ 2)⁻¹

theorem invSq_nonneg (w : Space) : 0 ≤ invSq w := by unfold invSq; positivity

theorem measurable_invSq : Measurable invSq := (continuous_norm.pow 2).measurable.inv

theorem measurable_coulombForce : Measurable coulombForce :=
  ((continuous_norm.pow 3).measurable.inv).smul measurable_id

theorem norm_coulombForce (w : Space) : ‖coulombForce w‖ = invSq w := by
  unfold coulombForce invSq
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    rw [norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

theorem invSq_le_one {w : Space} (hw : 1 ≤ ‖w‖) : invSq w ≤ 1 := by
  unfold invSq
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hw)

theorem integrableOn_invSq_ball_zero (r : ℝ) : IntegrableOn invSq (ball (0 : Space) r) := by
  have hd : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2) (by rw [hd]; norm_num)
    (by rw [hd]; norm_num) (Eventually.of_forall fun x => ?_)
    measurable_invSq.aestronglyMeasurable
  rw [Real.norm_of_nonneg (invSq_nonneg x), one_mul, Real.rpow_neg (norm_nonneg x)]
  unfold invSq
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem integrable_indicator_invSq_ball_zero (r : ℝ) :
    Integrable ((ball (0 : Space) r).indicator invSq) :=
  (integrableOn_invSq_ball_zero r).integrable_indicator measurableSet_ball

theorem invSq_le_indicator_add_one (w : Space) :
    invSq w ≤ (ball (0 : Space) 1).indicator invSq w + 1 := by
  by_cases hw : w ∈ ball (0 : Space) 1
  · rw [indicator_of_mem hw]; linarith
  · rw [indicator_of_notMem hw]
    simp only [mem_ball, dist_zero_right, not_lt] at hw
    linarith [invSq_le_one hw]

theorem integrableOn_invSq_ball (a : Space) (R : ℝ) : IntegrableOn invSq (ball a R) := by
  have h1 : IntegrableOn (fun w => (ball (0 : Space) 1).indicator invSq w + 1) (ball a R) :=
    (integrable_indicator_invSq_ball_zero 1).integrableOn.add
      (integrableOn_const (measure_ball_lt_top).ne)
  refine h1.mono' measurable_invSq.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (invSq_nonneg w)]
  exact invSq_le_indicator_add_one w

/-- `∫_{B(0,1)} ‖w‖⁻² dw`. -/
noncomputable def kappa : ℝ := ∫ w in ball (0 : Space) 1, invSq w

/-- `|B(0, R)|` in `ℝ³`. -/
noncomputable def ballVol (R : ℝ) : ℝ := (volume (ball (0 : Space) R)).toReal

/-- `sup_a ∫_{B(a,R)} ‖w‖⁻² dw ≤ kernelConst R`. -/
noncomputable def kernelConst (R : ℝ) : ℝ := kappa + ballVol R

theorem kappa_nonneg : 0 ≤ kappa := setIntegral_nonneg measurableSet_ball fun w _ => invSq_nonneg w

theorem kernelConst_nonneg (R : ℝ) : 0 ≤ kernelConst R :=
  add_nonneg kappa_nonneg ENNReal.toReal_nonneg

theorem setIntegral_invSq_ball_le (a : Space) (R : ℝ) :
    ∫ w in ball a R, invSq w ≤ kernelConst R := by
  have hfin : volume (ball a R) ≠ ∞ := measure_ball_lt_top.ne
  calc ∫ w in ball a R, invSq w
      ≤ ∫ w in ball a R, ((ball (0 : Space) 1).indicator invSq w + 1) :=
        setIntegral_mono (integrableOn_invSq_ball a R)
          ((integrable_indicator_invSq_ball_zero 1).integrableOn.add (integrableOn_const hfin))
          invSq_le_indicator_add_one
    _ = (∫ w in ball a R, (ball (0 : Space) 1).indicator invSq w) + ∫ w in ball a R, (1 : ℝ) :=
        integral_add (integrable_indicator_invSq_ball_zero 1).integrableOn
          (integrableOn_const (C := (1 : ℝ)) hfin)
    _ ≤ kappa + ballVol R := by
        gcongr
        · calc ∫ w in ball a R, (ball (0 : Space) 1).indicator invSq w
              ≤ ∫ w, (ball (0 : Space) 1).indicator invSq w :=
                setIntegral_le_integral (integrable_indicator_invSq_ball_zero 1)
                  (Eventually.of_forall fun w => indicator_nonneg (fun w _ => invSq_nonneg w) w)
            _ = kappa := integral_indicator measurableSet_ball
        · rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
            Measure.addHaar_ball_center]
          rfl

/-- Bound on the field of a bounded density supported in a ball, with integrability. -/
theorem field_bound {ρ : Space → ℝ} (hρ : AEStronglyMeasurable ρ) {M R : ℝ}
    (hM : ∀ y, |ρ y| ≤ M) (hR : ∀ y, ρ y ≠ 0 → ‖y‖ < R) (x : Space) :
    Integrable (fun y => ρ y • coulombForce (x - y)) ∧
      ‖∫ y, ρ y • coulombForce (x - y)‖ ≤ M * kernelConst R := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set g : Space → ℝ := fun y => M * (ball x R).indicator invSq (x - y) with hg
  have hgi : Integrable g :=
    (((integrableOn_invSq_ball x R).integrable_indicator measurableSet_ball).comp_sub_left
      x).const_mul M
  have hmeas : AEStronglyMeasurable (fun y => ρ y • coulombForce (x - y)) :=
    hρ.smul (measurable_coulombForce.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hbd : ∀ y, ‖ρ y • coulombForce (x - y)‖ ≤ g y := by
    intro y
    rw [norm_smul, norm_coulombForce, Real.norm_eq_abs]
    by_cases hy : ρ y = 0
    · rw [hy, abs_zero, zero_mul]
      exact mul_nonneg hM0 (indicator_nonneg (fun w _ => invSq_nonneg w) _)
    · have hmem : x - y ∈ ball x R := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hR y hy
      rw [hg]; dsimp only
      rw [indicator_of_mem hmem]
      exact mul_le_mul_of_nonneg_right (hM y) (invSq_nonneg _)
  refine ⟨hgi.mono' hmeas (Eventually.of_forall hbd), ?_⟩
  calc ‖∫ y, ρ y • coulombForce (x - y)‖ ≤ ∫ y, g y :=
        norm_integral_le_of_norm_le hgi (Eventually.of_forall hbd)
    _ = M * ∫ w in ball x R, invSq w := by
        rw [hg, integral_const_mul, integral_sub_left_eq_self
          ((ball x R).indicator invSq) volume x, integral_indicator measurableSet_ball]
    _ ≤ M * kernelConst R := mul_le_mul_of_nonneg_left (setIntegral_invSq_ball_le x R) hM0

/-- Linearity: the field of a difference of densities. -/
theorem field_sub {ρ₁ ρ₂ : Space → ℝ} {x : Space} (h₁ : Integrable fun y => ρ₁ y • coulombForce (x - y))
    (h₂ : Integrable fun y => ρ₂ y • coulombForce (x - y)) :
    (∫ y, ρ₁ y • coulombForce (x - y)) - ∫ y, ρ₂ y • coulombForce (x - y) =
      ∫ y, (ρ₁ y - ρ₂ y) • coulombForce (x - y) := by
  rw [← integral_sub h₁ h₂]
  simp_rw [sub_smul]

/-- Lipschitz bound on the field of a Lipschitz density supported in a ball. -/
theorem field_lipschitz {ρ : Space → ℝ} (hρ : AEStronglyMeasurable ρ) {M R Λ : ℝ}
    (hM : ∀ y, |ρ y| ≤ M) (hR : ∀ y, ρ y ≠ 0 → ‖y‖ < R) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ y y', |ρ y - ρ y'| ≤ Λ * ‖y - y'‖) (x x' : Space) :
    ‖(∫ y, ρ y • coulombForce (x - y)) - ∫ y, ρ y • coulombForce (x' - y)‖ ≤
      2 * Λ * kernelConst R * ‖x - x'‖ := by
  -- substitute `y = x - w`
  have hsub : ∀ a : Space, ∫ y, ρ y • coulombForce (a - y) = ∫ w, ρ (a - w) • coulombForce w := by
    intro a
    have := integral_sub_left_eq_self (fun w => ρ (a - w) • coulombForce w) volume a
    simpa only [sub_sub_cancel] using this
  have hint : ∀ a : Space, Integrable fun w => ρ (a - w) • coulombForce w := by
    intro a
    have := (field_bound hρ hM hR a).1.comp_sub_left a
    simpa only [sub_sub_cancel] using this
  rw [hsub x, hsub x', ← integral_sub (hint x) (hint x')]
  set c := Λ * ‖x - x'‖ with hc
  have hc0 : 0 ≤ c := mul_nonneg hΛ0 (norm_nonneg _)
  set g : Space → ℝ := fun w =>
    c * ((ball x R).indicator invSq w + (ball x' R).indicator invSq w) with hg
  have hI : ∀ a : Space, Integrable ((ball a R).indicator invSq) := fun a =>
    (integrableOn_invSq_ball a R).integrable_indicator measurableSet_ball
  have hgi : Integrable g := ((hI x).add (hI x')).const_mul c
  have hbd : ∀ w, ‖ρ (x - w) • coulombForce w - ρ (x' - w) • coulombForce w‖ ≤ g w := by
    intro w
    rw [← sub_smul, norm_smul, norm_coulombForce, Real.norm_eq_abs]
    have hnn : ∀ a : Space, 0 ≤ (ball a R).indicator invSq w :=
      fun a => indicator_nonneg (fun w _ => invSq_nonneg w) w
    have hdiff : |ρ (x - w) - ρ (x' - w)| ≤ c := by
      have := hΛ (x - w) (x' - w)
      rwa [sub_sub_sub_cancel_right] at this
    by_cases h1 : w ∈ ball x R
    · rw [hg]; dsimp only
      rw [indicator_of_mem h1]
      have := mul_le_mul_of_nonneg_right hdiff (invSq_nonneg w)
      nlinarith [hnn x']
    · by_cases h2 : w ∈ ball x' R
      · rw [hg]; dsimp only
        rw [indicator_of_mem h2]
        have := mul_le_mul_of_nonneg_right hdiff (invSq_nonneg w)
        nlinarith [hnn x]
      · have e1 : ρ (x - w) = 0 := by
          by_contra hne
          apply h1
          rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub]; exact hR _ hne
        have e2 : ρ (x' - w) = 0 := by
          by_contra hne
          apply h2
          rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub]; exact hR _ hne
        rw [e1, e2, sub_zero, abs_zero, zero_mul]
        exact mul_nonneg hc0 (add_nonneg (hnn x) (hnn x'))
  have hmeas : AEStronglyMeasurable fun w =>
      ρ (x - w) • coulombForce w - ρ (x' - w) • coulombForce w :=
    ((hint x).sub (hint x')).aestronglyMeasurable
  calc ‖∫ w, (ρ (x - w) • coulombForce w - ρ (x' - w) • coulombForce w)‖ ≤ ∫ w, g w :=
        norm_integral_le_of_norm_le hgi (Eventually.of_forall hbd)
    _ = c * ((∫ w in ball x R, invSq w) + ∫ w in ball x' R, invSq w) := by
        rw [hg, integral_const_mul, integral_add (hI x) (hI x'),
          integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
    _ ≤ c * (kernelConst R + kernelConst R) := by
        gcongr <;> exact setIntegral_invSq_ball_le _ R
    _ = 2 * Λ * kernelConst R * ‖x - x'‖ := by rw [hc]; ring

end TerminalFieldCoulomb.Glassey
