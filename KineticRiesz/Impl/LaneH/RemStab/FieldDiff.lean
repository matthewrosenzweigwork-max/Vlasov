module

public import KineticRiesz.LaneG.FailurePotential
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth

/-! # Lane H checked helper: rem:stability node RS2 (difference of the Riesz forces)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: RS8 (clause 3 of `rem_stability_cutoff`), source l.9869-9874
("splitting the potential"; here the kernel is integrated over one ball containing the support, which gives the same bound
`‖F_f - F_g‖ ≤ C ‖∇ρ_f - ∇ρ_g‖_∞` at bounded positions).
Reuse (provenance): `KineticRiesz.Impl.LaneG.Failure.integrableOn_ball_rieszPotential` (lane G, staged, FailurePotential). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open MeasureTheory Set Metric
open KineticRiesz

variable {d : ℕ}

/-- `‖∫ W(y) h(x-y) dy‖ ≤ ε ∫_{B(0,ρ)} |W|` when `h` vanishes off `B̄(0,R)`, `‖h‖ ≤ ε` and `‖x‖ + R < ρ`. -/
theorem norm_conv_le {W : Pos d → ℝ} {h : Pos d → Pos d} {R ε ρ : ℝ} (hW : IntegrableOn W (ball 0 ρ))
    (hsupp : ∀ y, h y ≠ 0 → ‖y‖ ≤ R) (hbd : ∀ y, ‖h y‖ ≤ ε) {x : Pos d} (hx : ‖x‖ + R < ρ) :
    ‖∫ y, W y • h (x - y)‖ ≤ ε * ∫ y in ball (0 : Pos d) ρ, |W y| := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hbd 0)
  have hg : Integrable ((ball (0 : Pos d) ρ).indicator fun y => ε * |W y|) :=
    (integrable_indicator_iff measurableSet_ball).2 (hW.norm.const_mul ε)
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun y => ?_)).trans
    (le_of_eq ?_)
  · by_cases hy : h (x - y) = 0
    · rw [hy, smul_zero, norm_zero]
      exact indicator_nonneg (fun y _ => by positivity) y
    · have h1 : ‖x - y‖ ≤ R := hsupp _ hy
      have hyb : y ∈ ball (0 : Pos d) ρ := by
        rw [mem_ball_zero_iff]
        have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        linarith
      rw [indicator_of_mem hyb, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd _) (abs_nonneg _)
  · rw [integral_indicator measurableSet_ball, integral_const_mul]

/-- RS2: the difference of the eq:vp forces of two densities at a point `x`, bounded by the sup of the difference
of the density gradients (supported in `B̄(0,R)`) times `∫_{B(0,‖x‖+R+1)} |g_s|`. -/
theorem rieszField_sub_le {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f g : Phase d → ℝ}
    {x : Pos d} (hf : Integrable fun y => rieszPotential s y • gradient (spatialDensity f) (x - y))
    (hg : Integrable fun y => rieszPotential s y • gradient (spatialDensity g) (x - y)) {R ε : ℝ}
    (hsupp : ∀ y, gradient (spatialDensity f) y - gradient (spatialDensity g) y ≠ 0 → ‖y‖ ≤ R)
    (hbd : ∀ y, ‖gradient (spatialDensity f) y - gradient (spatialDensity g) y‖ ≤ ε) :
    ‖rieszFieldSmooth s f x - rieszFieldSmooth s g x‖ ≤
      ε * ∫ y in ball (0 : Pos d) (‖x‖ + R + 1), |rieszPotential s y| := by
  unfold rieszFieldSmooth
  rw [neg_sub_neg, ← integral_sub hg hf, ← norm_neg, ← integral_neg]
  simp only [neg_sub]
  have e : (fun y => rieszPotential s y • gradient (spatialDensity f) (x - y) -
      rieszPotential s y • gradient (spatialDensity g) (x - y)) = fun y => rieszPotential s y •
      (fun z => gradient (spatialDensity f) z - gradient (spatialDensity g) z) (x - y) := by
    funext y; simp only [smul_sub]
  rw [e]
  exact norm_conv_le (KineticRiesz.Impl.LaneG.Failure.integrableOn_ball_rieszPotential hs _)
    hsupp hbd (by linarith)

end KineticRiesz.Impl.LaneH.RemStab
