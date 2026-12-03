import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlow

/-!
# Short-time increment of the prescribed flow (for `pres_backward_equation`, the corresponding source passage)

Pathwise, for a bounded field `E` (`‖E‖ ≤ M`) that is `K`-Lipschitz in space, a continuous noise
path `w` and `a ≤ b ≤ a + 1`, the increment `Δ = Ψ_{a,b}(z) - z` of the prescribed flow splits as

  `Δ = (0, w b - w a) + (b - a) (v, E(s, y)) + error`,
  `‖error‖ ≤ (b - a)((b - a)(M + K(‖v‖ + M)) + ε_E) + (1 + K) ∫ₐᵇ ‖w τ - w a‖ dτ`,

where `z = (y, v)` and `ε_E` bounds `‖E(τ, y) - E(s, y)‖` for `τ ∈ [a, b]`
(`presFlow_incr_bound`).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

variable {E : ℝ → Space → Space} {w : ℝ → Space}

theorem pos_smul' (c : ℝ) (z : Phase) : (c • z).pos = c • z.pos := rfl

theorem vel_smul' (c : ℝ) (z : Phase) : (c • z).vel = c • z.vel := rfl

/-- **Short-time increment of the prescribed flow.** -/
theorem presFlow_incr_bound (hE : IsLipSpaceField E) {M K : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M)
    (hK0 : 0 ≤ K) (hK : ∀ r x x', ‖E r x - E r x'‖ ≤ K * ‖x - x'‖) (hw : Continuous w)
    {a b : ℝ} (hab : a ≤ b) (hk : b - a ≤ 1) (z : Phase) (s : ℝ) {εE : ℝ}
    (hεE : ∀ τ ∈ Icc a b, ‖E τ z.pos - E s z.pos‖ ≤ εE) :
    ‖presFlow E w a z b - z - phase 0 (w b - w a) - (b - a) • phase z.vel (E s z.pos)‖ ≤
      (b - a) * ((b - a) * (M + K * (‖z.vel‖ + M)) + εE) +
        (1 + K) * ∫ τ in a..b, ‖w τ - w a‖ := by
  set Ψ := presFlow E w a z with hΨ
  set k := b - a with hkdef
  set I := ∫ τ in a..b, ‖w τ - w a‖ with hIdef
  have hk0 : 0 ≤ k := sub_nonneg.2 hab
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hc := continuous_presFlow hE hw a z
  have hcU : Continuous fun τ => (Ψ τ).vel := continuous_vel.comp hc
  have hcY : Continuous fun τ => (Ψ τ).pos := continuous_pos.comp hc
  have hcw : Continuous fun τ => ‖w τ - w a‖ := (hw.sub continuous_const).norm
  have hcE : Continuous fun τ => E τ (Ψ τ).pos := hE.continuous.comp (continuous_id.prodMk hcY)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun τ _ => norm_nonneg _
  have hU : ∀ τ ∈ Icc a b, ‖(Ψ τ).vel - z.vel‖ ≤ k * M + ‖w τ - w a‖ := by
    intro τ hτ
    refine (norm_presFlow_vel_sub_le hE hw hM a z τ).trans ?_
    have : |τ - a| ≤ k := by rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
    gcongr
  have hintw : IntervalIntegrable (fun τ => k * M + ‖w τ - w a‖) volume a b :=
    (continuous_const.add hcw).intervalIntegrable _ _
  have hint_kM : ∫ τ in a..b, (k * M + ‖w τ - w a‖) = k * (k * M) + I := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcw.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  -- position part
  have hpos : ‖(Ψ b).pos - z.pos - k • z.vel‖ ≤ k * (k * M) + I := by
    have e : (Ψ b).pos - z.pos - k • z.vel = ∫ τ in a..b, ((Ψ τ).vel - z.vel) := by
      rw [intervalIntegral.integral_sub (hcU.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, (presFlow_integral hE hw a z b).1]
      abel
    rw [e, ← hint_kM]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    exact intervalIntegral.integral_mono_on hab ((hcU.sub continuous_const).norm.intervalIntegrable _ _)
      hintw hU
  -- displacement of the position on `[a, b]`
  have hY : ∀ τ ∈ Icc a b, ‖(Ψ τ).pos - z.pos‖ ≤ k * (‖z.vel‖ + M) + I := by
    intro τ hτ
    have e : (Ψ τ).pos - z.pos = ∫ r in a..τ, (Ψ r).vel := by
      rw [(presFlow_integral hE hw a z τ).1]; abel
    have hf : ∀ r ∈ Icc a b, ‖(Ψ r).vel‖ ≤ ‖z.vel‖ + (k * M + ‖w r - w a‖) := fun r hr =>
      (norm_le_insert' ((Ψ r).vel) z.vel).trans (by linarith [hU r hr])
    have hfi : IntervalIntegrable (fun r => ‖z.vel‖ + (k * M + ‖w r - w a‖)) volume a b :=
      (continuous_const.add (continuous_const.add hcw)).intervalIntegrable _ _
    calc ‖(Ψ τ).pos - z.pos‖ ≤ ∫ r in a..τ, ‖(Ψ r).vel‖ := by
          rw [e]; exact intervalIntegral.norm_integral_le_integral_norm hτ.1
      _ ≤ ∫ r in a..τ, (‖z.vel‖ + (k * M + ‖w r - w a‖)) :=
          intervalIntegral.integral_mono_on hτ.1 (hcU.norm.intervalIntegrable _ _)
            ((continuous_const.add (continuous_const.add hcw)).intervalIntegrable _ _)
            (fun r hr => hf r ⟨hr.1, hr.2.trans hτ.2⟩)
      _ ≤ ∫ r in a..b, (‖z.vel‖ + (k * M + ‖w r - w a‖)) :=
          intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
            (Eventually.of_forall fun r => by positivity) hfi
      _ = k * ‖z.vel‖ + (k * (k * M) + I) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hintw, hint_kM,
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ k * (‖z.vel‖ + M) + I := by
          have : k * (k * M) ≤ k * M := by
            have := mul_le_mul_of_nonneg_right hk hM0
            nlinarith
          nlinarith
  -- velocity part
  have hvel : ‖(Ψ b).vel - z.vel - (w b - w a) - k • E s z.pos‖ ≤
      k * (K * (k * (‖z.vel‖ + M) + I) + εE) := by
    have e : (Ψ b).vel - z.vel - (w b - w a) - k • E s z.pos =
        ∫ τ in a..b, (E τ (Ψ τ).pos - E s z.pos) := by
      rw [intervalIntegral.integral_sub (hcE.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, (presFlow_integral hE hw a z b).2]
      abel
    rw [e]
    have hb : ∀ τ ∈ uIoc a b, ‖E τ (Ψ τ).pos - E s z.pos‖ ≤ K * (k * (‖z.vel‖ + M) + I) + εE := by
      intro τ hτ
      rw [uIoc_of_le hab] at hτ
      have hτ' : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2⟩
      calc ‖E τ (Ψ τ).pos - E s z.pos‖ ≤ ‖E τ (Ψ τ).pos - E τ z.pos‖ + ‖E τ z.pos - E s z.pos‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K * ‖(Ψ τ).pos - z.pos‖ + εE := add_le_add (hK _ _ _) (hεE τ hτ')
        _ ≤ K * (k * (‖z.vel‖ + M) + I) + εE := by gcongr; exact hY τ hτ'
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    · rw [abs_of_nonneg hk0, mul_comm]
  -- assembly
  have e : presFlow E w a z b - z - phase 0 (w b - w a) - (b - a) • phase z.vel (E s z.pos) =
      phase ((Ψ b).pos - z.pos - k • z.vel) ((Ψ b).vel - z.vel - (w b - w a) - k • E s z.pos) := by
    refine phase_ext' ?_ ?_
    · simp only [pos_sub, pos_smul', pos_phase, sub_zero]; rfl
    · simp only [vel_sub, vel_smul', vel_phase]; rfl
  rw [e]
  refine (norm_phase_le _ _).trans ?_
  have hKI : k * (K * I) ≤ K * I := by
    have := mul_le_mul_of_nonneg_right hk (mul_nonneg hK0 hI0); linarith
  nlinarith [hpos, hvel, hKI, mul_nonneg hk0 hK0]

end TerminalFieldCoulomb.Prescribed
