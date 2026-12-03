import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.WindowEstimate
import TerminalFieldCoulomb.Glassey.Classical.VelocityAbsorption

/-!
# Ingredients of the a priori support bound (§4.5)

Graph nodes `g_support_compact`, `g_field_derivative` ((4.26)–(4.27)), `g_velocity_support`.

* `exists_flow_support_bound`: transport of a compactly supported datum along a Lipschitz flow
  has bounded support on every finite horizon (compactness; gives finiteness of `Q(t)`).
* `suppQ`: `Q(t) = 4 + sup{|v| : F(τ, x, v) ≠ 0, τ ∈ [0, t]}` (Glassey's `Q` shifted by 4 so
  that `log Q ≥ log 4 > 1`), with `le_suppQ`, `suppQ_le`, `four_le_suppQ`.
* `crude_field_bound`: (4.26)–(4.27), `‖E‖ ≤ C₀ (M₀ |B₁|)^{4/9} Ek^{1/3} Q^{4/3}`, assembled from
  (4.22) (hypothesis `hFB`, shape of `Analytic.field_bound_general`) and the `L^{5/3}` energy bound.
* `window_rhs_le`: the choice `P = Q^{4/11}`, `R = Q^{16/33} (ln Q)^{-1/2}` in (4.50) gives (4.51)
  on windows of length `≤ (8κ)⁻¹ Q^{-32/33}`.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function Real
open scoped ENNReal NNReal

theorem cBallVol_eq {r : ℝ} (hr : 0 ≤ r) : cBallVol r = r ^ 3 * cBallVol 1 := by
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  unfold cBallVol
  rw [Measure.addHaar_real_closedBall' volume (0 : Space) hr, h3]

variable {E : ℝ → Space → Space}

/-- Bounded support of a transported compactly supported datum on a finite horizon. -/
theorem exists_flow_support_bound (b : IsLipField (charField E)) {f₀ : Phase → ℝ} {R₀ : ℝ}
    (hs : ∀ x v, f₀ (phase x v) ≠ 0 → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀) (T : ℝ) :
    ∃ Rs, ∀ τ ∈ Icc 0 T, ∀ z, f₀ (b.flow τ z 0) ≠ 0 → ‖z‖ ≤ Rs := by
  have hK : IsCompact ((fun p : Phase × ℝ => b.flow 0 p.1 p.2) ''
      (closedBall (0 : Phase) (2 * R₀) ×ˢ Icc 0 T)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image (b.continuous_flow_uncurry 0)
  obtain ⟨Rs, hRs⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨Rs, fun τ hτ z hz => ?_⟩
  set z₀ := b.flow τ z 0
  have h0 := hs z₀.pos z₀.vel (by rwa [phase_pos_vel])
  have hz₀ : ‖z₀‖ ≤ 2 * R₀ := by
    have := norm_phase_le z₀.pos z₀.vel
    rw [phase_pos_vel] at this
    linarith [h0.1, h0.2]
  have hmem : z ∈ (fun p : Phase × ℝ => b.flow 0 p.1 p.2) ''
      (closedBall (0 : Phase) (2 * R₀) ×ˢ Icc 0 T) :=
    ⟨(z₀, τ), ⟨mem_closedBall_zero_iff.2 hz₀, hτ⟩, b.flow_flow_self τ z 0⟩
  exact mem_closedBall_zero_iff.1 (hRs hmem)

/-- `Q(t) = 4 + sup{|v| : F(τ, x, v) ≠ 0, 0 ≤ τ ≤ t}`. -/
noncomputable def suppQ (b : IsLipField (charField E)) (f₀ : Phase → ℝ) (t : ℝ) : ℝ :=
  4 + sSup {r : ℝ | ∃ τ ∈ Icc 0 t, ∃ z : Phase, f₀ (b.flow τ z 0) ≠ 0 ∧ r = ‖z.vel‖}

section SuppQ

variable (b : IsLipField (charField E)) {f₀ : Phase → ℝ}

theorem le_suppQ {R₀ : ℝ} (hs : ∀ x v, f₀ (phase x v) ≠ 0 → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀) {t τ : ℝ}
    (hτ : τ ∈ Icc 0 t) {z : Phase} (hz : f₀ (b.flow τ z 0) ≠ 0) :
    ‖z.vel‖ ≤ suppQ b f₀ t - 4 := by
  obtain ⟨Rs, hRs⟩ := exists_flow_support_bound b hs t
  unfold suppQ
  rw [add_sub_cancel_left]
  refine le_csSup ⟨Rs, ?_⟩ ⟨τ, hτ, z, hz, rfl⟩
  rintro r ⟨τ', hτ', z', hz', rfl⟩
  exact (norm_vel_le z').trans (hRs τ' hτ' z' hz')

theorem suppQ_le {t B : ℝ} (hB : 0 ≤ B)
    (h : ∀ τ ∈ Icc 0 t, ∀ z, f₀ (b.flow τ z 0) ≠ 0 → ‖z.vel‖ ≤ B) : suppQ b f₀ t ≤ 4 + B := by
  unfold suppQ
  have : sSup {r : ℝ | ∃ τ ∈ Icc 0 t, ∃ z : Phase, f₀ (b.flow τ z 0) ≠ 0 ∧ r = ‖z.vel‖} ≤ B :=
    Real.sSup_le (by rintro r ⟨τ, hτ, z, hz, rfl⟩; exact h τ hτ z hz) hB
  linarith

theorem four_le_suppQ (t : ℝ) : 4 ≤ suppQ b f₀ t := by
  unfold suppQ
  have h : 0 ≤ sSup {r : ℝ | ∃ τ ∈ Icc 0 t, ∃ z : Phase, f₀ (b.flow τ z 0) ≠ 0 ∧ r = ‖z.vel‖} :=
    Real.sSup_nonneg (by rintro r ⟨τ, -, z, -, rfl⟩; exact norm_nonneg _)
  linarith

end SuppQ

/-- **Crude field bound** (4.26)–(4.27), from (4.22) and the `L^{5/3}` bound (4.19). -/
theorem crude_field_bound {C₀ : ℝ}
    (hFB : ∀ (ρ : Space → ℝ) (A B : ℝ), Measurable ρ → (∀ y, |ρ y| ≤ A) →
      Integrable (fun y => |ρ y| ^ (5 / 3 : ℝ)) → (∫ y, |ρ y| ^ (5 / 3 : ℝ)) ≤ B →
      ∀ x, ‖(1 / (4 * Real.pi)) • ∫ y, ρ y • coulombForce (x - y)‖ ≤
        C₀ * A ^ (4 / 9 : ℝ) * B ^ (1 / 3 : ℝ))
    {u : Phase → ℝ} (hu : Measurable u) {M₀ Rs Ek Q : ℝ} (hu0 : ∀ ζ, 0 ≤ u ζ)
    (huM : ∀ ζ, u ζ ≤ M₀) (hus : ∀ ζ, u ζ ≠ 0 → ‖ζ‖ ≤ Rs) (hQ : 0 ≤ Q)
    (huQ : ∀ ζ, u ζ ≠ 0 → ‖ζ.vel‖ ≤ Q)
    (hEk : ∫ y, |∫ w, u (phase y w)| ^ (5 / 3 : ℝ) ≤ Ek) (x : Space) :
    ‖(1 / (4 * Real.pi)) • ∫ y, (∫ w, u (phase y w)) • coulombForce (x - y)‖ ≤
      C₀ * (M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) * Q ^ (4 / 3 : ℝ) := by
  have hM₀ : 0 ≤ M₀ := (hu0 0).trans (huM 0)
  have hEk0 : 0 ≤ Ek := (integral_nonneg fun y => by positivity).trans hEk
  have habs : ∀ ζ, |u ζ| ≤ M₀ := fun ζ => by rw [abs_of_nonneg (hu0 ζ)]; exact huM ζ
  set ρ : Space → ℝ := fun y => ∫ w, u (phase y w)
  have hρm : Measurable ρ := measurable_vintegral hu
  have hρb : ∀ y, |ρ y| ≤ M₀ * cBallVol Q := fun y =>
    abs_integral_le_of_support (fun w => habs _) (fun w hw => huQ (phase y w) hw)
  have hρs : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ Rs := fun y hy => by
    by_contra h
    exact hy (vintegral_eq_zero_of_norm_gt hus (lt_of_not_ge h))
  have hip : Integrable fun y => |ρ y| ^ (5 / 3 : ℝ) := by
    refine integrable_of_bound_support (hρm.abs.pow_const _).aestronglyMeasurable
      (B := (M₀ * cBallVol Q) ^ (5 / 3 : ℝ)) (R := Rs) (fun y => ?_) (fun y hy => ?_)
    · rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hρb y) (by norm_num)
    · refine hρs y fun h => hy ?_
      rw [h, abs_zero, Real.zero_rpow (by norm_num)]
  refine (hFB ρ _ _ hρm hρb hip hEk x).trans (le_of_eq ?_)
  have hQ3 : (Q ^ 3) ^ (4 / 9 : ℝ) = Q ^ (4 / 3 : ℝ) := by
    rw [show (Q ^ 3) = Q ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul hQ]
    norm_num
  have e : (M₀ * cBallVol Q) ^ (4 / 9 : ℝ) = (M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Q ^ (4 / 3 : ℝ) := by
    rw [cBallVol_eq hQ, show M₀ * (Q ^ 3 * cBallVol 1) = (M₀ * cBallVol 1) * Q ^ 3 by ring,
      Real.mul_rpow (mul_nonneg hM₀ (cBallVol_nonneg 1)) (pow_nonneg hQ 3), hQ3]
  rw [e]
  ring

theorem one_le_log_of_four_le {Q : ℝ} (hQ : 4 ≤ Q) : 1 ≤ log Q := by
  have h4 : 1 < log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  linarith [Real.log_le_log (by norm_num) hQ]

/-- **(4.51)**: with `P = Q^{4/11}` and `R = Q^{16/33} (ln Q)^{-1/2}`, the right side of the window
estimate on a window of length `Δ ≤ h = (8κ)⁻¹ Q^{-32/33}` is `≤ c_w h Q^{16/33} (ln Q)^{1/2}`. -/
theorem window_rhs_le {Q κ C₀ M₀ Ek Δ : ℝ} (hQ : 4 ≤ Q) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀)
    (hM₀ : 0 ≤ M₀) (hEk : 0 ≤ Ek) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ (4 * (2 * κ))⁻¹ * Q ^ (-(32 / 33 : ℝ))) :
    Δ * (C₀ * (2 * M₀ * cBallVol (2 * Q ^ (4 / 11 : ℝ))) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ)) +
      1 / (4 * π) * (Δ * (2 * (32 * π ^ 2 * M₀ * (Q ^ (16 / 33 : ℝ) / √(log Q)) *
        log (4 * Q / Q ^ (4 / 11 : ℝ)))) + 8 * π * Ek / (3 * (Q ^ (16 / 33 : ℝ) / √(log Q)))) ≤
    (C₀ * (16 * M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) + 32 * π * M₀ +
        16 / 3 * Ek * κ) * ((4 * (2 * κ))⁻¹ * Q ^ (-(32 / 33 : ℝ))) *
      (Q ^ (16 / 33 : ℝ) * √(log Q)) := by
  have hQ0 : 0 < Q := by linarith
  set h := (4 * (2 * κ))⁻¹ * Q ^ (-(32 / 33 : ℝ)) with hh
  set q := Q ^ (16 / 33 : ℝ) with hq
  set L := log Q with hLdef
  set sL := √L with hsL
  have hq0 : 0 < q := by positivity
  have hL1 : 1 ≤ L := one_le_log_of_four_le hQ
  have hsL1 : 1 ≤ sL := by rw [hsL]; exact Real.one_le_sqrt.2 hL1
  have hsLsq : sL * sL = L := Real.mul_self_sqrt (by linarith)
  have hh0 : 0 ≤ h := by positivity
  -- `h q² = (8κ)⁻¹`
  have hqq : Q ^ (-(32 / 33 : ℝ)) * (q * q) = 1 := by
    rw [hq, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num
  have h8 : 8 * κ * h = Q ^ (-(32 / 33 : ℝ)) := by
    rw [hh]; field_simp; ring
  have hinvq : q⁻¹ = 8 * κ * h * q := by
    rw [h8]; exact (eq_inv_of_mul_eq_one_left (by rw [mul_assoc]; exact hqq)).symm
  -- term 1
  have hP3 : (2 * M₀ * cBallVol (2 * Q ^ (4 / 11 : ℝ))) ^ (4 / 9 : ℝ) =
      (16 * M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * q := by
    rw [cBallVol_eq (by positivity), mul_pow,
      show 2 * M₀ * (2 ^ 3 * (Q ^ (4 / 11 : ℝ)) ^ 3 * cBallVol 1) =
        (16 * M₀ * cBallVol 1) * (Q ^ (4 / 11 : ℝ)) ^ 3 by ring,
      Real.mul_rpow (by have := cBallVol_nonneg 1; positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le, ← Real.rpow_mul hQ0.le, hq]
    norm_num
  set g₁ := C₀ * (16 * M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) with hg₁
  have hg₁0 : 0 ≤ g₁ := by
    have := cBallVol_nonneg 1; positivity
  have t1 : Δ * (C₀ * (2 * M₀ * cBallVol (2 * Q ^ (4 / 11 : ℝ))) ^ (4 / 9 : ℝ) *
      Ek ^ (1 / 3 : ℝ)) ≤ g₁ * h * (q * sL) := by
    rw [hP3, show C₀ * ((16 * M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * q) * Ek ^ (1 / 3 : ℝ) = g₁ * q by
      rw [hg₁]; ring]
    have h0 : g₁ * q ≤ g₁ * q * sL := le_mul_of_one_le_right (by positivity) hsL1
    have h1 : Δ * (g₁ * q) ≤ h * (g₁ * q) := mul_le_mul_of_nonneg_right hΔ (by positivity)
    have h2 : h * (g₁ * q) ≤ h * (g₁ * q * sL) := mul_le_mul_of_nonneg_left h0 hh0
    calc Δ * (g₁ * q) ≤ h * (g₁ * q * sL) := h1.trans h2
      _ = g₁ * h * (q * sL) := by ring
  -- term 2
  have hlog : log (4 * Q / Q ^ (4 / 11 : ℝ)) ≤ 2 * L := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hQ0.ne',
      Real.log_rpow hQ0]
    have : log 4 ≤ L := Real.log_le_log (by norm_num) hQ
    have : 0 ≤ L := by linarith
    nlinarith
  have hRlog : q / sL * log (4 * Q / Q ^ (4 / 11 : ℝ)) ≤ 2 * (q * sL) := by
    have hsL0 : 0 < sL := by linarith
    calc q / sL * log (4 * Q / Q ^ (4 / 11 : ℝ)) ≤ q / sL * (2 * L) := by gcongr
      _ = 2 * (q * sL) := by rw [← hsLsq]; field_simp
  have t2 : 1 / (4 * π) * (Δ * (2 * (32 * π ^ 2 * M₀ * (q / sL) *
      log (4 * Q / Q ^ (4 / 11 : ℝ))))) ≤ 32 * π * M₀ * h * (q * sL) := by
    have e : 1 / (4 * π) * (Δ * (2 * (32 * π ^ 2 * M₀ * (q / sL) *
        log (4 * Q / Q ^ (4 / 11 : ℝ))))) =
        16 * π * M₀ * Δ * (q / sL * log (4 * Q / Q ^ (4 / 11 : ℝ))) := by
      field_simp; ring
    rw [e]
    have h1 : 16 * π * M₀ * Δ * (q / sL * log (4 * Q / Q ^ (4 / 11 : ℝ))) ≤
        16 * π * M₀ * Δ * (2 * (q * sL)) := by
      gcongr
    have h2 : 16 * π * M₀ * Δ * (2 * (q * sL)) ≤ 16 * π * M₀ * h * (2 * (q * sL)) := by
      gcongr
    linarith
  -- term 3
  have t3 : 1 / (4 * π) * (8 * π * Ek / (3 * (q / sL))) = 16 / 3 * Ek * κ * h * (q * sL) := by
    have e : 1 / (4 * π) * (8 * π * Ek / (3 * (q / sL))) = 2 / 3 * Ek * sL * q⁻¹ := by
      field_simp; ring
    rw [e, hinvq]; ring
  calc _ = Δ * (C₀ * (2 * M₀ * cBallVol (2 * Q ^ (4 / 11 : ℝ))) ^ (4 / 9 : ℝ) *
          Ek ^ (1 / 3 : ℝ)) + 1 / (4 * π) * (Δ * (2 * (32 * π ^ 2 * M₀ * (q / sL) *
          log (4 * Q / Q ^ (4 / 11 : ℝ))))) +
          1 / (4 * π) * (8 * π * Ek / (3 * (q / sL))) := by ring
    _ ≤ g₁ * h * (q * sL) + 32 * π * M₀ * h * (q * sL) + 16 / 3 * Ek * κ * h * (q * sL) := by
        rw [t3]; linarith
    _ = _ := by ring

end TerminalFieldCoulomb.Glassey
