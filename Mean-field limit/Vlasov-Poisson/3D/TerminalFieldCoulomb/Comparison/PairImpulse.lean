import Mathlib
import TerminalFieldCoulomb.Comparison.Flux

/-!
# `pair_impulse#direct-holder` (supporting estimate, the corresponding source passage)

The "direct Hölder on both labels" route to `eq:pairimpulse`.  With `H₂` the two-label marginal
(any measurable function; in the source the marginal density of the auxiliary process) and
`M₂ = ‖P₂ H₂‖_q`:

* `∫ (1 + |v₁|) |K_L(x₁ - x₂)| |H₂| ≤ C κ M₂`;
* rank-one: `∫ |v|² |H₁| ≤ C M₁`, using `2p ≤ 8/3` and
  `∫_{ℝ⁶}(1 + |z|^{8/3})(1+|z|²)^{-8} dz < ∞`.

With the ordinary bound `M₂ ≤ 2 B_*² (1+R)^{16}` of `eq:ordinary` (`lem_comparison`, not part
of this node) this is `eq:pairimpulse`.
-/

namespace TerminalFieldCoulomb.Comparison

open MeasureTheory
open scoped ENNReal

theorem finrank_phase : Module.finrank ℝ Phase = 6 := by
  have h := (WithLp.linearEquiv 2 ℝ (Space × Space)).finrank_eq
  rw [Module.finrank_prod] at h
  simp [Space, finrank_euclideanSpace] at h
  exact h

/-- `∫ (1 + |z|)^{8/3} σ(z) dz`, finite. -/
noncomputable def cMom : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal ((1 + ‖z‖) ^ (8 / 3 : ℝ) * sigmaW z)

theorem cMom_lt_top : cMom < ⊤ := by
  have hint : Integrable (fun z : Phase => 2 ^ 8 * (1 + ‖z‖) ^ (-(40 / 3 : ℝ))) (volume : Measure Phase) :=
    (integrable_one_add_norm (by rw [finrank_phase]; norm_num)).const_mul _
  have hle : ∀ z : Phase, (1 + ‖z‖) ^ (8 / 3 : ℝ) * sigmaW z ≤ 2 ^ 8 * (1 + ‖z‖) ^ (-(40 / 3 : ℝ)) := by
    intro z
    have hpos : 0 < 1 + ‖z‖ := by positivity
    have h1 : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖z‖)]
    have h2 : ((1 + ‖z‖) ^ 2) ^ 8 ≤ 2 ^ 8 * (1 + ‖z‖ ^ 2) ^ 8 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 _
    have hσ : sigmaW z ≤ 2 ^ 8 * (1 + ‖z‖) ^ (-(16 : ℝ)) := by
      have e : (1 + ‖z‖) ^ (-(16 : ℝ)) = 1 / (((1 + ‖z‖) ^ 2) ^ 8) := by
        rw [Real.rpow_neg hpos.le, ← pow_mul, one_div]; norm_num
      rw [e]; unfold sigmaW
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (1 + ‖z‖) ^ (8 / 3 : ℝ) * sigmaW z
        ≤ (1 + ‖z‖) ^ (8 / 3 : ℝ) * (2 ^ 8 * (1 + ‖z‖) ^ (-(16 : ℝ))) :=
          mul_le_mul_of_nonneg_left hσ (by positivity)
      _ = 2 ^ 8 * (1 + ‖z‖) ^ (-(40 / 3 : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hpos]; norm_num
  unfold cMom
  calc ∫⁻ z : Phase, ENNReal.ofReal ((1 + ‖z‖) ^ (8 / 3 : ℝ) * sigmaW z)
      ≤ ∫⁻ z : Phase, ENNReal.ofReal (2 ^ 8 * (1 + ‖z‖) ^ (-(40 / 3 : ℝ))) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hle z)
    _ < ⊤ := hint.lintegral_lt_top

/-- The real moment constant `max {1, ∫(1+|z|)^{8/3} σ}`. -/
noncomputable def momConst : ℝ := max 1 cMom.toReal

theorem one_le_momConst : 1 ≤ momConst := le_max_left _ _

theorem cMom_le_momConst : cMom ≤ ENNReal.ofReal momConst :=
  calc cMom = ENNReal.ofReal cMom.toReal := (ENNReal.ofReal_toReal cMom_lt_top.ne).symm
    _ ≤ ENNReal.ofReal momConst := ENNReal.ofReal_le_ofReal (le_max_right _ _)

theorem norm_vel_le (z : Phase) : ‖z.vel‖ ≤ ‖z‖ := by
  have := norm_sq_phase z
  nlinarith [norm_nonneg z.vel, norm_nonneg z.pos, norm_nonneg z, sq_nonneg ‖z.pos‖,
    sq_nonneg (‖z‖ - ‖z.vel‖)]

theorem lintegral_sigma_mom_le {p : ℝ} (hp1 : 1 ≤ p) (g : Phase → ℝ≥0∞)
    (hg : ∀ z, g z ^ p ≤ ENNReal.ofReal ((1 + ‖z‖) ^ (8 / 3 : ℝ))) :
    ∫⁻ z, g z ^ p * ENNReal.ofReal (sigmaW z) ≤ ENNReal.ofReal momConst ^ p := by
  calc ∫⁻ z, g z ^ p * ENNReal.ofReal (sigmaW z)
      ≤ ∫⁻ z : Phase, ENNReal.ofReal ((1 + ‖z‖) ^ (8 / 3 : ℝ) * sigmaW z) := by
        refine lintegral_mono fun z => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (hg z) le_rfl
    _ = cMom := rfl
    _ ≤ ENNReal.ofReal momConst := cMom_le_momConst
    _ ≤ ENNReal.ofReal momConst ^ p := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [one_le_momConst]) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le one_le_momConst hp1)

theorem g1_rpow_le {p : ℝ} (hp : p ≤ 8 / 3) (hp0 : 0 ≤ p) (z : Phase) :
    ENNReal.ofReal (1 + ‖z.vel‖) ^ p ≤ ENNReal.ofReal ((1 + ‖z‖) ^ (8 / 3 : ℝ)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + ‖z.vel‖) ^ p ≤ (1 + ‖z‖) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith [norm_vel_le z]) hp0
    _ ≤ (1 + ‖z‖) ^ (8 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) hp

theorem g2_rpow_le {p : ℝ} (hp : p ≤ 4 / 3) (hp0 : 0 ≤ p) (z : Phase) :
    ENNReal.ofReal (‖z.vel‖ ^ 2) ^ p ≤ ENNReal.ofReal ((1 + ‖z‖) ^ (8 / 3 : ℝ)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖z.vel‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    nlinarith [norm_vel_le z, norm_nonneg z.vel, norm_nonneg z]
  calc (‖z.vel‖ ^ 2) ^ p ≤ ((1 + ‖z‖) ^ 2) ^ p := Real.rpow_le_rpow (by positivity) h1 hp0
    _ = (1 + ‖z‖) ^ (2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (1 + ‖z‖) ^ (8 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)

section Main

variable {N : ℕ} {G : Space → ℝ}

theorem phase_append_zero_two (Z0 : Fin 0 → Phase) (W : Fin 2 → Phase) :
    (Fin.append Z0 W : Fin (0 + 2) → Phase) = W := by
  funext i
  rw [Fin.append_left_nil Z0 W rfl]
  rfl

theorem phase_append_zero_one (Z0 : Fin 0 → Phase) (W : Fin 1 → Phase) :
    (Fin.append Z0 W : Fin (0 + 1) → Phase) = W := by
  funext i
  rw [Fin.append_left_nil Z0 W rfl]
  rfl

theorem weightP_fin_zero (Z0 : Fin 0 → Phase) : weightP N G Z0 = 1 := by
  simp [weightP]

/-- **`pair_impulse#direct-holder`**: direct Hölder on both labels.
`∫ (1 + |v₁|)|K_L(x₁ - x₂)| |H₂| ≤ C κ M₂`, `M₂ = ‖P₂ H₂‖_q`, with
`C = fluxConst · momConst` an absolute constant. -/
theorem pair_impulse_direct_holder (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {a p q : ℝ}
    (ha : 0 < a) (hpq : p.HolderConjugate q) (hq : 4 ≤ q) (KL : Space → Space)
    (hKLm : Measurable KL)
    (hKL : ∀ x : Space, x ≠ 0 → ‖KL x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0)
    (H₂ : (Fin 2 → Phase) → ℝ) (hH : Measurable H₂) :
    ∫⁻ W : Fin 2 → Phase, ENNReal.ofReal (1 + ‖(W 0).vel‖) * ‖KL ((W 0).pos - (W 1).pos)‖ₑ *
        ‖H₂ W‖ₑ ≤
      ENNReal.ofReal (fluxConst * momConst * kappa a q) *
        eLpNorm (fun W : Fin 2 → Phase => weightP N G W * H₂ W) (ENNReal.ofReal q) volume := by
  obtain ⟨hp1, hp43, -, -⟩ := holder_facts hpq hq
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 ≤ kappa a q := Real.rpow_nonneg ha.le _
  set Z0 : Fin 0 → Phase := fun i => i.elim0 with hZ0
  set B : (Fin 2 → Phase) → ℝ := fun W => (1 + ‖(W 0).vel‖) * ‖KL ((W 0).pos - (W 1).pos)‖ with hB
  have hBm : Measurable B := by
    have h1 : Measurable fun W : Fin 2 → Phase => (W 0).vel :=
      measurable_vel.comp (measurable_pi_apply 0)
    have h2 : Measurable fun W : Fin 2 → Phase => KL ((W 0).pos - (W 1).pos) :=
      hKLm.comp ((measurable_pos.comp (measurable_pi_apply 0)).sub
        (measurable_pos.comp (measurable_pi_apply 1)))
    exact (measurable_const.add h1.norm).mul h2.norm
  have hL := lintegral_holder (N := N) hG hGm hpq Z0 H₂ hH B hBm
  simp_rw [phase_append_zero_two, weightP_fin_zero, enorm_one] at hL
  have hhc : holderConst p B ≤
      ENNReal.ofReal 1 * ENNReal.ofReal momConst *
        (ENNReal.ofReal (kappa a q) * fluxConstE) := by
    refine holderConst_conv2_kappa ha hpq hq B (ENNReal.ofReal 1)
      (fun z => ENNReal.ofReal (1 + ‖z.vel‖))
      (ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_vel.norm)))
      (fun y => ‖KL y‖ₑ) hKLm.enorm (lintegral_localKernel_le_kappa ha hpq hq KL hKL)
      (lintegral_sigma_mom_le hp1.le _ (fun z => g1_rpow_le (by linarith) hp0.le z)) ?_
    intro W
    simp only [hB, ENNReal.ofReal_one, one_mul]
    have h : 0 ≤ 1 + ‖(W 0).vel‖ := by positivity
    rw [enorm_mul, enorm_norm, Real.enorm_of_nonneg h]
  have hm : eLpNorm (fun W : Fin 2 → Phase => weightP N G W * H₂ W) (ENNReal.ofReal q) volume =
      (∫⁻ W : Fin 2 → Phase, ‖weightP N G W * H₂ W‖ₑ ^ q) ^ (1 / q) := by
    have hq0 : 0 < q := by linarith
    have := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := volume)
      (f := fun W : Fin 2 → Phase => weightP N G W * H₂ W)
      (by simpa using hq0) ENNReal.ofReal_ne_top
        ((measurable_weightP hGm).mul hH).aestronglyMeasurable
    rwa [ENNReal.toReal_ofReal hq0.le] at this
  rw [hm]
  calc ∫⁻ W : Fin 2 → Phase, ENNReal.ofReal (1 + ‖(W 0).vel‖) * ‖KL ((W 0).pos - (W 1).pos)‖ₑ *
        ‖H₂ W‖ₑ
      = ∫⁻ W : Fin 2 → Phase, 1 * (‖H₂ W‖ₑ * ‖B W‖ₑ) := by
        refine lintegral_congr fun W => ?_
        simp only [hB]
        have h : 0 ≤ 1 + ‖(W 0).vel‖ := by positivity
        rw [enorm_mul, enorm_norm, Real.enorm_of_nonneg h]; ring
    _ ≤ holderConst p B * (∫⁻ W : Fin 2 → Phase, ‖weightP N G W * H₂ W‖ₑ ^ q) ^ (1 / q) := hL
    _ ≤ _ := by
        refine le_trans (mul_le_mul' hhc le_rfl) ?_
        have e : ENNReal.ofReal 1 * ENNReal.ofReal momConst *
            (ENNReal.ofReal (kappa a q) * fluxConstE) =
            ENNReal.ofReal (fluxConst * momConst * kappa a q) := by
          have h1 : 0 ≤ fluxConst * momConst := mul_nonneg fluxConst_nonneg (by linarith [one_le_momConst])
          rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul fluxConst_nonneg, ofReal_fluxConst]
          simp; ring
        rw [e, mul_comm]

/-- **Rank-one estimate**: `∫ |v|² |H₁| ≤ C M₁`, `M₁ = ‖P₁ H₁‖_q`, `C = momConst`
(uses `2p ≤ 8/3` and `∫_{ℝ⁶}(1+|z|^{8/3})(1+|z|²)^{-8} < ∞`). -/
theorem rank_one_second_moment (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) (H₁ : (Fin 1 → Phase) → ℝ) (hH : Measurable H₁) :
    ∫⁻ W : Fin 1 → Phase, ENNReal.ofReal (‖(W 0).vel‖ ^ 2) * ‖H₁ W‖ₑ ≤
      ENNReal.ofReal momConst *
        eLpNorm (fun W : Fin 1 → Phase => weightP N G W * H₁ W) (ENNReal.ofReal q) volume := by
  obtain ⟨hp1, hp43, -, -⟩ := holder_facts hpq hq
  have hp0 : 0 < p := by linarith
  set Z0 : Fin 0 → Phase := fun i => i.elim0 with hZ0
  set B : (Fin 1 → Phase) → ℝ := fun W => ‖(W 0).vel‖ ^ 2 with hB
  have hBm : Measurable B :=
    ((measurable_vel.comp (measurable_pi_apply 0)).norm).pow_const 2
  have hL := lintegral_holder (N := N) hG hGm hpq Z0 H₁ hH B hBm
  simp_rw [phase_append_zero_one, weightP_fin_zero, enorm_one] at hL
  have hhc : holderConst p B ≤ ENNReal.ofReal 1 * ENNReal.ofReal momConst := by
    refine holderConst_conv1_D hp0 B (ENNReal.ofReal 1) (fun z => ENNReal.ofReal (‖z.vel‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((measurable_vel.norm).pow_const 2))
      (lintegral_sigma_mom_le hp1.le _ (fun z => g2_rpow_le hp43 hp0.le z)) ?_
    intro W
    simp only [hB, ENNReal.ofReal_one, one_mul]
    have h : 0 ≤ ‖(W 0).vel‖ ^ 2 := by positivity
    rw [Real.enorm_of_nonneg h]
  have hm : eLpNorm (fun W : Fin 1 → Phase => weightP N G W * H₁ W) (ENNReal.ofReal q) volume =
      (∫⁻ W : Fin 1 → Phase, ‖weightP N G W * H₁ W‖ₑ ^ q) ^ (1 / q) := by
    have hq0 : 0 < q := by linarith
    have := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := volume)
      (f := fun W : Fin 1 → Phase => weightP N G W * H₁ W)
      (by simpa using hq0) ENNReal.ofReal_ne_top
        ((measurable_weightP hGm).mul hH).aestronglyMeasurable
    rwa [ENNReal.toReal_ofReal hq0.le] at this
  rw [hm]
  calc ∫⁻ W : Fin 1 → Phase, ENNReal.ofReal (‖(W 0).vel‖ ^ 2) * ‖H₁ W‖ₑ
      = ∫⁻ W : Fin 1 → Phase, 1 * (‖H₁ W‖ₑ * ‖B W‖ₑ) := by
        refine lintegral_congr fun W => ?_
        simp only [hB]
        have h : 0 ≤ ‖(W 0).vel‖ ^ 2 := by positivity
        rw [Real.enorm_of_nonneg h]; ring
    _ ≤ holderConst p B * (∫⁻ W : Fin 1 → Phase, ‖weightP N G W * H₁ W‖ₑ ^ q) ^ (1 / q) := hL
    _ ≤ _ := by
        refine le_trans (mul_le_mul' hhc le_rfl) ?_
        rw [ENNReal.ofReal_one, one_mul, mul_comm]

end Main

end TerminalFieldCoulomb.Comparison
