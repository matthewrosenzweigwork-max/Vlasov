import Mathlib
import TerminalFieldCoulomb.Comparison.OperatorBound
import TerminalFieldCoulomb.Comparison.KernelLp
import TerminalFieldCoulomb.Comparison.PhaseIntegrals

/-!
# `eq:allflux` (supporting estimate `cmp_operator_bound`, the corresponding source passage)

The four flux bounds
`‖J_i‖_{q,k} ≤ C κ M_{k+1}`, `‖S_1‖_{q,k} ≤ C k κ A_1 M_{k+1}`, `‖S_2‖_{q,k} ≤ C N κ D M_{k+2}`,
`‖S_3‖_{q,k} ≤ C N b D M_{k+1}`, with `‖F‖_{q,k} = ‖P_k F‖_q`, derived from `eq:operatorbound`
(`operator_bound`) and the `L^p` bound `‖K_L‖_p ≤ 12π κ`.
-/

namespace TerminalFieldCoulomb.Comparison

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- The absolute constant `12π · max {1, ∫ (1+|v|²)^{-8} dv}` (an `ℝ≥0∞` number). -/
noncomputable def fluxConstE : ℝ≥0∞ := ENNReal.ofReal (12 * Real.pi) * max 1 cSigma

theorem fluxConstE_ne_top : fluxConstE ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (max_lt (by simp) cSigma_lt_top).ne

/-- The absolute constant of `eq:allflux`, as a real number. -/
noncomputable def fluxConst : ℝ := fluxConstE.toReal

theorem ofReal_fluxConst : ENNReal.ofReal fluxConst = fluxConstE :=
  ENNReal.ofReal_toReal fluxConstE_ne_top

theorem fluxConst_nonneg : 0 ≤ fluxConst := ENNReal.toReal_nonneg

theorem cSigma_rpow_le {p : ℝ} (hp : 1 ≤ p) : cSigma ^ (1 / p) ≤ max 1 cSigma := by
  have h1 : 1 ≤ max 1 cSigma := le_max_left _ _
  calc cSigma ^ (1 / p) ≤ (max 1 cSigma) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (le_max_right _ _) (by positivity)
    _ ≤ (max 1 cSigma) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le h1 (by rw [div_le_one (by linarith)]; exact hp)
    _ = _ := ENNReal.rpow_one _

/-- From an `L^p` bound on the radial kernel to the one-block Hölder constant. -/
theorem holderConst_conv1_kappa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {a p q : ℝ} (ha : 0 < a) (hpq : p.HolderConjugate q)
    (hq : 4 ≤ q) (B : (Fin 1 → Phase) → E) (c : ℝ≥0∞) (k : Space → ℝ≥0∞) (hk : Measurable k)
    (hkint : ∫⁻ y, k y ^ p ≤ ENNReal.ofReal ((12 * Real.pi * kappa a q) ^ p))
    (hB : ∀ W, ‖B W‖ₑ ≤ c * k (W 0).pos) :
    holderConst p B ≤ c * (ENNReal.ofReal (kappa a q) * fluxConstE) := by
  obtain ⟨hp1, -, -, -⟩ := holder_facts hpq hq
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 ≤ kappa a q := Real.rpow_nonneg ha.le _
  refine (holderConst_conv1 hp0 B c k hk hB).trans ?_
  gcongr
  calc ((∫⁻ y, k y ^ p) * cSigma) ^ (1 / p)
      ≤ (ENNReal.ofReal ((12 * Real.pi * kappa a q) ^ p) * cSigma) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (mul_le_mul' hkint le_rfl) (by positivity)
    _ = ENNReal.ofReal (12 * Real.pi * kappa a q) * cSigma ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (12 * Real.pi * kappa a q) * max 1 cSigma :=
        mul_le_mul' le_rfl (cSigma_rpow_le hp1.le)
    _ = ENNReal.ofReal (kappa a q) * fluxConstE := by
        rw [fluxConstE, mul_comm (12 * Real.pi) (kappa a q), ENNReal.ofReal_mul hκ0]
        ring

/-- Two-block version: kernel dominated by `c · g(z) · k(y - y')`, with `‖g‖_{L^p(σ)} ≤ D`. -/
theorem holderConst_conv2_kappa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {a p q D : ℝ} (ha : 0 < a) (hpq : p.HolderConjugate q)
    (hq : 4 ≤ q) (B : (Fin 2 → Phase) → E) (c : ℝ≥0∞) (g : Phase → ℝ≥0∞) (hg : Measurable g)
    (k : Space → ℝ≥0∞) (hk : Measurable k)
    (hkint : ∫⁻ y, k y ^ p ≤ ENNReal.ofReal ((12 * Real.pi * kappa a q) ^ p))
    (hD : ∫⁻ z, g z ^ p * ENNReal.ofReal (sigmaW z) ≤ ENNReal.ofReal D ^ p)
    (hB : ∀ W, ‖B W‖ₑ ≤ c * g (W 0) * k ((W 0).pos - (W 1).pos)) :
    holderConst p B ≤ c * ENNReal.ofReal D * (ENNReal.ofReal (kappa a q) * fluxConstE) := by
  obtain ⟨hp1, -, -, -⟩ := holder_facts hpq hq
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 ≤ kappa a q := Real.rpow_nonneg ha.le _
  refine (holderConst_conv2 hp0 B c g hg k hk hB).trans ?_
  have h1 : (∫⁻ z, g z ^ p * ENNReal.ofReal (sigmaW z)) ^ (1 / p) ≤ ENNReal.ofReal D := by
    calc (∫⁻ z, g z ^ p * ENNReal.ofReal (sigmaW z)) ^ (1 / p) ≤ (ENNReal.ofReal D ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hD (by positivity)
      _ = ENNReal.ofReal D := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have h2 : ((∫⁻ y, k y ^ p) * cSigma) ^ (1 / p) ≤ ENNReal.ofReal (kappa a q) * fluxConstE := by
    calc ((∫⁻ y, k y ^ p) * cSigma) ^ (1 / p)
        ≤ (ENNReal.ofReal ((12 * Real.pi * kappa a q) ^ p) * cSigma) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (mul_le_mul' hkint le_rfl) (by positivity)
      _ = ENNReal.ofReal (12 * Real.pi * kappa a q) * cSigma ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal (12 * Real.pi * kappa a q) * max 1 cSigma :=
          mul_le_mul' le_rfl (cSigma_rpow_le hp1.le)
      _ = ENNReal.ofReal (kappa a q) * fluxConstE := by
          rw [fluxConstE, mul_comm (12 * Real.pi) (kappa a q), ENNReal.ofReal_mul hκ0]
          ring
  exact mul_le_mul' (mul_le_mul' le_rfl h1) h2

/-- One-block version without kernel: `‖B W‖ ≤ c · g(z)`, `‖g‖_{L^p(σ)} ≤ D`. -/
theorem holderConst_conv1_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p D : ℝ} (hp0 : 0 < p) (B : (Fin 1 → Phase) → E)
    (c : ℝ≥0∞) (g : Phase → ℝ≥0∞) (hg : Measurable g)
    (hD : ∫⁻ z, g z ^ p * ENNReal.ofReal (sigmaW z) ≤ ENNReal.ofReal D ^ p)
    (hB : ∀ W, ‖B W‖ₑ ≤ c * g (W 0)) :
    holderConst p B ≤ c * ENNReal.ofReal D := by
  unfold holderConst
  have hσ : Measurable fun z : Phase => ENNReal.ofReal (sigmaW z) :=
    ENNReal.measurable_ofReal.comp measurable_sigmaW
  have hm : Measurable fun z : Phase => (c * g z) ^ p * ENNReal.ofReal (sigmaW z) :=
    ((measurable_const.mul hg).pow_const p).mul hσ
  have hm3 : Measurable fun z : Phase => g z ^ p * ENNReal.ofReal (sigmaW z) :=
    (hg.pow_const p).mul hσ
  calc (∫⁻ W : Fin 1 → Phase, ‖B W‖ₑ ^ p * ∏ l, ENNReal.ofReal (sigmaW (W l))) ^ (1 / p)
      ≤ (∫⁻ W : Fin 1 → Phase, (c * g (W 0)) ^ p * ENNReal.ofReal (sigmaW (W 0))) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun W => ?_) (by positivity)
        simp only [Fin.prod_univ_one]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hB W) hp0.le) le_rfl
    _ = (∫⁻ z : Phase, (c * g z) ^ p * ENNReal.ofReal (sigmaW z)) ^ (1 / p) := by
        rw [lintegral_fin_one (fun z : Phase => (c * g z) ^ p * ENNReal.ofReal (sigmaW z)) hm]
    _ = (c ^ p * ∫⁻ z : Phase, g z ^ p * ENNReal.ofReal (sigmaW z)) ^ (1 / p) := by
        have : ∀ z : Phase, (c * g z) ^ p * ENNReal.ofReal (sigmaW z) =
            c ^ p * (g z ^ p * ENNReal.ofReal (sigmaW z)) := by
          intro z; rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
        simp_rw [this]
        rw [lintegral_const_mul _ hm3]
    _ = c * (∫⁻ z : Phase, g z ^ p * ENNReal.ofReal (sigmaW z)) ^ (1 / p) := rpow_inv_mul hp0 _ _
    _ ≤ c * ENNReal.ofReal D := by
        refine mul_le_mul' le_rfl ?_
        calc (∫⁻ z : Phase, g z ^ p * ENNReal.ofReal (sigmaW z)) ^ (1 / p)
            ≤ (ENNReal.ofReal D ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hD (by positivity)
          _ = ENNReal.ofReal D := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

section FluxDefs

/-- `J_i(Z_k) = ((N-k)/N) ∫ K_L(x_i - y) w(z) H_{k+1}(Z_k, z) dz` (the corresponding source passage, `z = (y,u)`). -/
noncomputable def fluxJ (N : ℕ) (KL : Space → Space) (w : Phase → ℝ) {k : ℕ}
    (H : (Fin (k + 1) → Phase) → ℝ) (i : Fin k) (Z : Fin k → Phase) : Space :=
  (((N : ℝ) - k) / N) • ∫ W : Fin 1 → Phase,
    H (Fin.append Z W) • (w (W 0) • KL ((Z i).pos - (W 0).pos))

/-- `S_1(Z_k) = ((N-k)/N) Σ_{i≤k} ∫ K_L(y - x_i) · ∇_u w(z) H_{k+1}(Z_k, z) dz` (the corresponding source passage). -/
noncomputable def fluxS1 (N : ℕ) (KL : Space → Space) (gw : Phase → Space) {k : ℕ}
    (H : (Fin (k + 1) → Phase) → ℝ) (Z : Fin k → Phase) : ℝ :=
  (((N : ℝ) - k) / N) * ∑ i : Fin k, ∫ W : Fin 1 → Phase,
    H (Fin.append Z W) • inner ℝ (KL ((W 0).pos - (Z i).pos)) (gw (W 0))

/-- `S_2(Z_k) = ((N-k)(N-k-1)/N) ∫ K_L(y - y') · ∇_u w(z) w(z') H_{k+2}(Z_k, z, z') dz dz'` (the corresponding source passage). -/
noncomputable def fluxS2 (N : ℕ) (KL : Space → Space) (w : Phase → ℝ) (gw : Phase → Space) {k : ℕ}
    (H : (Fin (k + 2) → Phase) → ℝ) (Z : Fin k → Phase) : ℝ :=
  (((N : ℝ) - k) * ((N : ℝ) - k - 1) / N) * ∫ W : Fin 2 → Phase,
    H (Fin.append Z W) • (w (W 1) * inner ℝ (KL ((W 0).pos - (W 1).pos)) (gw (W 0)))

theorem coef_one_le {N k : ℕ} (hk : (k : ℝ) ≤ N) : |((N : ℝ) - k) / N| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hN, div_le_one hN, abs_le]
    constructor <;> nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem coef_two_le {N k : ℕ} (hk : (k : ℝ) ≤ N) :
    |((N : ℝ) - k) * ((N : ℝ) - k - 1) / N| ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
    have hk' : k ≤ N := by exact_mod_cast hk
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    rcases Nat.lt_or_ge k N with hlt | hge
    · have h1 : (1 : ℝ) ≤ (N : ℝ) - k := by
        have : k + 1 ≤ N := hlt
        have : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
        push_cast at this; linarith
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) - k),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) - k - 1)]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · have : k = N := le_antisymm hk' hge
      subst this
      simp
      positivity

end FluxDefs

section FluxBounds

variable {N : ℕ} {G : Space → ℝ}

theorem ennnorm_le_ofReal_of_abs_le {x C : ℝ} (h : |x| ≤ C) : ‖x‖ₑ ≤ ENNReal.ofReal C := by
  rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal h

theorem measurable_localKernel_lintegral {KL : Space → Space} {a p q : ℝ} (ha : 0 < a)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hKL : ∀ x : Space, x ≠ 0 → ‖KL x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0) (x : Space) :
    (∫⁻ y, ‖KL (x - y)‖ₑ ^ p ≤ ENNReal.ofReal ((12 * Real.pi * kappa a q) ^ p)) ∧
    (∫⁻ y, ‖KL (y - x)‖ₑ ^ p ≤ ENNReal.ofReal ((12 * Real.pi * kappa a q) ^ p)) := by
  have h := lintegral_localKernel_le_kappa ha hpq hq KL hKL
  constructor
  · rw [lintegral_sub_left_eq_self (fun y : Space => ‖KL y‖ₑ ^ p) x]; exact h
  · rw [lintegral_sub_right_eq_self (fun y : Space => ‖KL y‖ₑ ^ p) x]; exact h

/-- **`eq:allflux`, first bound**: `‖J_i‖_{q,k} ≤ C κ M_{k+1}`. -/
theorem flux_J_bound (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {a p q Cw : ℝ} (ha : 0 < a)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) (KL : Space → Space) (hKLm : Measurable KL)
    (hKL : ∀ x : Space, x ≠ 0 → ‖KL x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0)
    (w : Phase → ℝ) (hwm : Measurable w) (hw : ∀ z, |w z| ≤ Cw) {k : ℕ} (hk : (k : ℝ) ≤ N)
    (H : (Fin (k + 1) → Phase) → ℝ) (hH : Measurable H) (i : Fin k) :
    eLpNorm (fun Z : Fin k → Phase => weightP N G Z • fluxJ N KL w H i Z) (ENNReal.ofReal q)
        volume ≤
      ENNReal.ofReal (fluxConst * Cw * kappa a q) *
        eLpNorm (fun Z : Fin (k + 1) → Phase => weightP N G Z * H Z) (ENNReal.ofReal q) volume := by
  have hCw : 0 ≤ Cw := (abs_nonneg _).trans (hw 0)
  have hp0 : 0 < p := lt_trans one_pos hpq.lt
  set B : (Fin k → Phase) → (Fin 1 → Phase) → Space :=
    fun Z W => w (W 0) • KL ((Z i).pos - (W 0).pos) with hBdef
  have hBm : Measurable (Function.uncurry B) := by
    have h1 : Measurable fun x : (Fin k → Phase) × (Fin 1 → Phase) => w (x.2 0) :=
      hwm.comp ((measurable_pi_apply 0).comp measurable_snd)
    have h2 : Measurable fun x : (Fin k → Phase) × (Fin 1 → Phase) =>
        KL ((x.1 i).pos - (x.2 0).pos) :=
      hKLm.comp ((measurable_pos.comp ((measurable_pi_apply i).comp measurable_fst)).sub
        (measurable_pos.comp ((measurable_pi_apply 0).comp measurable_snd)))
    exact h1.smul h2
  have hop := operator_bound (N := N) hG hGm hpq H hH B hBm
  have hsup : (⨆ Z : Fin k → Phase, holderConst p (B Z)) ≤
      ENNReal.ofReal Cw * (ENNReal.ofReal (kappa a q) * fluxConstE) := by
    refine iSup_le fun Z => ?_
    refine holderConst_conv1_kappa ha hpq hq (B Z) (ENNReal.ofReal Cw)
      (fun y => ‖KL ((Z i).pos - y)‖ₑ) (hKLm.enorm.comp (measurable_const.sub measurable_id))
      (measurable_localKernel_lintegral ha hpq hq hKL _).1 ?_
    intro W
    simp only [hBdef, enorm_smul]
    exact mul_le_mul' (ennnorm_le_ofReal_of_abs_le (hw _)) le_rfl
  have e : (fun Z : Fin k → Phase => weightP N G Z • fluxJ N KL w H i Z) =
      fun Z => (((N : ℝ) - k) / N) • (weightP N G Z • ∫ W : Fin 1 → Phase,
        H (Fin.append Z W) • B Z W) := by
    funext Z; simp only [fluxJ, hBdef, smul_comm (weightP N G Z)]
  rw [e]
  have e2 : (fun Z : Fin k → Phase => (((N : ℝ) - k) / N) • (weightP N G Z • ∫ W : Fin 1 → Phase,
        H (Fin.append Z W) • B Z W)) = (((N : ℝ) - k) / N) • (fun Z : Fin k → Phase =>
        weightP N G Z • ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B Z W) := rfl
  rw [e2, eLpNorm_const_smul]
  have hβ : ‖(((N : ℝ) - k) / N)‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (coef_one_le hk)
  calc ‖(((N : ℝ) - k) / N)‖ₑ * eLpNorm (fun Z : Fin k → Phase =>
        weightP N G Z • ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B Z W) (ENNReal.ofReal q) volume
      ≤ 1 * (eLpNorm (fun Z : Fin (k + 1) → Phase => weightP N G Z * H Z) (ENNReal.ofReal q) volume *
          (ENNReal.ofReal Cw * (ENNReal.ofReal (kappa a q) * fluxConstE))) :=
        mul_le_mul' hβ (hop.trans (mul_le_mul' le_rfl hsup))
    _ = _ := by
        have hκ0 : 0 ≤ kappa a q := Real.rpow_nonneg ha.le _
        rw [one_mul, ENNReal.ofReal_mul (mul_nonneg fluxConst_nonneg hCw), ENNReal.ofReal_mul fluxConst_nonneg,
          ofReal_fluxConst]
        ring

/-- **`eq:allflux`, second bound**: `‖S_1‖_{q,k} ≤ C k κ A_1 M_{k+1}`, `A_1 ≥ sup ‖∇_u w‖`. -/
theorem flux_S1_bound (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {a p q A1 : ℝ} (ha : 0 < a)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) (KL : Space → Space) (hKLm : Measurable KL)
    (hKL : ∀ x : Space, x ≠ 0 → ‖KL x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0)
    (gw : Phase → Space) (hgwm : Measurable gw) (hgw : ∀ z, ‖gw z‖ ≤ A1) {k : ℕ}
    (hk : (k : ℝ) ≤ N) (H : (Fin (k + 1) → Phase) → ℝ) (hH : Measurable H) :
    eLpNorm (fun Z : Fin k → Phase => weightP N G Z * fluxS1 N KL gw H Z) (ENNReal.ofReal q)
        volume ≤
      ENNReal.ofReal (fluxConst * k * kappa a q * A1) *
        eLpNorm (fun Z : Fin (k + 1) → Phase => weightP N G Z * H Z) (ENNReal.ofReal q) volume := by
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hgw 0)
  have hp0 : 0 < p := lt_trans one_pos hpq.lt
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set B : (Fin k → Phase) → Fin k → (Fin 1 → Phase) → ℝ :=
    fun Z i W => inner ℝ (KL ((W 0).pos - (Z i).pos)) (gw (W 0)) with hBdef
  have hBm : ∀ i : Fin k, Measurable (Function.uncurry fun Z => B Z i) := by
    intro i
    have h1 : Measurable fun x : (Fin k → Phase) × (Fin 1 → Phase) =>
        KL ((x.2 0).pos - (x.1 i).pos) :=
      hKLm.comp ((measurable_pos.comp ((measurable_pi_apply 0).comp measurable_snd)).sub
        (measurable_pos.comp ((measurable_pi_apply i).comp measurable_fst)))
    have h2 : Measurable fun x : (Fin k → Phase) × (Fin 1 → Phase) => gw (x.2 0) :=
      hgwm.comp ((measurable_pi_apply 0).comp measurable_snd)
    exact h1.inner h2
  set M : ℝ≥0∞ := eLpNorm (fun Z : Fin (k + 1) → Phase => weightP N G Z * H Z)
    (ENNReal.ofReal q) volume with hM
  have hterm : ∀ i : Fin k, eLpNorm (fun Z : Fin k → Phase =>
      weightP N G Z * ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B Z i W) (ENNReal.ofReal q) volume ≤
      M * (ENNReal.ofReal A1 * (ENNReal.ofReal (kappa a q) * fluxConstE)) := by
    intro i
    have hop := operator_bound (N := N) hG hGm hpq H hH (fun Z => B Z i) (hBm i)
    refine le_trans hop (mul_le_mul' le_rfl ?_)
    refine iSup_le fun Z => ?_
    refine holderConst_conv1_kappa ha hpq hq (B Z i) (ENNReal.ofReal A1)
      (fun y => ‖KL (y - (Z i).pos)‖ₑ) (hKLm.enorm.comp (measurable_id.sub measurable_const))
      (measurable_localKernel_lintegral ha hpq hq hKL _).2 ?_
    intro W
    simp only [hBdef]
    calc ‖inner ℝ (KL ((W 0).pos - (Z i).pos)) (gw (W 0))‖ₑ
        ≤ ‖KL ((W 0).pos - (Z i).pos)‖ₑ * ‖gw (W 0)‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ ≤ ‖KL ((W 0).pos - (Z i).pos)‖ₑ * ENNReal.ofReal A1 :=
          mul_le_mul' le_rfl (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgw _))
      _ = _ := mul_comm _ _
  have e : (fun Z : Fin k → Phase => weightP N G Z * fluxS1 N KL gw H Z) =
      (((N : ℝ) - k) / N) • (∑ i : Fin k, fun Z : Fin k → Phase =>
        weightP N G Z * ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B Z i W) := by
    funext Z
    simp only [fluxS1, hBdef, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  rw [e, eLpNorm_const_smul]
  have hβ : ‖(((N : ℝ) - k) / N)‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (coef_one_le hk)
  have hsum := (eLpNorm_sum_le (μ := volume) (s := (Finset.univ : Finset (Fin k)))
    (f := fun (i : Fin k) (Z : Fin k → Phase) =>
      weightP N G Z * ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B Z i W) hq1)
  calc ‖(((N : ℝ) - k) / N)‖ₑ * eLpNorm (∑ i : Fin k, fun Z : Fin k → Phase =>
        weightP N G Z * ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B Z i W) (ENNReal.ofReal q) volume
      ≤ 1 * ∑ i : Fin k, M * (ENNReal.ofReal A1 * (ENNReal.ofReal (kappa a q) * fluxConstE)) :=
        mul_le_mul' hβ (hsum.trans (Finset.sum_le_sum fun i _ => hterm i))
    _ = _ := by
        have hκ0 : 0 ≤ kappa a q := Real.rpow_nonneg ha.le _
        have h1 : 0 ≤ fluxConst * k := mul_nonneg fluxConst_nonneg (Nat.cast_nonneg _)
        have h2 : 0 ≤ fluxConst * k * kappa a q := mul_nonneg h1 hκ0
        rw [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h1,
          ENNReal.ofReal_mul fluxConst_nonneg, ofReal_fluxConst, ENNReal.ofReal_natCast]
        ring

/-- **`eq:allflux`, third bound**: `‖S_2‖_{q,k} ≤ C N κ D M_{k+2}` where `D ≥ ‖∇_u w‖_{L^p(σ)}`
(given as `∫ ‖∇_u w‖^p σ ≤ D^p`) and `|w| ≤ C_w`. -/
theorem flux_S2_bound (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {a p q Cw D : ℝ} (ha : 0 < a)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) (KL : Space → Space) (hKLm : Measurable KL)
    (hKL : ∀ x : Space, x ≠ 0 → ‖KL x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0)
    (w : Phase → ℝ) (hwm : Measurable w) (hw : ∀ z, |w z| ≤ Cw)
    (gw : Phase → Space) (hgwm : Measurable gw)
    (hD : ∫⁻ z, ‖gw z‖ₑ ^ p * ENNReal.ofReal (sigmaW z) ≤ ENNReal.ofReal D ^ p) {k : ℕ}
    (hk : (k : ℝ) ≤ N) (H : (Fin (k + 2) → Phase) → ℝ) (hH : Measurable H) :
    eLpNorm (fun Z : Fin k → Phase => weightP N G Z * fluxS2 N KL w gw H Z) (ENNReal.ofReal q)
        volume ≤
      ENNReal.ofReal (N * fluxConst * Cw * kappa a q * D) *
        eLpNorm (fun Z : Fin (k + 2) → Phase => weightP N G Z * H Z) (ENNReal.ofReal q) volume := by
  have hCw : 0 ≤ Cw := (abs_nonneg _).trans (hw 0)
  have hp0 : 0 < p := lt_trans one_pos hpq.lt
  have hκ0 : 0 ≤ kappa a q := Real.rpow_nonneg ha.le _
  set B : (Fin 2 → Phase) → ℝ :=
    fun W => w (W 1) * inner ℝ (KL ((W 0).pos - (W 1).pos)) (gw (W 0)) with hBdef
  have hBm : Measurable (Function.uncurry fun (_ : Fin k → Phase) => B) := by
    have h1 : Measurable fun x : (Fin k → Phase) × (Fin 2 → Phase) => w (x.2 1) :=
      hwm.comp ((measurable_pi_apply 1).comp measurable_snd)
    have h2 : Measurable fun x : (Fin k → Phase) × (Fin 2 → Phase) =>
        KL ((x.2 0).pos - (x.2 1).pos) :=
      hKLm.comp ((measurable_pos.comp ((measurable_pi_apply 0).comp measurable_snd)).sub
        (measurable_pos.comp ((measurable_pi_apply 1).comp measurable_snd)))
    have h3 : Measurable fun x : (Fin k → Phase) × (Fin 2 → Phase) => gw (x.2 0) :=
      hgwm.comp ((measurable_pi_apply 0).comp measurable_snd)
    exact h1.mul (h2.inner h3)
  have hop := operator_bound (N := N) hG hGm hpq H hH (fun _ => B) hBm
  have hsup : (⨆ _Z : Fin k → Phase, holderConst p B) ≤
      ENNReal.ofReal Cw * ENNReal.ofReal D * (ENNReal.ofReal (kappa a q) * fluxConstE) := by
    refine iSup_le fun _ => ?_
    refine holderConst_conv2_kappa ha hpq hq B (ENNReal.ofReal Cw) (fun z => ‖gw z‖ₑ)
      hgwm.enorm (fun y => ‖KL y‖ₑ) hKLm.enorm
      (lintegral_localKernel_le_kappa ha hpq hq KL hKL) hD ?_
    intro W
    simp only [hBdef]
    calc ‖w (W 1) * inner ℝ (KL ((W 0).pos - (W 1).pos)) (gw (W 0))‖ₑ
        = ‖w (W 1)‖ₑ * ‖inner ℝ (KL ((W 0).pos - (W 1).pos)) (gw (W 0))‖ₑ := enorm_mul _ _
      _ ≤ ENNReal.ofReal Cw * (‖KL ((W 0).pos - (W 1).pos)‖ₑ * ‖gw (W 0)‖ₑ) := by
          refine mul_le_mul' (ennnorm_le_ofReal_of_abs_le (hw _)) ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ = _ := by ring
  have e : (fun Z : Fin k → Phase => weightP N G Z * fluxS2 N KL w gw H Z) =
      (((N : ℝ) - k) * ((N : ℝ) - k - 1) / N) • (fun Z : Fin k → Phase =>
        weightP N G Z • ∫ W : Fin 2 → Phase, H (Fin.append Z W) • B W) := by
    funext Z
    simp only [fluxS2, hBdef, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, eLpNorm_const_smul]
  have hβ : ‖(((N : ℝ) - k) * ((N : ℝ) - k - 1) / N)‖ₑ ≤ (N : ℝ≥0∞) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (coef_two_le hk)
  calc ‖(((N : ℝ) - k) * ((N : ℝ) - k - 1) / N)‖ₑ * eLpNorm (fun Z : Fin k → Phase =>
        weightP N G Z • ∫ W : Fin 2 → Phase, H (Fin.append Z W) • B W) (ENNReal.ofReal q) volume
      ≤ (N : ℝ≥0∞) * (eLpNorm (fun Z : Fin (k + 2) → Phase => weightP N G Z * H Z)
          (ENNReal.ofReal q) volume *
          (ENNReal.ofReal Cw * ENNReal.ofReal D * (ENNReal.ofReal (kappa a q) * fluxConstE))) :=
        mul_le_mul' hβ (hop.trans (mul_le_mul' le_rfl hsup))
    _ = _ := by
        have h1 : 0 ≤ (N : ℝ) * fluxConst := mul_nonneg (Nat.cast_nonneg _) fluxConst_nonneg
        have h2 : 0 ≤ (N : ℝ) * fluxConst * Cw := mul_nonneg h1 hCw
        have h3 : 0 ≤ (N : ℝ) * fluxConst * Cw * kappa a q := mul_nonneg h2 hκ0
        rw [ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h1,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ofReal_fluxConst, ENNReal.ofReal_natCast]
        ring

/-- **`eq:allflux`, fourth bound**: any measurable `S_3` with
`|S_3| ≤ 2(N-k) b ∫ |∇_u w| H_{k+1}` satisfies `‖S_3‖_{q,k} ≤ 2 N b D M_{k+1}`
(`b ≥ 0`, `D ≥ ‖∇_u w‖_{L^p(σ)}` in the form `∫ ‖∇_u w‖^p σ ≤ D^p`). -/
theorem flux_S3_bound (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {p q b D : ℝ}
    (hpq : p.HolderConjugate q) (hb : 0 ≤ b) (gw : Phase → Space) (hgwm : Measurable gw)
    (hD : ∫⁻ z, ‖gw z‖ₑ ^ p * ENNReal.ofReal (sigmaW z) ≤ ENNReal.ofReal D ^ p) {k : ℕ}
    (hk : (k : ℝ) ≤ N) (H : (Fin (k + 1) → Phase) → ℝ) (hH : Measurable H)
    (S3 : (Fin k → Phase) → ℝ) (hS3m : Measurable S3)
    (hS3 : ∀ Z, |S3 Z| ≤ 2 * ((N : ℝ) - k) * b *
      ∫ W : Fin 1 → Phase, H (Fin.append Z W) • ‖gw (W 0)‖) :
    eLpNorm (fun Z : Fin k → Phase => weightP N G Z * S3 Z) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (2 * N * b * D) *
        eLpNorm (fun Z : Fin (k + 1) → Phase => weightP N G Z * H Z) (ENNReal.ofReal q) volume := by
  have hp0 : 0 < p := lt_trans one_pos hpq.lt
  set B : (Fin 1 → Phase) → ℝ := fun W => ‖gw (W 0)‖ with hBdef
  have hBm : Measurable (Function.uncurry fun (_ : Fin k → Phase) => B) :=
    (hgwm.norm).comp ((measurable_pi_apply 0).comp measurable_snd)
  have hop := operator_bound (N := N) hG hGm hpq H hH (fun _ => B) hBm
  have hsup : (⨆ _Z : Fin k → Phase, holderConst p B) ≤ 1 * ENNReal.ofReal D := by
    refine iSup_le fun _ => ?_
    refine holderConst_conv1_D hp0 B 1 (fun z => ‖gw z‖ₑ) hgwm.enorm hD ?_
    intro W
    simp only [hBdef, one_mul]
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
  set c : ℝ := 2 * ((N : ℝ) - k) * b with hc
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ (N : ℝ) - k := by linarith
    positivity
  have hmeas : AEStronglyMeasurable (fun Z : Fin k → Phase => weightP N G Z * S3 Z) volume :=
    ((measurable_weightP hGm).mul hS3m).aestronglyMeasurable
  have hle : eLpNorm (fun Z : Fin k → Phase => weightP N G Z * S3 Z) (ENNReal.ofReal q) volume ≤
      eLpNorm (c • fun Z : Fin k → Phase =>
        weightP N G Z • ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B W) (ENNReal.ofReal q) volume := by
    refine eLpNorm_mono_enorm hmeas fun Z => ?_
    have hP := (weightP_pos (N := N) hG Z).le
    simp only [Pi.smul_apply, smul_eq_mul, hBdef]
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    set T : ℝ := ∫ W : Fin 1 → Phase, H (Fin.append Z W) * ‖gw (W 0)‖ with hT
    have h1 : |S3 Z| ≤ c * T := by
      have := hS3 Z
      simpa only [smul_eq_mul, hc] using this
    have e1 : |weightP N G Z * S3 Z| = weightP N G Z * |S3 Z| := by
      rw [abs_mul, abs_of_nonneg hP]
    have e2 : |c * (weightP N G Z * T)| = c * (weightP N G Z * |T|) := by
      rw [abs_mul c, abs_mul (weightP N G Z), abs_of_nonneg hc0, abs_of_nonneg hP]
    rw [e1, e2]
    calc weightP N G Z * |S3 Z| ≤ weightP N G Z * (c * T) :=
          mul_le_mul_of_nonneg_left h1 hP
      _ ≤ weightP N G Z * (c * |T|) := by
          gcongr; exact le_abs_self _
      _ = c * (weightP N G Z * |T|) := by ring
  refine hle.trans ?_
  rw [eLpNorm_const_smul]
  have hcb : ‖c‖ₑ ≤ ENNReal.ofReal (2 * N * b) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hc]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  calc ‖c‖ₑ * eLpNorm (fun Z : Fin k → Phase =>
        weightP N G Z • ∫ W : Fin 1 → Phase, H (Fin.append Z W) • B W) (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal (2 * N * b) * (eLpNorm (fun Z : Fin (k + 1) → Phase => weightP N G Z * H Z)
          (ENNReal.ofReal q) volume * (1 * ENNReal.ofReal D)) :=
        mul_le_mul' hcb (hop.trans (mul_le_mul' le_rfl hsup))
    _ = _ := by
        have h1 : 0 ≤ 2 * (N : ℝ) * b := by positivity
        rw [ENNReal.ofReal_mul h1]
        ring

end FluxBounds

end TerminalFieldCoulomb.Comparison
