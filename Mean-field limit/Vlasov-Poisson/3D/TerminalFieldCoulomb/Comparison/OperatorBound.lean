import Mathlib
import TerminalFieldCoulomb.Comparison.Weights

/-!
# Weighted Hölder bound `eq:operatorbound` (supporting estimate `cmp_operator_bound`, the corresponding source passage)

For a kernel `B` integrating `j` additional variables,
`‖P_k ∫ B H_{k+j} dZ_{k+1:k+j}‖_q ≤ M_{k+j} sup_{Z_k} (∫ |B|^p ∏_l σ(z_l) dz_l)^{1/p}`,
where `M_{k+j} = ‖P_{k+j} H_{k+j}‖_q`, `1/p + 1/q = 1`, `σ(z) = (1+|z|²)^{-8}`, valid for any
nonnegative pair potential `G` entering `e_k` (the regularized local potential).
-/

namespace TerminalFieldCoulomb.Comparison

open MeasureTheory Finset
open scoped ENNReal BigOperators

/-- Lebesgue measure on `Phase^j` is `σ`-finite (the generic instance search fails here because
the `MeasurableSpace` on `Phase = WithLp 2 (Space × Space)` is reached through two instance paths
that agree only up to unfolding). -/
instance instSigmaFinitePiPhase (j : ℕ) : SigmaFinite (volume : Measure (Fin j → Phase)) := by
  have h : ∀ _ : Fin j, SigmaFinite (volume : Measure Phase) := fun _ => inferInstance
  exact Measure.pi.sigmaFinite (fun _ : Fin j => (volume : Measure Phase))

section Append

variable {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] (k j : ℕ)

/-- `(Z, W) ↦ Fin.append Z W` as a measurable equivalence. -/
noncomputable def appendME : ((Fin k → α) × (Fin j → α)) ≃ᵐ (Fin (k + j) → α) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin j => α)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + j) => α) finSumFinEquiv)

omit [SigmaFinite (volume : Measure α)] in
theorem appendME_apply (Z : Fin k → α) (W : Fin j → α) :
    appendME (α := α) k j (Z, W) = Fin.append Z W := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [appendME, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  · simp [appendME, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem appendME_mp : MeasurePreserving (appendME (α := α) k j) volume volume := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin j => α)
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin (k + j) => (volume : Measure α))
    finSumFinEquiv
  exact h2.comp h1

/-- Integrating a function of the concatenated configuration over `Z_k` and the block `W`. -/
theorem lintegral_append {f : (Fin (k + j) → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z : Fin k → α, ∫⁻ W : Fin j → α, f (Fin.append Z W) = ∫⁻ Z, f Z := by
  have h := (appendME_mp (α := α) k j).lintegral_comp hf
  rw [Measure.volume_eq_prod (Fin k → α) (Fin j → α),
    lintegral_prod (fun a => f (appendME (α := α) k j a))
    (hf.comp (appendME (α := α) k j).measurable).aemeasurable] at h
  simpa [appendME_apply] using h

end Append

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- The Hölder constant of a kernel block: `(∫ |B|^p ∏_l σ(w_l) dW)^{1/p}`. -/
noncomputable def holderConst (p : ℝ) {j : ℕ} (B : (Fin j → Phase) → E) : ℝ≥0∞ :=
  (∫⁻ W : Fin j → Phase, ‖B W‖ₑ ^ p * ∏ l, ENNReal.ofReal (sigmaW (W l))) ^ (1 / p)

theorem measurable_sigmaW : Measurable sigmaW := by
  unfold sigmaW; fun_prop

theorem measurable_prod_sigma {j : ℕ} :
    Measurable fun W : Fin j → Phase => ∏ l, ENNReal.ofReal (sigmaW (W l)) :=
  Finset.measurable_prod _ fun l _ =>
    ENNReal.measurable_ofReal.comp (measurable_sigmaW.comp (measurable_pi_apply l))

theorem prod_sigma_le_one {j : ℕ} (W : Fin j → Phase) :
    ∏ l, ENNReal.ofReal (sigmaW (W l)) ≤ 1 := by
  refine Finset.prod_le_one fun l _ => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (sigmaW_le_one _)

theorem prod_sigma_pos {j : ℕ} (W : Fin j → Phase) :
    0 < ∏ l, ENNReal.ofReal (sigmaW (W l)) := by
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  exact (ENNReal.ofReal_pos.2 (sigmaW_pos _)).ne'

theorem prod_sigma_ne_top {j : ℕ} (W : Fin j → Phase) :
    ∏ l, ENNReal.ofReal (sigmaW (W l)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (prod_sigma_le_one W)

variable {N : ℕ} {G : Space → ℝ}

/-- `P_k(Z) ≤ P_{k+j}(Z, W) ∏_l σ(w_l)`: the weight comparison behind `eq:operatorbound`. -/
theorem weightP_le_mul_sigma (hG : ∀ x, 0 ≤ G x) {k j : ℕ} (Z : Fin k → Phase)
    (W : Fin j → Phase) :
    weightP N G Z ≤ weightP N G (Fin.append Z W) * ∏ l, sigmaW (W l) := by
  have h := weightP_append_ge (N := N) hG Z W
  have hle : ∏ l, (1 + ‖W l‖ ^ 2) ^ 8 ≤
      ∏ l, (2 + ‖(W l).pos‖ ^ 2 + ‖(W l).vel‖ ^ 2) ^ 8 := by
    refine Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    rw [norm_sq_phase]; linarith
  have hP := weightP_pos (N := N) hG Z
  have hpos : 0 < ∏ l, (1 + ‖W l‖ ^ 2) ^ 8 := Finset.prod_pos fun l _ => by positivity
  have h2 : weightP N G Z * ∏ l, (1 + ‖W l‖ ^ 2) ^ 8 ≤ weightP N G (Fin.append Z W) :=
    le_trans (mul_le_mul_of_nonneg_left hle hP.le) h
  have e : ∏ l, sigmaW (W l) = (∏ l, (1 + ‖W l‖ ^ 2) ^ 8)⁻¹ := by
    simp [sigmaW, Finset.prod_inv_distrib]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact h2

section Measurability

theorem measurable_pos : Measurable fun z : Phase => z.pos :=
  measurable_fst.comp (WithLp.measurable_ofLp 2 (Space × Space))

theorem measurable_vel : Measurable fun z : Phase => z.vel :=
  measurable_snd.comp (WithLp.measurable_ofLp 2 (Space × Space))

theorem measurable_energyE (hGm : Measurable G) {n : ℕ} :
    Measurable fun Z : Fin n → Phase => energyE N G Z := by
  unfold energyE
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable fun Z : Fin n → Phase => (Z i).pos := measurable_pos.comp (measurable_pi_apply i)
    have h2 : Measurable fun Z : Fin n → Phase => (Z i).vel := measurable_vel.comp (measurable_pi_apply i)
    fun_prop
  · refine Measurable.const_mul (Finset.measurable_sum _ fun p _ => ?_) _
    have h1 : Measurable fun Z : Fin n → Phase => (Z p.1).pos :=
      measurable_pos.comp (measurable_pi_apply p.1)
    have h2 : Measurable fun Z : Fin n → Phase => (Z p.2).pos :=
      measurable_pos.comp (measurable_pi_apply p.2)
    exact hGm.comp (h1.sub h2)

theorem measurable_weightP (hGm : Measurable G) {n : ℕ} :
    Measurable fun Z : Fin n → Phase => weightP N G Z := by
  unfold weightP
  have := measurable_energyE (N := N) hGm (n := n)
  fun_prop

theorem measurable_append_right {k j : ℕ} (Z : Fin k → Phase) :
    Measurable fun W : Fin j → Phase => (Fin.append Z W : Fin (k + j) → Phase) := by
  have : (fun W : Fin j → Phase => (Fin.append Z W : Fin (k + j) → Phase)) =
      fun W => appendME (α := Phase) k j (Z, W) := by
    funext W; rw [appendME_apply]
  rw [this]
  exact (appendME (α := Phase) k j).measurable.comp measurable_prodMk_left

end Measurability

/-- **Hölder at fixed `Z_k`, lintegral form**:
`∫ P_k |H_{k+j}| |B| dW ≤ (∫|B|^p ∏σ)^{1/p} (∫ |P_{k+j} H_{k+j}|^q dW)^{1/q}`. -/
theorem lintegral_holder (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {p q : ℝ}
    (hpq : p.HolderConjugate q) {k j : ℕ} (Z : Fin k → Phase) (H : (Fin (k + j) → Phase) → ℝ)
    (hH : Measurable H) (B : (Fin j → Phase) → E) (hB : Measurable B) :
    ∫⁻ W : Fin j → Phase, ‖weightP N G Z‖ₑ * (‖H (Fin.append Z W)‖ₑ * ‖B W‖ₑ) ≤
      holderConst p B * (∫⁻ W : Fin j → Phase,
        ‖weightP N G (Fin.append Z W) * H (Fin.append Z W)‖ₑ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := lt_trans one_pos hpq.lt
  have hq0 : 0 < q := lt_trans one_pos hpq.symm.lt
  have hpq1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  set σW : (Fin j → Phase) → ℝ≥0∞ := fun W => ∏ l, ENNReal.ofReal (sigmaW (W l)) with hσW
  have hσm : Measurable σW := measurable_prod_sigma
  set Ha : (Fin j → Phase) → ℝ := fun W => H (Fin.append Z W) with hHa
  have hHam : Measurable Ha := hH.comp (measurable_append_right Z)
  set Pa : (Fin j → Phase) → ℝ := fun W => weightP N G (Fin.append Z W) with hPa
  have hPam : Measurable Pa := (measurable_weightP hGm).comp (measurable_append_right Z)
  have hP0 : 0 ≤ weightP N G Z := (weightP_pos hG Z).le
  -- step 2
  have hσpq : ∀ W, σW W = σW W ^ (1 / p) * σW W ^ (1 / q) := by
    intro W
    rw [← ENNReal.rpow_add _ _ (prod_sigma_pos W).ne' (prod_sigma_ne_top W), hpq1,
      ENNReal.rpow_one]
  have step2 : ∀ W, ‖weightP N G Z‖ₑ * (‖Ha W‖ₑ * ‖B W‖ₑ) ≤
      (‖B W‖ₑ * σW W ^ (1 / p)) * (‖Pa W * Ha W‖ₑ * σW W ^ (1 / q)) := by
    intro W
    have hle := weightP_le_mul_sigma (N := N) hG Z W
    have hPa0 : 0 ≤ Pa W := (weightP_pos hG _).le
    have hsig0 : 0 ≤ ∏ l, sigmaW (W l) := Finset.prod_nonneg fun l _ => (sigmaW_pos _).le
    have h1 : ‖weightP N G Z‖ₑ ≤ ‖Pa W‖ₑ * σW W := by
      rw [Real.enorm_of_nonneg hP0, Real.enorm_of_nonneg hPa0, hσW]
      simp only
      rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ => (sigmaW_pos _).le), ← ENNReal.ofReal_mul hPa0]
      exact ENNReal.ofReal_le_ofReal hle
    calc ‖weightP N G Z‖ₑ * (‖Ha W‖ₑ * ‖B W‖ₑ)
        ≤ (‖Pa W‖ₑ * σW W) * (‖Ha W‖ₑ * ‖B W‖ₑ) := by gcongr
      _ = (‖B W‖ₑ * σW W ^ (1 / p)) * (‖Pa W * Ha W‖ₑ * σW W ^ (1 / q)) := by
          rw [enorm_mul]
          nth_rewrite 1 [hσpq W]
          ring
  -- step 3 (Hölder)
  have hf : Measurable fun W => ‖B W‖ₑ * σW W ^ (1 / p) :=
    (hB.enorm).mul (hσm.pow_const _)
  have hg : Measurable fun W => ‖Pa W * Ha W‖ₑ * σW W ^ (1 / q) :=
    ((hPam.mul hHam).enorm).mul (hσm.pow_const _)
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.aemeasurable hg.aemeasurable
  have hfp : ∀ W, (‖B W‖ₑ * σW W ^ (1 / p)) ^ p = ‖B W‖ₑ ^ p * σW W := by
    intro W
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
  have hgq : ∀ W, (‖Pa W * Ha W‖ₑ * σW W ^ (1 / q)) ^ q ≤ ‖Pa W * Ha W‖ₑ ^ q := by
    intro W
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne',
      ENNReal.rpow_one]
    calc ‖Pa W * Ha W‖ₑ ^ q * σW W ≤ ‖Pa W * Ha W‖ₑ ^ q * 1 := by
          gcongr; exact prod_sigma_le_one W
      _ = _ := mul_one _
  calc ∫⁻ W, ‖weightP N G Z‖ₑ * (‖Ha W‖ₑ * ‖B W‖ₑ)
    _ ≤ ∫⁻ W, (‖B W‖ₑ * σW W ^ (1 / p)) * (‖Pa W * Ha W‖ₑ * σW W ^ (1 / q)) :=
        lintegral_mono step2
    _ ≤ (∫⁻ W, (‖B W‖ₑ * σW W ^ (1 / p)) ^ p) ^ (1 / p) *
        (∫⁻ W, (‖Pa W * Ha W‖ₑ * σW W ^ (1 / q)) ^ q) ^ (1 / q) := hhold
    _ ≤ holderConst p B * (∫⁻ W, ‖Pa W * Ha W‖ₑ ^ q) ^ (1 / q) := by
        refine mul_le_mul' ?_ ?_
        · simp only [hfp]; exact le_rfl
        · exact ENNReal.rpow_le_rpow (lintegral_mono hgq) (by positivity)

/-- **Hölder at fixed `Z_k`** (the pointwise form of `eq:operatorbound`). -/
theorem pointwise_holder (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {p q : ℝ}
    (hpq : p.HolderConjugate q) {k j : ℕ} (Z : Fin k → Phase) (H : (Fin (k + j) → Phase) → ℝ)
    (hH : Measurable H) (B : (Fin j → Phase) → E) (hB : Measurable B) :
    ‖weightP N G Z • ∫ W : Fin j → Phase, H (Fin.append Z W) • B W‖ₑ ≤
      holderConst p B * (∫⁻ W : Fin j → Phase,
        ‖weightP N G (Fin.append Z W) * H (Fin.append Z W)‖ₑ ^ q) ^ (1 / q) := by
  have hP0 : 0 ≤ weightP N G Z := (weightP_pos hG Z).le
  set Ha : (Fin j → Phase) → ℝ := fun W => H (Fin.append Z W) with hHa
  -- step 1
  have step1 : ‖weightP N G Z • ∫ W, Ha W • B W‖ₑ ≤
      ∫⁻ W, ‖weightP N G Z‖ₑ * (‖Ha W‖ₑ * ‖B W‖ₑ) := by
    rw [enorm_smul]
    calc ‖weightP N G Z‖ₑ * ‖∫ W, Ha W • B W‖ₑ
        ≤ ‖weightP N G Z‖ₑ * ∫⁻ W, ‖Ha W • B W‖ₑ := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ W, ‖weightP N G Z‖ₑ * ‖Ha W • B W‖ₑ :=
          (lintegral_const_mul' _ _ enorm_ne_top).symm
      _ = _ := by simp only [enorm_smul]
  exact step1.trans (lintegral_holder hG hGm hpq Z H hH B hB)

/-- **`eq:operatorbound`** (the corresponding source passage).  For a kernel `B(Z_k, ·)` integrating the block `W` of
`j` additional variables, `1/p + 1/q = 1`, a nonnegative pair potential `G` entering `e_k`, and a
measurable `H = H_{k+j}`:
`‖P_k ∫ B H_{k+j} dW‖_q ≤ M_{k+j} · sup_{Z_k} (∫ |B|^p ∏_l σ(w_l) dW)^{1/p}`,
with `M_{k+j} = ‖P_{k+j} H_{k+j}‖_q`.  All norms are `L^q(dZ)` for Lebesgue measure on
`Phase^k` resp. `Phase^{k+j}`; no integrability is assumed (`⊤` on the right is allowed). -/
theorem operator_bound (hG : ∀ x, 0 ≤ G x) (hGm : Measurable G) {p q : ℝ}
    (hpq : p.HolderConjugate q) {k j : ℕ} (H : (Fin (k + j) → Phase) → ℝ) (hH : Measurable H)
    (B : (Fin k → Phase) → (Fin j → Phase) → E) (hB : Measurable (Function.uncurry B)) :
    eLpNorm (fun Z : Fin k → Phase =>
        weightP N G Z • ∫ W : Fin j → Phase, H (Fin.append Z W) • B Z W) (ENNReal.ofReal q) volume ≤
      eLpNorm (fun Z : Fin (k + j) → Phase => weightP N G Z * H Z) (ENNReal.ofReal q) volume *
        ⨆ Z : Fin k → Phase, holderConst p (B Z) := by
  have hq0 : 0 < q := lt_trans one_pos hpq.symm.lt
  have hqne0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  set S : ℝ≥0∞ := ⨆ Z : Fin k → Phase, holderConst p (B Z) with hS
  set F : (Fin (k + j) → Phase) → ℝ≥0∞ := fun Z => ‖weightP N G Z * H Z‖ₑ with hF
  have hFm : Measurable F := ((measurable_weightP hGm).mul hH).enorm
  set g : (Fin k → Phase) → ℝ≥0∞ := fun Z => ∫⁻ W : Fin j → Phase, F (Fin.append Z W) ^ q with hg
  have hgm : Measurable g := by
    have hφ : Measurable fun x : (Fin k → Phase) × (Fin j → Phase) =>
        F (appendME (α := Phase) k j x) ^ q :=
      (hFm.comp (appendME (α := Phase) k j).measurable).pow_const _
    have := hφ.lintegral_prod_right' (ν := (volume : Measure (Fin j → Phase)))
    simpa [appendME_apply] using this
  have hpt : ∀ Z, ‖weightP N G Z • ∫ W : Fin j → Phase, H (Fin.append Z W) • B Z W‖ₑ ≤
      S * g Z ^ (1 / q) := by
    intro Z
    refine (pointwise_holder hG hGm hpq Z H hH (B Z) (hB.comp measurable_prodMk_left)).trans ?_
    gcongr
    exact le_iSup (fun Z => holderConst p (B Z)) Z
  have hint : ∫⁻ Z, ‖weightP N G Z • ∫ W : Fin j → Phase, H (Fin.append Z W) • B Z W‖ₑ ^ q ≤
      S ^ q * ∫⁻ Z : Fin (k + j) → Phase, F Z ^ q := by
    calc ∫⁻ Z, ‖weightP N G Z • ∫ W : Fin j → Phase, H (Fin.append Z W) • B Z W‖ₑ ^ q
        ≤ ∫⁻ Z, S ^ q * g Z := by
          refine lintegral_mono fun Z => ?_
          calc _ ≤ (S * g Z ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow (hpt Z) hq0.le
            _ = S ^ q * g Z := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div,
                inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
      _ = S ^ q * ∫⁻ Z, g Z := lintegral_const_mul _ hgm
      _ = _ := by
          congr 1
          exact lintegral_append (α := Phase) k j (hFm.pow_const q)
  have hφ : Measurable fun x : (Fin k → Phase) × (Fin j → Phase) =>
      H (appendME (α := Phase) k j x) • B x.1 x.2 :=
    (hH.comp (appendME (α := Phase) k j).measurable).smul hB
  have hI : StronglyMeasurable fun Z : Fin k → Phase =>
      ∫ W : Fin j → Phase, H (Fin.append Z W) • B Z W := by
    have := hφ.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin j → Phase)))
    simpa [appendME_apply] using this
  have hfm1 : AEStronglyMeasurable (fun Z : Fin k → Phase =>
      weightP N G Z • ∫ W : Fin j → Phase, H (Fin.append Z W) • B Z W) volume :=
    ((measurable_weightP hGm).stronglyMeasurable.smul hI).aestronglyMeasurable
  have hfm2 : AEStronglyMeasurable (fun Z : Fin (k + j) → Phase => weightP N G Z * H Z) volume :=
    ((measurable_weightP hGm).mul hH).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqne0 hqtop hfm1,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hqne0 hqtop hfm2, hqr]
  calc (∫⁻ Z, ‖weightP N G Z • ∫ W : Fin j → Phase, H (Fin.append Z W) • B Z W‖ₑ ^ q) ^ (1 / q)
      ≤ (S ^ q * ∫⁻ Z : Fin (k + j) → Phase, F Z ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = S * (∫⁻ Z : Fin (k + j) → Phase, F Z ^ q) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
          ENNReal.rpow_one]
    _ = _ := by rw [mul_comm]

end TerminalFieldCoulomb.Comparison
