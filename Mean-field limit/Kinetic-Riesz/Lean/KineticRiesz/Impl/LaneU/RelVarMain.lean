module

public import KineticRiesz.Impl.LaneU.RelVarAsm
public import KineticRiesz.Impl.LaneG.FailFiv5LowerE1
public import KineticRiesz.Impl.LaneW.IsoVarOde

/-!
# L5 (CHART_LOWER_SPLIT `ChartRelVarP`), file 5: the instance (lane U)

`chartRelVar_of_iso`: `ChartRelVarP` from the L3 pieces `IsoVarFormulaP`, `IsoVarOdeP` (conditional helper, distinct name);
`chartRelVar_of_ode`: with L3a discharged by lane W's staged `isoVarFormula_holds` (R339);
`chartRelVar_holds`: UNCONDITIONAL, with L3b discharged by lane W's staged `isoVarOde_holds` (R358).
Route (CHART_LOWER_PLAN L5): the differentiated pair-0 comparison `relvar_twosided` (RelVarCore) with the source bound
`relSrc_le` (RelVarBound), assembled in `relvar_assemble` (RelVarAsm), whose inputs are
* the relative motion error `|x_rel - g_rel| ≤ a_rel t²` (`pair_rel_twosided` = 5d-3 on `[-h, h]`), `a_rel ≲ N⁶ h`;
* the h-gain `|y(t)| ≤ Cw h` of the I1-C2 witness (`I1C2.Psi_window`, `H = 1000`), so `|g_rel| = 2|y| ≤ 2 Cw h`;
* eq:logcrude through the chart (`chartPsi_crude`, lane F, reusing GlogChart R326): `|D_w y| ≤ Ccr N² |y|`;
* the motion bound (`Cst N²⁰`) and the L4 conclusion (`C₁ N⁵⁰`), which are hypotheses of `ChartRelVarP`.
`relvar_num` turns the source bound into `relA0 · N^100 h ‖ζ‖`. Barrier data from `pairs_log_pkg` as in `chart_e1_gen_of_iso`.
Author U.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneU.RelVar

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneU

variable {d : ℕ}

theorem stepH_mul_pow {N : ℕ} (hN : 0 < N) : stepH 1000 N * (N : ℝ) ^ 1000 = 1 := by
  have hX : (0 : ℝ) < N := by exact_mod_cast hN
  unfold stepH
  rw [← Real.rpow_natCast, ← Real.rpow_add hX]
  norm_num

theorem sepB_eq_pow_mul {N : ℕ} (hN : 0 < N) : sepB 3 N = (N : ℝ) ^ 997 * stepH 1000 N := by
  have hX : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sepB stepH
  rw [← Real.rpow_natCast, ← Real.rpow_add hX]
  norm_num

theorem sepB_inv_sq_eq {N : ℕ} (hN : 0 < N) : (sepB 3 N ^ 2)⁻¹ = (N : ℝ) ^ 6 := by
  have hX : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sepB
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_neg hX.le, ← Real.rpow_natCast]
  norm_num

theorem sepB_inv_cube_eq {N : ℕ} (hN : 0 < N) : (sepB 3 N ^ 3)⁻¹ = (N : ℝ) ^ 9 := by
  have hX : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sepB
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_neg hX.le, ← Real.rpow_natCast]
  norm_num

/-- `c h ≤ B / 2` once `4 c ≤ N`. -/
theorem mul_stepH_le_sepB {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 4 * c ≤ N) :
    c * stepH 1000 N ≤ sepB 3 N / 2 := by
  have hX1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh : 0 < stepH 1000 N := Perturb.stepH_pos hN
  rw [sepB_eq_pow_mul hN]
  have h1 : (N : ℝ) ^ 1 ≤ (N : ℝ) ^ 997 := pow_le_pow_right₀ hX1 (by norm_num)
  rw [pow_one] at h1
  have h2 : c ≤ (N : ℝ) ^ 997 / 2 := by linarith
  calc c * stepH 1000 N ≤ ((N : ℝ) ^ 997 / 2) * stepH 1000 N := by gcongr
    _ = _ := by ring

/-- The isolated-variation inputs of `relvar_assemble` at the chart point: eq:logcrude for the pair-0 difference, the
window `|g_rel| ≤ 2 Cw h`, and the size of `ζ̂`, from L3a (`IsoVarFormulaP`) and the pointwise crude/window bounds. -/
theorem chart_iso_inputs (hF : ChartLowerSplit.IsoVarFormulaP d) {lam : ℝ} {n k : ℕ} (hn0 : 0 < n) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) (hb : 0 < pr.1)
    (hw : z.2.1 ≠ 0) (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) {h X Ccr Cw : ℝ} (hh : 0 < h) (hCcr : 0 ≤ Ccr)
    (hCw0 : 0 ≤ Cw) (ζ : Fiv5In d k)
    (hcrude : ∀ t ∈ Icc (-h) h,
      ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1‖ ≤
        Ccr * X ^ 2 * ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖)
    (hyw : ∀ t ∈ Icc (-h) h, ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ≤ Cw * h) :
    (∀ t ∈ Icc (-h) h, ‖((grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 - ((grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1‖ ≤ 2 * (Cw * h)) ∧
    (∀ t ∈ Icc (-h) h, ‖((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 - ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1‖ ≤ (Ccr * ‖ζ‖) * X ^ 2 * ‖((grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 - ((grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1‖) ∧
    (∀ t ∈ Icc (-h) h, ∀ k', ‖((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) k').1‖ ≤ (1 + h + Ccr * X ^ 2 * (Cw * h) * 1) * ‖ζ‖) := by
  have hW0 : chartW lam σ ρ pr z ⟨0, hn0⟩ = I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) := by
    funext t'; simp [chartW]
  have hg01 : Perturb.grpOf (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n))) = Perturb.grpOf (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n))) := by simp [Perturb.grpOf]
  have hgr : ∀ t, ((grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 - ((grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 =
      (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1 + (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1 := by
    intro t
    rw [grpConfig_fst_sub_same _ _ _ _ hg01]
    simp only [Perturb.grpOf, Equiv.symm_apply_apply]
    rw [hW0, chartPsi_one_fst, sub_neg_eq_add]
  have hDa : ∀ t ∈ Icc (-h) h, ∀ a' : Fin 2,
      ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a').1) z.2.1 ζ.2.1‖ ≤
        Ccr * X ^ 2 * (Cw * h) * 1 * ‖ζ‖ := by
    intro t ht a'
    have hD0 : ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1 ζ.2.1‖ ≤
          Ccr * X ^ 2 * (Cw * h) * 1 * ‖ζ‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 := hcrude t ht
      have h2 := hyw t ht
      have h3 := dirW_norm_le ζ
      calc _ ≤ (Ccr * X ^ 2 * ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖) * ‖ζ‖ := by gcongr
        _ ≤ (Ccr * X ^ 2 * (Cw * h)) * ‖ζ‖ := by gcongr
        _ = _ := by ring
    fin_cases a'
    · exact hD0
    · simp only [Fin.mk_one]
      rw [fderiv_chartPsi_one, neg_apply, norm_neg]
      exact hD0
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht k' => ?_⟩
  · rw [hgr t, norm_add_self']
    linarith [hyw t ht]
  · have h3 := ((hF lam n k hn0 l σ ρ pr z hb hw hne t).2.2 ζ).1
    have h4 : ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 - ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 = (2 : ℝ) •
        fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1 ζ.2.1 := by
      rw [← h3, smul_smul]; norm_num
    rw [h4, hgr t, norm_smul, norm_add_self']
    have h5 := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1) ζ.2.1).trans
      (mul_le_mul (hcrude t ht) (dirW_norm_le ζ) (norm_nonneg _) (by positivity))
    rw [Real.norm_two]
    nlinarith [h5]
  · obtain ⟨⟨a₁, i⟩, rfl⟩ := finProdFinEquiv.surjective k'
    rw [(hF lam n k hn0 l σ ρ pr z hb hw hne t).2.1 ζ]
    have ht1 : |t| ≤ h := abs_le.2 ⟨ht.1, ht.2⟩
    have h1 := dirC_norm_le l ζ i
    have h2 := dirP_norm_le (n := n) ζ i
    have h3 : ‖(if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a₁).1) z.2.1 ζ.2.1 else 0)‖ ≤ Ccr * X ^ 2 * (Cw * h) * 1 * ‖ζ‖ := by
      split_ifs
      · exact hDa t ht a₁
      · simp only [norm_zero]; positivity
    have h4 : ‖t • (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0)‖ ≤ h * ‖ζ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    calc _ ≤ ‖(if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).1 else if i = l then ζ.2.2 else 0)‖ +
          ‖t • (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0)‖ +
          ‖(if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
            (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a₁).1) z.2.1 ζ.2.1 else 0)‖ :=
          norm_add₃_le
      _ ≤ ‖ζ‖ + h * ‖ζ‖ + Ccr * X ^ 2 * (Cw * h) * 1 * ‖ζ‖ := by gcongr
      _ = _ := by ring

/-- **L5 (CHART_LOWER_SPLIT `ChartRelVarP`)**, with the L3 pieces `IsoVarFormulaP`, `IsoVarOdeP` as premises. -/
theorem chartRelVar_of_iso (d : ℕ) (hF : ChartLowerSplit.IsoVarFormulaP d) (hO : ChartLowerSplit.IsoVarOdeP d) :
    ChartLowerSplit.ChartRelVarP d := by
  intro hd lam hlam K hK hKdom R Cst C₁ hCst hC₁
  obtain ⟨Ck, hCk0, hCk⟩ := exists_kZero_bounds (d := d)
  obtain ⟨Ccr, hCcr, hcrN⟩ := chartPsi_crude hlam hK hKdom
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.1 hcrN
  obtain ⟨cw, Cw₀, -, hWin⟩ := I1C2.Psi_window (H := 1000) hlam (by norm_num) hK hKdom
  obtain ⟨N₇, hN₇⟩ := eventually_atTop.1 hWin
  set Cw := max Cw₀ 0 with hCwdef
  have hCw0 : 0 ≤ Cw := le_max_right _ _
  obtain ⟨Kb, hKb, hP⟩ := Perturb.pairs_log_pkg (ρP := max R 1) (D := 3) hlam rfl hK hKdom
  obtain ⟨N₁, hN₁⟩ := hP Cst hCst
  set E := Real.exp (Kb / 2) with hEdef
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨N₅, hN₅⟩ := Perturb.eventually_le_of_tendsto_zero (tendsto_accelA_zero (d := d))
    (ε := 1 / Cst) (by positivity)
  set N₈ := ⌈8 * (Cw + Cst)⌉₊ with hN₈def
  have hA00 := relA0_nonneg hlam.le hCk0 hCcr hCw0 zero_le_one hCst.le hC₁ hKb hE0
  refine ⟨2 * relA0 lam Ck Ccr Cw 1 Cst C₁ Kb E * E, mul_nonneg (mul_nonneg (by norm_num) hA00) hE0,
    max 1 (max N₁ (max N₅ (max N₆ (max N₇ N₈)))), ?_⟩
  intro n hn hn0 k hk l hl σ hσ ρ pr δa z hz x hx hmot ζ v hv0 hv hL4
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hnN₁, hnN₅, hnN₆, hnN₇, hnN₈⟩ := hn
  have hBB := sepB_inv_sq_eq (N := 2 * n) (by omega)
  have hBBB := sepB_inv_cube_eq (N := 2 * n) (by omega)
  have hhX0 := stepH_mul_pow (N := 2 * n) (by omega)
  have hX100 : ((2 * n : ℕ) : ℝ) ^ (100 : ℝ) = ((2 * n : ℕ) : ℝ) ^ (100 : ℕ) := Real.rpow_ofNat _ 100
  have hX50 : ((2 * n : ℕ) : ℝ) ^ (50 : ℝ) = ((2 * n : ℕ) : ℝ) ^ (50 : ℕ) := Real.rpow_ofNat _ 50
  have hX20 : ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) = ((2 * n : ℕ) : ℝ) ^ (20 : ℕ) := Real.rpow_ofNat _ 20
  have hN8 : 8 * (Cw + Cst) ≤ ((2 * n : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnN₈)
  have hYB := mul_stepH_le_sepB (N := 2 * n) (by omega) (c := 2 * (Cw + Cst)) (by linarith)
  set h := stepH 1000 (2 * n) with hhdef
  set B := sepB 3 (2 * n) with hBdef
  have hB : 0 < B := Perturb.sepB_pos (by omega)
  have hh : 0 < h := Perturb.stepH_pos (by omega)
  set X : ℝ := ((2 * n : ℕ) : ℝ) with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef]; exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hhX : h * X ^ 1000 = 1 := hhX0
  set W := chartW lam σ ρ pr z with hWdef
  set g : ℝ → Config d (2 * n) := fun t => grpConfig (chartC l ρ z) (chartP ρ z) W t with hgdef
  have hpk := fun i => hN₁ (2 * n) hnN₁ (W i) (orbits_of_fiv5SIn hlam hn0 hKdom hz i)
  choose ρw τ₀ hτ₀ ρm hρm hgo hρlow hρd hMt hsm hdisp using hpk
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set ρmin := Finset.univ.inf' Finset.univ_nonempty ρm with hρmin_def
  have hρmin : 0 < ρmin := (Finset.lt_inf'_iff _).2 fun i _ => hρm i
  have hρ : ∀ i, ∀ t ∈ Icc (-h) h, ρmin ≤ ρw i t := fun i t ht =>
    (Finset.inf'_le _ (Finset.mem_univ i)).trans (hρlow i t ht)
  set a := Cst * X ^ (20 : ℝ) with hadef
  have ha : 0 ≤ a := by positivity
  have ha20 : a = Cst * X ^ 20 := by rw [hadef, hX20]
  have hsg : ∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → Perturb.grpOf j' = Perturb.grpOf j →
      ρw (Perturb.grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖ := fun t ht j j' hjj hg => by
    simp only [hgdef]
    rw [grpConfig_fst_sub_same _ _ _ _ hg]
    exact hρd _ t ht _ _ (fst_ne_of_same_grp hjj hg)
  have hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t) := fun t ht j j' hjj hg he => by
    have h1 := hsg t ht j j' hjj hg
    rw [he, sub_self, norm_zero] at h1
    linarith [hρ (Perturb.grpOf j) t ht]
  have hxg : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2 := fun t ht j => by
    exact (hmot t ht j).1.trans_eq (by rw [hadef]; ring)
  have hsm' : ∀ i, ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρw i t := fun i t ht => by
    have h1 := hsm i t ht
    simp only [accelA, ↓reduceIte] at h1
    have h0 : 0 ≤ a * t ^ 2 := by positivity
    have h2 : 2 * (Cst * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) * E * t ^ 2 = 2 * (a * t ^ 2) * E := by rw [hadef]; ring
    rw [h2] at h1
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have h3 : 2 * (a * t ^ 2) ≤ 2 * (a * t ^ 2) * E := le_mul_of_one_le_right (by positivity) hE1
    linarith only [h0, h1, h3]
  have hah : a * h ^ 2 ≤ B := by
    have h5 := hN₅ (2 * n) hnN₅
    simp only [accelA, ↓reduceIte] at h5
    rw [div_le_div_iff₀ hB hCst] at h5
    rw [hadef]; nlinarith only [h5]
  have hsep : ∀ t ∈ Icc (-h) h, ∀ j j', Perturb.grpOf j' ≠ Perturb.grpOf j → B ≤ ‖(x t j).1 - (x t j').1‖ := by
    intro t ht j j' hg
    have hat : a * t ^ 2 ≤ B := by
      have : t ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
      have hmul := mul_le_mul_of_nonneg_left this ha
      linarith only [hmul, hah]
    have hCC := hz.2.1 _ _ hg
    set i := Perturb.grpOf j
    set i' := Perturb.grpOf j'
    have hPi : ‖chartP ρ z i‖ ≤ max R 1 := (hz.1 i).2.trans (le_max_left _ _)
    have hPi' : ‖chartP ρ z i'‖ ≤ max R 1 := (hz.1 i').2.trans (le_max_left _ _)
    have hd1 := hdisp i (chartP ρ z i) hPi t ht (finProdFinEquiv.symm j).1
    have hd2 := hdisp i' (chartP ρ z i') hPi' t ht (finProdFinEquiv.symm j').1
    have he1 := hxg t ht j
    have he2 := hxg t ht j'
    have hgj : (g t j).1 = chartC l ρ z i + (t • chartP ρ z i + (W i t (finProdFinEquiv.symm j).1).1) := by
      simp only [hgdef, grpConfig, Perturb.grpOf, i]; abel
    have hgj' : (g t j').1 = chartC l ρ z i' + (t • chartP ρ z i' + (W i' t (finProdFinEquiv.symm j').1).1) := by
      simp only [hgdef, grpConfig, Perturb.grpOf, i']; abel
    rw [norm_sub_rev] at hCC
    have hid : chartC l ρ z i - chartC l ρ z i' = ((x t j).1 - (x t j').1) -
        ((x t j).1 - (g t j).1) + ((x t j').1 - (g t j').1) -
        (t • chartP ρ z i + (W i t (finProdFinEquiv.symm j).1).1) +
        (t • chartP ρ z i' + (W i' t (finProdFinEquiv.symm j').1).1) := by
      rw [hgj, hgj']; abel
    have hle : ‖chartC l ρ z i - chartC l ρ z i'‖ ≤ ‖(x t j).1 - (x t j').1‖ + a * t ^ 2 + a * t ^ 2 +
        sepB 3 (2 * n) / 2 + sepB 3 (2 * n) / 2 := by
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl he1)) he2)) hd1)) hd2
    linarith
  -- chart smoothness hypotheses
  have hκ := hz.2.2.2.2.2.2.1
  have hb : 0 < pr.1 := (hKdom _ hκ).2.2.1 rfl
  have hcap := hz.2.2.2.2.2.1
  have he1 := norm_capRef hd σ
  have hw : z.2.1 ≠ 0 := by
    intro h0
    rw [h0] at hcap
    simp only [norm_zero, inv_zero, smul_zero, zero_sub, norm_neg] at hcap
    linarith
  have hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 := by
    intro h0
    have h3 : ‖z.2.1‖⁻¹ • z.2.1 - capRef d σ = (-2 : ℝ) • capRef d σ := by
      rw [eq_neg_of_add_eq_zero_left h0]; module
    rw [h3, norm_smul, he1] at hcap
    norm_num at hcap
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- eq:logcrude, the window (h-gain) and the size of the isolated pair-0 variation
  have hcrude : ∀ t ∈ Icc (-h) h,
      ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1‖ ≤
        Ccr * X ^ 2 * ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ := by
    intro t ht
    have := hN₆ (2 * n) hnN₆ σ hσ1 (capRef d σ) he1 pr.1 pr.2.1 pr.2.2 hz.2.2.2.1 z.2.1 hcap hκ t
      (abs_le.2 ⟨by rw [hhdef, stepH] at ht; exact ht.1, by rw [hhdef, stepH] at ht; exact ht.2⟩)
    simpa [hXdef] using this
  have hyw : ∀ t ∈ Icc (-h) h, ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ≤ Cw * h := by
    intro t ht
    have h7 := (hN₇ (2 * n) hnN₇ _ hκ t
      (abs_le.2 ⟨by rw [hhdef, stepH] at ht; exact ht.1, by rw [hhdef, stepH] at ht; exact ht.2⟩)).1
    have h7' : ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ≤ Cw₀ * h := by
      rw [hhdef, stepH]; exact h7
    exact h7'.trans (by gcongr; exact le_max_left _ _)
  -- the variational inputs
  have hv0' : v 0 = (fun t => (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ)) 0 := by
    rw [hv0]; rfl
  have hζ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt (fun t => (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ))
      (fderiv ℝ (Perturb.intField 0 lam) (g t) ((fun t => (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ)) t)) (Icc (-h) h) t :=
    fun t _ => ((hO hd lam hlam K hKdom R δa n k hn0 hk l σ hσ ρ pr z hz ζ t).2).hasDerivWithinAt
  -- pair 0
  have hg01 : Perturb.grpOf (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n))) = Perturb.grpOf (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n))) := by simp [Perturb.grpOf]
  have hgI0 : Perturb.grpOf (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n))) = (⟨0, hn0⟩ : Fin n) := by simp [Perturb.grpOf]
  have hJne : (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n))) ≠ (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n))) := fun h' => by
    have := finProdFinEquiv.injective h'
    simp at this
  have hρg : ∀ t ∈ Icc (-h) h, ρw ⟨0, hn0⟩ t ≤ ‖(g t (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 - (g t (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1‖ := by
    intro t ht
    have h1 := hsg t ht (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n))) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n))) hJne hg01
    rwa [hgI0] at h1
  have hsepI : ∀ t ∈ Icc (-h) h, ∀ c : Fin 2, ∀ j', Perturb.grpOf j' ≠ (⟨0, hn0⟩ : Fin n) →
      B ≤ ‖(x t (finProdFinEquiv (c, (⟨0, hn0⟩ : Fin n)))).1 - (x t j').1‖ := by
    intro t ht c j' hj
    refine hsep t ht _ j' ?_
    rw [show Perturb.grpOf (finProdFinEquiv (c, (⟨0, hn0⟩ : Fin n))) = (⟨0, hn0⟩ : Fin n) by
      simp [Perturb.grpOf]]
    exact hj
  have hgD : ∀ t ∈ Icc (-h) h, HasDerivWithinAt g (Perturb.intField 0 lam (g t)) (Icc (-h) h) t :=
    fun t _ => (Perturb.grpConfig_hasDerivAt (fun i => hgo i) t).hasDerivWithinAt
  have hL4' : ∀ t ∈ Icc (-h) h, ∀ j, ‖(v t j).1 - ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) j).1‖ ≤ C₁ * X ^ 50 * h ^ 2 * ‖ζ‖ := by
    intro t ht j
    have h1 := (hL4 t ht j).1
    rw [hX50] at h1
    have ht2 : t ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
    refine h1.trans ?_
    have : 0 ≤ C₁ * X ^ 50 := by positivity
    calc C₁ * X ^ 50 * t ^ 2 * ‖ζ‖ ≤ C₁ * X ^ 50 * h ^ 2 * ‖ζ‖ := by gcongr
      _ = _ := rfl
  obtain ⟨hgrn, hcr0, hζb⟩ := chart_iso_inputs hF hn0 l σ ρ pr z hb hw hne hh hCcr hCw0 ζ hcrude hyw
  have key := relvar_assemble (ζ := fun t => (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ)) (x := x) (g := g) (v := v) (ρ := ρw ⟨0, hn0⟩)
    hlam hh hB hX1 hhX hBB hBBB hCk0 hCk hCcr hCw0 hCst hC₁ hKb (norm_nonneg ζ) (hτ₀ ⟨0, hn0⟩) hρmin ha20 hYB
    ⟨0, hn0⟩ hx.2.1 hgNC hx.2.2 hgD hx.1 hv hζ hv0' (fun t ht => hρ ⟨0, hn0⟩ t ht) hρg hxg (hsm' ⟨0, hn0⟩)
    (hMt ⟨0, hn0⟩) hsepI hgrn hcr0 hζb hL4'
  intro t ht
  obtain ⟨h1, h2⟩ := key t ht
  constructor
  · refine h1.trans (le_of_eq ?_)
    rw [hX100]
  · refine h2.trans (le_of_eq ?_)
    rw [hX100]

/-- **L5 with L3a discharged** by lane W's staged `isoVarFormula_holds` (R339); only L3b `IsoVarOdeP` remains a premise. -/
theorem chartRelVar_of_ode (d : ℕ) (hO : ChartLowerSplit.IsoVarOdeP d) : ChartLowerSplit.ChartRelVarP d :=
  chartRelVar_of_iso d (KineticRiesz.Impl.LaneW.isoVarFormula_holds d) hO

/-- **L5 (CHART_LOWER_SPLIT `ChartRelVarP`), unconditional.** -/
theorem chartRelVar_holds (d : ℕ) : ChartLowerSplit.ChartRelVarP d :=
  chartRelVar_of_ode d (KineticRiesz.Impl.LaneW.isoVarOde_holds d)

end KineticRiesz.Impl.LaneU.RelVar
