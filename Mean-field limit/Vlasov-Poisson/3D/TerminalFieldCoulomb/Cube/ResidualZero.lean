import Mathlib
import TerminalFieldCoulomb.Cube.Residual
import TerminalFieldCoulomb.Cube.Dec.Initial
import TerminalFieldCoulomb.Cube.Dec.LimitsExpect
import TerminalFieldCoulomb.Cube.Dec.LimitsLevel
import TerminalFieldCoulomb.Cube.CubeLevelZero
import TerminalFieldCoulomb.Hierarchy.JLimitAccept
import TerminalFieldCoulomb.Hierarchy.JLimitProduct

/-!
# `cube_residual` at the endpoint `t = 0` (A116/A117, step (f))
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u v

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`cube_residual_zero`**: the `t = 0` endpoint of `cube_residual` (A117).  The statement is the
instance `t = 0` of `cube_residual` (`P(2r < |D_0^ℓ(x) - ∫₀⁰ ...|) ≤ C exp(16R - ϑ r)`, `f 0 = f₀` is
not used: the compensator integral over `[0, 0]` vanishes and `∫ f 0 · testH` is compared with the
launch centering by Duhamel at `t = 0`).  `Y 0 = Y₀` has the prepared law; `cube_limits` is not
needed: the level-zero initial bound (`levelNormQ_prepared_init_exp_weight_le` at `k = 0`,
`1/2 ≤ p` by `prepared_mass_ge_three_quarters`) bounds `E e^{±ϑ X}` by `2 e^{C_i} e^{16R}`. -/
theorem cube_residual_zero {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx →
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
    (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
    (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ {T : ℝ}, 0 < T →
    ∀ {ψ φ : Space → ℝ}, IsRadialMollifier ψ → IsRadialMollifier φ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in 𝓕,
    ∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (auxDrift ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N) (noiseVec N (ν N))
      Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N)
    {χ η : ℝ → ℝ} {R p : ℝ} (hη : IsExcessCut η Lx) (hη2 : ContDiff ℝ 2 η)
    (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ) (hR : 1 ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm) (x : Space) (ℓ : Fin 3),
      P {ω | 2 * rC N (ν N) <
        |((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ (aC N (ν N)) x ℓ ((Y 0 ω).1 j) -
            ∫ z, f 0 z * testH φ (aC N (ν N)) x ℓ z) -
          ∫ s in (0 : ℝ)..0, rieszT P₂ Bm (ν N) (clampField 1 f T) φ (aC N (ν N)) s 0 N
            (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
            (fun i => clipTerm ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N s
              (Y s ω).1 i) x ℓ|} ≤
        ENNReal.ofReal (C * Real.exp (16 * R - thetaC N (ν N) * rC N (ν N))) := by
  obtain ⟨L₁, hL₁⟩ := prepared_mass_ge_three_quarters hf₀
  refine ⟨max L₁ 0, fun Lx hLx ν 𝓕 hpos h𝓕 hL hcond T hT ψ φ hψ hφ => ?_⟩
  have hLx0 : 0 ≤ Lx := (le_max_right _ _).trans hLx
  obtain ⟨N₀, hN₀⟩ := hL₁ Lx ((le_max_left _ _).trans hLx)
  have hcont : Continuous f₀ := hf₀.2.1.continuous
  have hcs : HasCompactSupport f₀ := hf₀.2.2.1
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, ∀ z, f₀ z ≤ Mf := by
    obtain ⟨Mf, hMf⟩ := hcont.bddAbove_range_of_hasCompactSupport hcs
    exact ⟨Mf, fun z => hMf ⟨z, rfl⟩⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Phase)
    exact ⟨r, fun z hz => by simpa using hr (subset_tsupport _ hz)⟩
  obtain ⟨DE, M, B, hM0, hB0, hE, hM, hB, -, huc, -⟩ := approx_field_convergence hT.le hf hfs
  obtain ⟨Ci, Chi, hCi0, hChi0, hinit⟩ := cube_initial_exp_mass_le_param_unif.{u} (T := 0) r Mf hφ M B hB0
  obtain ⟨Cd, hCd0, hCd⟩ := pres_duhamel.{u} hT.le hf hfs hf₀ hφ
  refine ⟨2 * (2 * Real.exp Ci), by positivity, ?_⟩
  have hpar := cube_parameters_eventually hpos h𝓕 hL hcond
  have hlim := (cube_parameters_limits hpos h𝓕 hL hcond).2.2.2.2.2.2.2.1
  have hN1ev : ∀ᶠ N in 𝓕, 1 ≤ N := Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)
  have hsmall : ∀ᶠ N in 𝓕, Cd * (ν N * Real.log (2 / aC N (ν N))) ≤ rC N (ν N) := by
    have h := hlim.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / (Cd + 1) by positivity))
    filter_upwards [h, hN1ev] with N hN hN1
    have hr0 := rC_pos (ν := ν N) hN1
    have h1 := (div_le_iff₀ hr0).1 hN
    have h2 : Cd * (1 / (Cd + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc Cd * (ν N * Real.log (2 / aC N (ν N))) ≤ Cd * (1 / (Cd + 1) * rC N (ν N)) :=
          mul_le_mul_of_nonneg_left h1 hCd0
      _ = (Cd * (1 / (Cd + 1))) * rC N (ν N) := by ring
      _ ≤ 1 * rC N (ν N) := mul_le_mul_of_nonneg_right h2 hr0.le
      _ = rC N (ν N) := one_mul _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h7, -⟩ := cube_parameters_limits hpos h𝓕 hL hcond
  have hinitsm : ∀ᶠ N in 𝓕, 2 * Chi * Real.exp (-(7 * Lc N (ν N) / 8)) ≤ 1 := by
    have := h7.const_mul (2 * Chi)
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  filter_upwards [hpar, hsmall, cube_absorbed_scalars_eventually hpos h𝓕 hL hcond 0, hinitsm,
    h𝓕 (eventually_ge_atTop N₀)] with N hp hs hsc hism hNN₀
  obtain ⟨hN1, ha, ha1', -, -, -, -, hbpos, -, -, -⟩ := hsc
  intro Ω mΩ P ℱ _ W hW ξ hξ Y₀ hY₀ τ Y hY hτ hYU χ η R p hη hη2 hχ hχ2 hR hlaw Ω₂ _ P₂ _ Bm hBm
    x ℓ
  have hν0 := hpos N hN1
  have ha1 : aC N (ν N) < 1 := hp.2.2.2.1
  have hLp : 0 < Lc N (ν N) := hp.1
  have hν1 : ν N ≤ 1 := hp.2.2.2.2.2.1
  have hr0 := rC_pos (ν := ν N) hN1
  have hθ0 := thetaC_pos (ν := ν N) hN1
  set a := aC N (ν N) with ha_def
  set β := bC N (ν N) with hβ_def
  set E := clampField 1 f T with hEdef
  set h := testH φ a x ℓ with hh_def
  obtain ⟨Ch, -, hCh⟩ := testH_C3 hφ
  obtain ⟨hh3, hh0, hh1, -⟩ := hCh a ha x ℓ
  have hh1' : ContDiff ℝ 1 h := hh3.of_le (by norm_num)
  set A0 := Ch * (a ^ 2)⁻¹ with hA0
  set A1 := Ch * (a ^ 3)⁻¹ with hA1
  set m0 := ∫ y, f₀ y * presTransition P₂ Bm (ν N) E 0 0 h y with hm0def
  set V := presPathPotential ψ ξ a (fun _ => β) E N P₂ Bm (ν N) h 0 with hV
  have hbβ : ∀ σ ∈ Icc 0 0, (fun _ : ℝ => β) σ ≤ β := fun _ _ => le_rfl
  have hVm : Measurable (uncurry V) := measurable_presPathPotential hBm (ν N) hξ hψ ha
    continuous_const (fun _ => hbpos) hE.toIsLipSpaceField hh3.continuous hh0 N 0
  set c₀ := (N : ℝ) * (A1 * Real.exp ((1 + B) * 0) * ‖toPhaseL‖ * (2 * β)) with hc₀
  have hV0 : ∀ σ ∈ Icc 0 0, ∀ y, |V σ y| ≤ c₀ := fun σ hσ y =>
    abs_presPathPotential_le hBm (ν N) hξ (fun _ => hbpos) hE hB0 hB hh1' hh0 hh1 hbβ N σ hσ y
  have hm0K : |m0| ≤ A0 := by
    rw [hm0def]
    exact abs_integral_mul_le_of_admissible hf₀ fun z =>
      abs_presTransition_le_of_bound P₂ Bm (ν N) E 0 0 hh0 z
  -- the terminal observable and the compensator
  set Cn : Ω → ℝ := fun ω => (N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ ((Y 0 ω).1 j)
    with hCn
  set I : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..0, rieszT P₂ Bm (ν N) E φ a s 0 N
    (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
    (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Y s ω).1 i) x ℓ with hI
  set X : Ω → ℝ := fun ω => Cn ω - m0 - I ω with hX
  have hobs : ∀ (d : ℝ) (ω : Ω), pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 d m0 0) d 0
      (fun σ => Y σ ω) = Real.exp (d * N * X ω) := by
    intro d ω
    have hself : ∀ i, presTransition P₂ Bm (ν N) E 0 0 h (toPhaseL ((Y 0 ω).1 i, (Y 0 ω).2 i)) =
        kernelComponent φ a x ℓ ((Y 0 ω).1 i) := fun i => by
      rw [presTransition_self hBm (ν N) hE.toIsLipSpaceField]; rfl
    have hint : ∫ σ in (0 : ℝ)..0, V σ (Y σ ω) = N * I ω := by
      have h1 : ∫ σ in (0 : ℝ)..0, V σ (Y σ ω) = ∫ σ in (0 : ℝ)..0, (N : ℝ) *
          rieszT P₂ Bm (ν N) E φ a σ 0 N (fun i => toPhaseL ((Y σ ω).1 i, (Y σ ω).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N σ (Y σ ω).1 i) x ℓ :=
        intervalIntegral.integral_congr fun σ hσ => by
          rw [uIcc_of_le (le_refl (0 : ℝ))] at hσ
          exact presPathPotential_eq_mul_rieszT hN1 P₂ Bm (ν N) x ℓ hσ _
      rw [h1, intervalIntegral.integral_const_mul]
    have hsum : ∑ i, kernelComponent φ a x ℓ ((Y 0 ω).1 i) = N * Cn ω := by
      have : (N : ℝ) ≠ 0 := by positivity
      simp only [hCn]; rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
    unfold pathWeightObs presMarkObs cubeExpMark
    simp only [hself]
    rw [← Real.exp_sum, ← Real.exp_add, hint, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    congr 1
    simp only [hX]
    ring
  -- the exponential-moment bounds at `s = 0`: the launch law and the level-zero initial bound
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hp0 : 0 < p := pos_of_preparedLaw hY₀m hf₀ hχ hlaw
  have hR0 : 0 < R := by linarith
  have hpm := eq_mass_of_preparedLaw hY₀m hf₀ hη hLx0 hχ hR0 hN1 hp0 hlaw
  have hphalf : 1 / 2 ≤ p := by
    rw [hpm]; linarith [hN₀ η hη χ hχ N hNN₀ hN1 R hR]
  have hGm : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hLx0 hχ hR0 hN1).measurable
  have hGnn : ∀ y, 0 ≤ preparedDensityPS (N := N) χ η R p f₀ y :=
    preparedDensityPS_nonneg hf₀ hχ hp0.le
  have hgm0 : ∀ d : ℝ, Measurable (presMarkObs (N := N) P₂ Bm (ν N) E h 0 d m0 0) := fun d =>
    (continuous_presMarkObs hBm (ν N) hE.toIsLipSpaceField hh3.continuous hh0 0 d m0 0 N).measurable
  have hbd : ∀ d : ℝ, (d = dC N (ν N) ∨ d = -dC N (ν N)) →
      ∫ ω, pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 d m0 0) d 0 (fun σ => Y σ ω) ∂P ≤
        2 * Real.exp Ci * Real.exp (16 * R) := by
    intro d hd
    obtain ⟨hu0c, hu0b, hS, hsm⟩ := hinit hf₀ hMf hr P₂ Bm hBm E DE hE hM hB N (ν N) hN1 hν0 hν1
      ha1 0 ⟨le_rfl, le_rfl⟩ x ℓ d hd
    obtain ⟨-, hZN⟩ := hsm hism
    have hsm' : 2 * |d| * (Chi * (aC N (ν N) ^ 2)⁻¹) ≤ 1 := by
      have hdd := abs_d_mul_inv_sq (N := N) (ν := ν N) hN1 hd
      have : 2 * |d| * (Chi * (aC N (ν N) ^ 2)⁻¹) = 2 * Chi * (|d| * (aC N (ν N) ^ 2)⁻¹) := by
        ring
      rw [this, hdd]; exact hism
    have hmain := levelNormQ_prepared_init_exp_weight_le hf₀ hLx0 hr hMf hu0c hu0b hS hsm'
      (q := 1) (le_refl 1) ψ (aC N (ν N) / 2) (aC N (ν N)) hψ (by positivity) (by linarith)
      η χ R p N hη hχ hR0 hN1 hphalf (Nat.zero_le N)
    have hpw := cube_levelNormQ_zero_rpow_of_nonneg (N := N)
      (fun x => potentialSmooth ψ (aC N (ν N) / 2) x - potentialSmooth ψ (aC N (ν N)) x)
      (q := 1) one_pos (preparedDensityPS χ η R p f₀)
      (fun z : Phase1 => Real.exp (d * (presTransition P₂ Bm (ν N) E 0 0 h (toPhaseL z) -
        ∫ y, f₀ y * presTransition P₂ Bm (ν N) E 0 0 h y)))
      (by
        rw [markedMarginalCast_zero_eq_integral]
        exact integral_nonneg fun y => mul_nonneg (hGnn y)
          (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le))
    rw [markedMarginalCast_zero_eq_integral (Nat.zero_add N)] at hpw
    have hexp : Real.exp (Ci * Real.exp (-Lc N (ν N))) ≤ Real.exp Ci := Real.exp_le_exp.2 (by
      have : Real.exp (-Lc N (ν N)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith)
    have h1 : ∀ ω, pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 d m0 0) d 0
        (fun σ => Y σ ω) = presMarkObs P₂ Bm (ν N) E h 0 d m0 0 (Y₀ ω) := fun ω => by
      simp only [pathWeightObs, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one,
        hY.init ω]
    have hexp2 : ∫ ω, pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 d m0 0) d 0
        (fun σ => Y σ ω) ∂P =
        ∫ y : PS N, preparedDensityPS χ η R p f₀ y * presMarkObs P₂ Bm (ν N) E h 0 d m0 0 y := by
      simp_rw [h1]
      rw [← integral_map hY₀m.aemeasurable (hgm0 d).aestronglyMeasurable, hlaw,
        integral_withDensity_eq_integral_toReal_smul
          (f := fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) (ENNReal.measurable_ofReal.comp hGm)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [ENNReal.toReal_ofReal (hGnn y), smul_eq_mul]
    rw [hexp2]
    calc ∫ y : PS N, preparedDensityPS χ η R p f₀ y * presMarkObs P₂ Bm (ν N) E h 0 d m0 0 y
        = ∫ y : PS N, preparedDensityPS χ η R p f₀ y * ∏ j : Fin N,
            Real.exp (d * (presTransition P₂ Bm (ν N) E 0 0 h (toPhaseL (y.1 j, y.2 j)) -
              ∫ y, f₀ y * presTransition P₂ Bm (ν N) E 0 0 h y)) := rfl
      _ = _ := hpw.symm
      _ ≤ 2 * (∫ z, f₀ z * Real.exp (d * (presTransition P₂ Bm (ν N) E 0 0 h z -
            ∫ y, f₀ y * presTransition P₂ Bm (ν N) E 0 0 h y))) ^ N * initConstBd Lx r Mf ^ 0 *
          Real.exp (16 * R) := hmain
      _ ≤ 2 * Real.exp Ci * Real.exp (16 * R) := by
        rw [pow_zero, mul_one]
        gcongr
        exact hZN.trans hexp
  have hint : ∀ d : ℝ, Integrable
      (fun ω => pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 d m0 0) d 0 (fun σ => Y σ ω)) P := by
    intro d
    have hgm : Measurable (presMarkObs (N := N) P₂ Bm (ν N) E h 0 d m0 0) :=
      (continuous_presMarkObs hBm (ν N) hE.toIsLipSpaceField hh3.continuous hh0 0 d m0 0 N).measurable
    have hgb : ∀ y, |presMarkObs (N := N) P₂ Bm (ν N) E h 0 d m0 0 y| ≤
        Real.exp (|d| * (A0 + A0)) ^ N := fun y => abs_presMarkObs_le (ν N) E hh0 hm0K 0 d 0 y
    exact Integrable.of_bound
      (aestronglyMeasurable_pathWeightObs_exact hW hψ hξ ha continuous_const (fun _ => hbpos)
        hE.toIsLipSpaceField hY₀ hY hτ hYU hVm hgm d le_rfl)
      (Real.exp (|d| * (A0 + A0)) ^ N * Real.exp (|d| * (c₀ * 0)))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_pathWeightObs_le le_rfl hV0 hgb d _)
  -- the `ρ_t`-term (Duhamel) is absorbed into `r`
  set Aρ : ℝ := ∫ z, f 0 z * testH φ a x ℓ z with hAρ
  have hdu : |m0 - Aρ| ≤ rC N (ν N) := by
    have := hCd P₂ Bm hBm (ν N) ⟨hν0.le, hν1⟩ a ha ha1 0 ⟨le_rfl, hT.le⟩ x ℓ
    rw [mul_assoc] at this
    exact this.trans hs
  have hdN : dC N (ν N) * N = thetaC N (ν N) := by
    unfold dC; exact div_mul_cancel₀ _ (by positivity)
  set c := Real.exp (thetaC N (ν N) * rC N (ν N)) with hc
  have hcpos : 0 < c := Real.exp_pos _
  set K := 2 * Real.exp Ci * Real.exp (16 * R) with hK
  have hPp := meas_ge_le_of_integral_le (μ := P)
    (F := fun ω => pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 (dC N (ν N)) m0 0) (dC N (ν N)) 0
      (fun σ => Y σ ω)) (fun ω => by rw [hobs]; exact (Real.exp_pos _).le)
    (hint _) hcpos (hbd _ (Or.inl rfl))
  have hPm := meas_ge_le_of_integral_le (μ := P)
    (F := fun ω => pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 (-dC N (ν N)) m0 0)
      (-dC N (ν N)) 0 (fun σ => Y σ ω)) (fun ω => by rw [hobs]; exact (Real.exp_pos _).le)
    (hint _) hcpos (hbd _ (Or.inr rfl))
  have hsub : {ω | 2 * rC N (ν N) < |(Cn ω - Aρ) - I ω|} ⊆
      {ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 (dC N (ν N)) m0 0) (dC N (ν N)) 0
        (fun σ => Y σ ω)} ∪
      {ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 (-dC N (ν N)) m0 0)
        (-dC N (ν N)) 0 (fun σ => Y σ ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hX2 : rC N (ν N) < |X ω| := by
      have h1 : (Cn ω - Aρ) - I ω = X ω + (m0 - Aρ) := by simp only [hX]; ring
      rw [h1] at hω
      have h2 := abs_add_le (X ω) (m0 - Aρ)
      linarith
    rcases lt_abs.1 hX2 with hpos' | hneg
    · left
      simp only [Set.mem_ofPred_eq]
      rw [hobs, hdN]
      exact Real.exp_le_exp.2 (by nlinarith)
    · right
      simp only [Set.mem_ofPred_eq]
      rw [hobs]
      have : -dC N (ν N) * N * X ω = -(thetaC N (ν N) * X ω) := by rw [← hdN]; ring
      rw [this]
      exact Real.exp_le_exp.2 (by nlinarith)
  have hfin : K / c + K / c = 2 * (2 * Real.exp Ci) *
      Real.exp (16 * R - thetaC N (ν N) * rC N (ν N)) := by
    simp only [hK, hc]
    rw [Real.exp_sub]
    field_simp
    ring
  calc P {ω | 2 * rC N (ν N) < |(Cn ω - Aρ) - I ω|}
      ≤ P ({ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 (dC N (ν N)) m0 0)
          (dC N (ν N)) 0 (fun σ => Y σ ω)} ∪
        {ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h 0 (-dC N (ν N)) m0 0)
          (-dC N (ν N)) 0 (fun σ => Y σ ω)}) := measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (K / c) + ENNReal.ofReal (K / c) := add_le_add hPp hPm
    _ = ENNReal.ofReal (K / c + K / c) := by
        rw [ENNReal.ofReal_add (div_nonneg (by positivity) hcpos.le)
          (div_nonneg (by positivity) hcpos.le)]
    _ = ENNReal.ofReal (2 * (2 * Real.exp Ci) *
          Real.exp (16 * R - thetaC N (ν N) * rC N (ν N))) := by rw [hfin]

end TerminalFieldCoulomb.Cube
