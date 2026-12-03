import Mathlib
import TerminalFieldCoulomb.Cube.ResidualGlue
import TerminalFieldCoulomb.Cube.Parameters
import TerminalFieldCoulomb.Prescribed.PresDuhamel
import TerminalFieldCoulomb.Hierarchy.ApproxField
import TerminalFieldCoulomb.Hierarchy.ApproxConvergence

/-!
# `cube_residual` (the corresponding source passage, display `cube:residual`)

For the exact auxiliary system launched from the prepared law of an admissible `C¹` density `f₀`,
in the prescribed field `E = clampField 1 f T` of a `C¹` Vlasov–Poisson solution `f`, at a fixed
terminal time `t ∈ (0, T]` and a deterministic point `(x, ℓ)`:
`P(|D_t^ℓ(x) - ∫₀ᵗ (T_{s,t}c(s))^ℓ(x) ds| > 2r) ≤ C exp(16R - ϑ r)`,
`D_t^ℓ(x) = (K∗φ_a)^ℓ∗μ_t^x(x) - [(K∗φ_a)^ℓ∗ρ_t](x)`.

Proof: `cube_limits` at `s = t` for both signs `d = ±ϑ/N` bounds `E e^{±ϑ X}`, `X = D_t - ∫T c + (m - ρ-term)`;
`presTransition_self` identifies the terminal mark; Markov's inequality; `pres_duhamel` with
`ν log(2/a)/r → 0` (`cube_parameters`) absorbs `m - [(K∗φ_a)^ℓ∗ρ_t](x)` into `r`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u v

/-- Measurability of the path-weighted observable of the EXACT auxiliary solution (an a.e. limit of
the `ζ`-regularized ones). -/
theorem aestronglyMeasurable_pathWeightObs_exact {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} [IsProbabilityMeasure P] {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {g : PS N → ℝ} (hg : Measurable g)
    (d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    AEStronglyMeasurable (fun ω => pathWeightObs V g d s fun σ => Y σ ω) P := by
  set ζ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hζdef
  have hζ : ∀ n, 0 < ζ n := fun n => by positivity
  have hζ0 : Tendsto ζ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex := fun n => exists_zetaAux_strong hW hψ hξ (hζ n) ha hb hbpos hE ν Y₀ hY₀
  choose Yn hYn using hex
  have hmeas := fun n => aestronglyMeasurable_pathWeightObs hW
    (isLipschitzDrift_zetaAuxDrift hψ hξ (hζ n) ha hb hbpos hE N) (hY₀ 0) (hYn n) hVm hg d hs
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas ?_
  filter_upwards [zeta_pathwise_agreement_seq hW hψ hξ ha hb hbpos hE hY hτ hYU hζ hζ0 hYn]
    with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω s hs] with n hn
  exact pathWeightObs_congr hs fun σ hσ => (hn σ hσ).symm

/-- Markov's inequality for a nonnegative integrable observable. -/
theorem meas_ge_le_of_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) (hFi : Integrable F μ) {c K : ℝ}
    (hc : 0 < c) (hK : ∫ ω, F ω ∂μ ≤ K) : μ {ω | c ≤ F ω} ≤ ENNReal.ofReal (K / c) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF0) hFi c
  rw [← ofReal_measureReal (measure_ne_top μ {ω | c ≤ F ω})]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc, mul_comm]
  exact (h.trans hK)

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`cube_residual`** (the corresponding source passage, `cube:residual`).  Source order: `f₀` (and the solution `f`), then
`L₀`, `Lx ≥ L₀`, `ν, 𝓕` and the two windows, the horizon `T`, the terminal time `t ∈ (0, T]`, the
mollifiers; the constant `C` (the source's `C_T`) is chosen before `N`, `R`, `ξ`, the sample, `x, ℓ`;
then, eventually along `𝓕`, for the exact auxiliary system in the prescribed field
`E = clampField 1 f T` launched from the prepared law (`R ≥ 1`, `p` free):
`P(2r < |D_t^ℓ(x) - ∫₀ᵗ (T_{s,t}c)^ℓ(x) ds|) ≤ C exp(16R - ϑ r)` (`ϑ r = e^{L/16}`),
`D_t^ℓ(x) = (K∗φ_a)^ℓ∗μ_t^x(x) - ∫ f_t · testH`.  The field premises of `cube_limits` are discharged
(`approx_field_convergence`).  The constant depends on `t` (through `cube_limits`). -/
theorem cube_residual {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx →
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
    (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
    (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ {T : ℝ}, 0 < T → ∀ {t : ℝ}, 0 < t → t ≤ T →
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
        |((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ (aC N (ν N)) x ℓ ((Y t ω).1 j) -
            ∫ z, f t z * testH φ (aC N (ν N)) x ℓ z) -
          ∫ s in (0 : ℝ)..t, rieszT P₂ Bm (ν N) (clampField 1 f T) φ (aC N (ν N)) s t N
            (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
            (fun i => clipTerm ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N s
              (Y s ω).1 i) x ℓ|} ≤
        ENNReal.ofReal (C * Real.exp (16 * R - thetaC N (ν N) * rC N (ν N))) := by
  obtain ⟨L₀, hL₀⟩ := cube_limits.{u, v} hf₀
  refine ⟨L₀, fun Lx hLx ν 𝓕 hpos h𝓕 hL hcond T hT t ht htT ψ φ hψ hφ => ?_⟩
  have hcont : Continuous f₀ := hf₀.2.1.continuous
  have hcs : HasCompactSupport f₀ := hf₀.2.2.1
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, ∀ z, f₀ z ≤ Mf := by
    obtain ⟨Mf, hMf⟩ := hcont.bddAbove_range_of_hasCompactSupport hcs
    exact ⟨Mf, fun z => hMf ⟨z, rfl⟩⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Phase)
    exact ⟨r, fun z hz => by simpa using hr (subset_tsupport _ hz)⟩
  obtain ⟨DE, M, B, hM0, hB0, hE, hM, hB, -, huc, -⟩ := approx_field_convergence hT.le hf hfs
  obtain ⟨A₀, hA₀, hev⟩ := hL₀ Lx hLx hpos h𝓕 hL hcond ht r Mf hMf hr hψ hφ M B hB0
  obtain ⟨Cd, hCd0, hCd⟩ := pres_duhamel.{u} hT.le hf hfs hf₀ hφ
  refine ⟨2 * A₀ * Real.exp t, by positivity, ?_⟩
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
  filter_upwards [hev, hpar, hsmall, cube_absorbed_scalars_eventually hpos h𝓕 hL hcond 0]
    with N hN hp hs hsc
  obtain ⟨hN1, ha, -, -, -, -, -, hbpos, -, -, -⟩ := hsc
  intro Ω mΩ P ℱ _ W hW ξ hξ Y₀ hY₀ τ Y hY hτ hYU χ η R p hη hη2 hχ hχ2 hR hlaw Ω₂ _ P₂ _ Bm hBm
    x ℓ
  have hν0 := hpos N hN1
  have ha1 : aC N (ν N) < 1 := hp.2.2.2.1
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
  set m0 := ∫ y, f₀ y * presTransition P₂ Bm (ν N) E 0 t h y with hm0def
  set V := presPathPotential ψ ξ a (fun _ => β) E N P₂ Bm (ν N) h t with hV
  have hbβ : ∀ σ ∈ Icc 0 t, (fun _ : ℝ => β) σ ≤ β := fun _ _ => le_rfl
  have hVm : Measurable (uncurry V) := measurable_presPathPotential hBm (ν N) hξ hψ ha
    continuous_const (fun _ => hbpos) hE.toIsLipSpaceField hh3.continuous hh0 N t
  set c₀ := (N : ℝ) * (A1 * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β)) with hc₀
  have hV0 : ∀ σ ∈ Icc 0 t, ∀ y, |V σ y| ≤ c₀ := fun σ hσ y =>
    abs_presPathPotential_le hBm (ν N) hξ (fun _ => hbpos) hE hB0 hB hh1' hh0 hh1 hbβ N σ hσ y
  have hm0K : |m0| ≤ A0 := by
    rw [hm0def]
    exact abs_integral_mul_le_of_admissible hf₀ fun z =>
      abs_presTransition_le_of_bound P₂ Bm (ν N) E 0 t hh0 z
  -- the terminal observable and the compensator
  set Cn : Ω → ℝ := fun ω => (N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ ((Y t ω).1 j)
    with hCn
  set I : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..t, rieszT P₂ Bm (ν N) E φ a s t N
    (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
    (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Y s ω).1 i) x ℓ with hI
  set X : Ω → ℝ := fun ω => Cn ω - m0 - I ω with hX
  have hobs : ∀ (d : ℝ) (ω : Ω), pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t d m0 t) d t
      (fun σ => Y σ ω) = Real.exp (d * N * X ω) := by
    intro d ω
    have hself : ∀ i, presTransition P₂ Bm (ν N) E t t h (toPhaseL ((Y t ω).1 i, (Y t ω).2 i)) =
        kernelComponent φ a x ℓ ((Y t ω).1 i) := fun i => by
      rw [presTransition_self hBm (ν N) hE.toIsLipSpaceField]; rfl
    have hint : ∫ σ in (0 : ℝ)..t, V σ (Y σ ω) = N * I ω := by
      have h1 : ∫ σ in (0 : ℝ)..t, V σ (Y σ ω) = ∫ σ in (0 : ℝ)..t, (N : ℝ) *
          rieszT P₂ Bm (ν N) E φ a σ t N (fun i => toPhaseL ((Y σ ω).1 i, (Y σ ω).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N σ (Y σ ω).1 i) x ℓ :=
        intervalIntegral.integral_congr fun σ hσ => by
          rw [uIcc_of_le ht.le] at hσ
          exact presPathPotential_eq_mul_rieszT hN1 P₂ Bm (ν N) x ℓ hσ _
      rw [h1, intervalIntegral.integral_const_mul]
    have hsum : ∑ i, kernelComponent φ a x ℓ ((Y t ω).1 i) = N * Cn ω := by
      have : (N : ℝ) ≠ 0 := by positivity
      simp only [hCn]; rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
    unfold pathWeightObs presMarkObs cubeExpMark
    simp only [hself]
    rw [← Real.exp_sum, ← Real.exp_add, hint, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    congr 1
    simp only [hX]
    ring
  -- the exponential-moment bounds from `cube_limits` at `s = t`
  have hbd : ∀ d : ℝ, (d = dC N (ν N) ∨ d = -dC N (ν N)) →
      ∫ ω, pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t d m0 t) d t (fun σ => Y σ ω) ∂P ≤
        A₀ * Real.exp (16 * R + t) := fun d hd =>
    hN hW hξ hE hM hB huc hY₀ hY hτ hYU hη hη2 hχ hχ2 hR hlaw P₂ Bm hBm x ℓ d m0 hd rfl t
      ⟨ht.le, le_rfl⟩
  have hint : ∀ d : ℝ, Integrable
      (fun ω => pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t d m0 t) d t (fun σ => Y σ ω)) P := by
    intro d
    have hgm : Measurable (presMarkObs (N := N) P₂ Bm (ν N) E h t d m0 t) :=
      (continuous_presMarkObs hBm (ν N) hE.toIsLipSpaceField hh3.continuous hh0 t d m0 t N).measurable
    have hgb : ∀ y, |presMarkObs (N := N) P₂ Bm (ν N) E h t d m0 t y| ≤
        Real.exp (|d| * (A0 + A0)) ^ N := fun y => abs_presMarkObs_le (ν N) E hh0 hm0K t d t y
    exact Integrable.of_bound
      (aestronglyMeasurable_pathWeightObs_exact hW hψ hξ ha continuous_const (fun _ => hbpos)
        hE.toIsLipSpaceField hY₀ hY hτ hYU hVm hgm d ht.le)
      (Real.exp (|d| * (A0 + A0)) ^ N * Real.exp (|d| * (c₀ * t)))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_pathWeightObs_le ht.le hV0 hgb d _)
  -- the `ρ_t`-term (Duhamel) is absorbed into `r`
  set Aρ : ℝ := ∫ z, f t z * testH φ a x ℓ z with hAρ
  have hdu : |m0 - Aρ| ≤ rC N (ν N) := by
    have := hCd P₂ Bm hBm (ν N) ⟨hν0.le, hν1⟩ a ha ha1 t ⟨ht.le, htT⟩ x ℓ
    rw [mul_assoc] at this
    exact this.trans hs
  have hdN : dC N (ν N) * N = thetaC N (ν N) := by
    unfold dC; exact div_mul_cancel₀ _ (by positivity)
  set c := Real.exp (thetaC N (ν N) * rC N (ν N)) with hc
  have hcpos : 0 < c := Real.exp_pos _
  set K := A₀ * Real.exp (16 * R + t) with hK
  have hPp := meas_ge_le_of_integral_le (μ := P)
    (F := fun ω => pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t (dC N (ν N)) m0 t) (dC N (ν N)) t
      (fun σ => Y σ ω)) (fun ω => by rw [hobs]; exact (Real.exp_pos _).le)
    (hint _) hcpos (hbd _ (Or.inl rfl))
  have hPm := meas_ge_le_of_integral_le (μ := P)
    (F := fun ω => pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t (-dC N (ν N)) m0 t)
      (-dC N (ν N)) t (fun σ => Y σ ω)) (fun ω => by rw [hobs]; exact (Real.exp_pos _).le)
    (hint _) hcpos (hbd _ (Or.inr rfl))
  have hsub : {ω | 2 * rC N (ν N) < |(Cn ω - Aρ) - I ω|} ⊆
      {ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t (dC N (ν N)) m0 t) (dC N (ν N)) t
        (fun σ => Y σ ω)} ∪
      {ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t (-dC N (ν N)) m0 t)
        (-dC N (ν N)) t (fun σ => Y σ ω)} := by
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
  have hfin : K / c + K / c = 2 * A₀ * Real.exp t *
      Real.exp (16 * R - thetaC N (ν N) * rC N (ν N)) := by
    simp only [hK, hc]
    rw [Real.exp_sub, Real.exp_add]
    field_simp
    ring
  calc P {ω | 2 * rC N (ν N) < |(Cn ω - Aρ) - I ω|}
      ≤ P ({ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t (dC N (ν N)) m0 t)
          (dC N (ν N)) t (fun σ => Y σ ω)} ∪
        {ω | c ≤ pathWeightObs V (presMarkObs P₂ Bm (ν N) E h t (-dC N (ν N)) m0 t)
          (-dC N (ν N)) t (fun σ => Y σ ω)}) := measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (K / c) + ENNReal.ofReal (K / c) := add_le_add hPp hPm
    _ = ENNReal.ofReal (K / c + K / c) := by
        rw [ENNReal.ofReal_add (div_nonneg (by positivity) hcpos.le)
          (div_nonneg (by positivity) hcpos.le)]
    _ = ENNReal.ofReal (2 * A₀ * Real.exp t *
          Real.exp (16 * R - thetaC N (ν N) * rC N (ν N))) := by rw [hfin]

end TerminalFieldCoulomb.Cube
