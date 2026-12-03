import Mathlib
import TerminalFieldCoulomb.Hierarchy.RecLaunchPrepared
import TerminalFieldCoulomb.Hierarchy.ZetaLimitOrdinary
import TerminalFieldCoulomb.Hierarchy.ApproxField
import TerminalFieldCoulomb.Hierarchy.BarrierLargeN
import TerminalFieldCoulomb.Hierarchy.ParamConsumers
import TerminalFieldCoulomb.Hierarchy.TestWVelSup
import TerminalFieldCoulomb.Prescribed.PresPrescribed
import TerminalFieldCoulomb.Existence.StandardLaunchExists

/-!
# The exponential moment of the empirical field (`rec_exp_moment`; the corresponding source passage)

Source (the corresponding source passage): "Proposition `prop:prescribed` gives `κA₁ ≤ C_T/m` and `D(s) ≤ C_T|d|(t−s)m`. Thus
eq:zero, eq:barrier, and the normalizer estimate imply, for either sign of `d`,
`log E_aux exp(Nd[(K_a*μ_t^x)^ℓ(x) − E^ℓ(t,x)]) ≤ log 2 + 16R + C_* N|d|(νm + a² + |d|/a + am
+ m∫₀ᵗ(t−s)b(s)ds)`. The constant `C_*` here is independent of `A` and of `R`."

Inputs: `hier_zeta_limit` (its mass conjunct: eq:zero and eq:barrier at `k = 0`, `s = t` for the
exact uncut auxiliary law, W/W′ form), `prop_prescribed` (normalizer; `L^p(σ)` gradient bound,
`p = q/(q−1)`), `prep_parameters` (eq:budget; `a^{−3/q} ≤ e³` discharges `κ|d|a⁻³ = a^{−3/q}/m
≤ e³/m → 0` and `D ≤ C e³|d|(t−s)m`; `|d|a⁻² = 1/m ≤ 1`), `budget_consequences`
(`q b² ≤ ν` on `[0,T]`), `tendsto_q_kappa_sq_div` (`qκ²/ν → 0`), `approx_field_convergence`
(the Vlasov–Poisson field `E = clampField 1 f T` with bounded `E, D_xE`, `D_xE` uniformly
continuous). The prescribed tests are realized on a standard Brownian motion from
`exists_standardLaunch` (the tests do not depend on that choice; no Brownian space is assumed).

* `velLpD_comp_toPhaseL_le`: `D = ‖∇_v w‖_{L^p(σ)}` of the transported mark is bounded by the
  `prop_prescribed` `L^p(σ)` bound (no differentiability needed: `fderiv = 0` off it).
* `tendsto_mParam_atTop`: `a → 0`, `m → ∞`.
* `tendsto_kappa_d_inv_cube`: `κ · c|d|a⁻³ → 0` for `d = ±a²/m`.
* `rec_exp_moment_algebra`: the deterministic combination.
* `rec_exp_moment`: the node, for `Ω : Type` (the universe of the frozen roots); the solution is
  assumed collision-free before its lifetime only almost surely (`recLaunch_lifetime_everywhere`),
  and `exists_aux_solution_prepared` shows such a solution exists from the prepared launch.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

/-- `|∇_u (F ∘ toPhaseL)| ≤ |∇_v F| ∘ toPhaseL` everywhere (equality where differentiable). -/
theorem velDerivNorm_comp_toPhaseL_le (F : Phase → ℝ) (z : Phase1) :
    velDerivNorm (fun z' => F (toPhaseL z')) z ≤ velGrad F (toPhaseL z) := by
  by_cases hd : DifferentiableAt ℝ (fun z' => F (toPhaseL z')) z
  · exact (velDerivNorm_comp_toPhaseL hd).le
  · unfold velDerivNorm
    rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.zero_comp, norm_zero]
    exact norm_nonneg _

/-- `D = ‖∇_v w‖_{L^p(σ)}` of the transported mark from the `L^p(σ)` bound of `prop_prescribed`. -/
theorem velLpD_comp_toPhaseL_le {F : Phase → ℝ} {p : ℝ} (hp : 0 < p) {B : ℝ} (hB0 : 0 ≤ B)
    (h : (∫⁻ z, ENNReal.ofReal (velGrad F z ^ p * presWeight z)) ^ (1 / p) ≤ ENNReal.ofReal B) :
    velLpD p (fun z => F (toPhaseL z)) ≤ B := by
  unfold velLpD
  set I := ∫⁻ z : Phase, ‖velGradVec (fun z => F (toPhaseL z)) (WithLp.ofLp z)‖ₑ ^ p *
    ENNReal.ofReal (Comparison.sigmaW z) with hI
  have hle : I ≤ ∫⁻ z, ENNReal.ofReal (velGrad F z ^ p * presWeight z) := by
    refine lintegral_mono fun z => ?_
    have hσ : Comparison.sigmaW z = presWeight z := rfl
    have hz : toPhaseL (WithLp.ofLp z) = z := rfl
    have hv0 : 0 ≤ velDerivNorm (fun z => F (toPhaseL z)) (WithLp.ofLp z) := norm_nonneg _
    rw [hσ, ← ofReal_norm, norm_velGradVec, ENNReal.ofReal_rpow_of_nonneg hv0 hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hv0 _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by unfold presWeight; positivity))
    refine Real.rpow_le_rpow hv0 ?_ hp.le
    simpa [hz] using velDerivNorm_comp_toPhaseL_le F (WithLp.ofLp z)
  have h1 : I ^ (1 / p) ≤ ENNReal.ofReal B :=
    (ENNReal.rpow_le_rpow hle (by positivity)).trans h
  rw [ENNReal.toReal_rpow]
  exact ENNReal.toReal_le_of_le_ofReal hB0 h1

/-- `a = max {N^{-1/3}, ν_N} → 0` and `m = log (2/a) → ∞`. -/
theorem tendsto_mParam_atTop {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hν0 : Tendsto ν atTop (𝓝 0)) :
    Tendsto (fun N => aParam N (ν N)) atTop (𝓝 0) ∧
      Tendsto (fun N => mParam N (ν N)) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun N => aParam N (ν N)) atTop (𝓝 0) := by
    simpa [aParam] using h1.max hν0
  have hapos : ∀ᶠ N : ℕ in atTop, 0 < aParam N (ν N) := by
    filter_upwards [eventually_ge_atTop 1] with N hN using aParam_pos hN (hpos N hN)
  refine ⟨ha, ?_⟩
  have hinv : Tendsto (fun N => (aParam N (ν N))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ha, hapos⟩)
  have h2 : Tendsto (fun N => 2 / aParam N (ν N)) atTop atTop := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  exact Real.tendsto_log_atTop.comp h2

/-- `∫₀ᵗ (t - s)(κ + b s) ds = κ t²/2 + ∫₀ᵗ (t - s) b s ds`. -/
theorem integral_sub_mul_add {b : ℝ → ℝ} (hb : Continuous b) (κ t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) * (κ + b s) =
      κ * (t ^ 2 / 2) + ∫ s in (0 : ℝ)..t, (t - s) * b s := by
  have e : (fun s => (t - s) * (κ + b s)) = fun s => κ * (t - s) + (t - s) * b s := by
    funext s; ring
  have h1 : ∫ s in (0 : ℝ)..t, (t - s) = t ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ => t) (g := fun s => s)
      ((continuous_const).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    simp
    ring
  rw [e, intervalIntegral.integral_add ((by fun_prop : Continuous fun s => κ * (t - s)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s => (t - s) * b s).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, h1]

/-- The deterministic step of the corresponding source passage: from the terminal-mass bound, the normalizer estimate and the
bound on `∫ D(κ + b)`, the bound on `log E exp(N d [(K_a * μ)^ℓ(x) - E^ℓ(t,x)])`. -/
theorem rec_exp_moment_algebra {N : ℕ} {I Z Cs Cp R J d E ν m a K X : ℝ} (hN : (0 : ℝ) < N)
    (hI : 0 < I) (hZ : 0 < Z) (hCs : 0 ≤ Cs)
    (hmass : Z⁻¹ ^ N * I ≤ 2 * Real.exp (16 * R) * Real.exp (Cs * N * J))
    (hnorm : |Real.log Z - d * E| ≤ Cp * (|d| * (ν * m + a ^ 2) + d ^ 2 / a))
    (hJ : J ≤ K * X) :
    Real.log (Real.exp (-(N * d * E)) * I) ≤
      Real.log 2 + 16 * R + N * (Cp * (|d| * (ν * m + a ^ 2) + d ^ 2 / a)) + Cs * N * (K * X) := by
  have hZN : 0 < Z ^ N := pow_pos hZ _
  have h1 : I ≤ Z ^ N * (2 * Real.exp (16 * R) * Real.exp (Cs * N * J)) := by
    rw [inv_pow] at hmass
    rwa [inv_mul_le_iff₀ hZN] at hmass
  have hlogI : Real.log I ≤ N * Real.log Z + (Real.log 2 + 16 * R + Cs * N * J) := by
    have h2 := Real.log_le_log hI h1
    rw [Real.log_mul hZN.ne' (by positivity), Real.log_pow, Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_exp] at h2
    linarith
  rw [Real.log_mul (by positivity) hI.ne', Real.log_exp]
  have h3 : (N : ℝ) * (Real.log Z - d * E) ≤ N * (Cp * (|d| * (ν * m + a ^ 2) + d ^ 2 / a)) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnorm) hN.le
  have h4 : Cs * N * J ≤ Cs * N * (K * X) := mul_le_mul_of_nonneg_left hJ (by positivity)
  nlinarith


/-- `κ = a^{1−3/q} = a · a^{−3/q}`. -/
theorem kappa_eq_mul {a q : ℝ} (ha : 0 < a) :
    Comparison.kappa a q = a * a ^ (-3 / q) := by
  unfold Comparison.kappa
  rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one, neg_div]

/-- The `κ`-hypothesis of `lem:comparison` at the parameters of `eq:pars` with `d = ± a²/m`:
`κ |d| a⁻³ = a^{-3/q}/m ≤ e³/m → 0` (eq:budget, the corresponding source passage, the corresponding source passage). -/
theorem tendsto_kappa_d_inv_cube {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hν0 : Tendsto ν atTop (𝓝 0))
    (hb : ∀ᶠ N : ℕ in atTop, aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) ≤ Real.exp 3)
    (c : ℝ) :
    Tendsto (fun N => Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) *
      (c * |aParam N (ν N) ^ 2 / mParam N (ν N)| * (aParam N (ν N) ^ 3)⁻¹)) atTop (𝓝 0) := by
  have hm := (tendsto_mParam_atTop hpos hν0).2
  have hup : Tendsto (fun N => |c| * Real.exp 3 / mParam N (ν N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [eventually_ge_atTop 1, hb, hm.eventually_ge_atTop 1] with N hN hbN hmN
  have ha := aParam_pos hN (hpos N hN)
  have hm0 : 0 < mParam N (ν N) := by linarith
  have h0 : 0 ≤ aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) := Real.rpow_nonneg ha.le _
  rw [kappa_eq_mul ha, abs_of_nonneg (by positivity : 0 ≤ aParam N (ν N) ^ 2 / mParam N (ν N))]
  have e : aParam N (ν N) * aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) *
      (c * (aParam N (ν N) ^ 2 / mParam N (ν N)) * (aParam N (ν N) ^ 3)⁻¹) =
      c * aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) / mParam N (ν N) := by
    field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos hm0]
  gcongr

set_option maxHeartbeats 1600000 in
/-- **`rec_exp_moment`** (the corresponding source passage): for the exact uncut auxiliary dynamics with the parameters of
`eq:pars` (`a, m, q, R, b = R a m³ e^{A s √m}`), the prescribed field `E` (the Vlasov–Poisson
field), the prepared launch and `d = ± a²/m`, for all large `N`, every `0 ≤ t ≤ T`, `x`, `ℓ`:

`log E_aux exp(N d [(K_a * μ_t^x)^ℓ(x) − E^ℓ(t,x)])
   ≤ log 2 + 16R + C_* N|d| (ν m + a² + |d|/a + a m + m ∫₀ᵗ (t − s) b(s) ds)`,

with `C_*` chosen before `A` (hence independent of `A` and of `R`). The window threshold `C_T` is
that of `prep_parameters` for the given `A`. The solution is only assumed collision-free before
its lifetime almost surely (the prepared launch is collision-free only a.s.). -/
theorem rec_exp_moment {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {T : ℝ} (hT : 0 < T) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ A : ℝ, 0 ≤ A →
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
    ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift ψ ξ (aParam N (ν N)) (bParam A N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ = volume.withDensity fun y =>
          ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y))
        (t : ℝ), t ∈ Icc 0 T → ∀ (x : Space) (ℓ : Fin 3) (d : ℝ),
        (d = aParam N (ν N) ^ 2 / mParam N (ν N) ∨ d = -(aParam N (ν N) ^ 2 / mParam N (ν N))) →
        Real.log (∫ ω, Real.exp (N * d * ((N : ℝ)⁻¹ * ∑ j : Fin N,
            kernelComponent φ (aParam N (ν N)) x ℓ ((Y t ω).1 j) - coulombField f t x ℓ)) ∂P) ≤
          Real.log 2 + 16 * RParam N (ν N) + Cst * N * |d| *
            (ν N * mParam N (ν N) + aParam N (ν N) ^ 2 + |d| / aParam N (ν N) +
              aParam N (ν N) * mParam N (ν N) +
              mParam N (ν N) * ∫ s in (0 : ℝ)..t, (t - s) * bParam A N (ν N) s) := by
  obtain ⟨DE, ME, BE, -, hBE0, hE, hEM, hBE, -, huc, -⟩ := approx_field_convergence hT.le hf hfs
  obtain ⟨L₁, hL₁⟩ := hier_zeta_limit.{0} hf₀ hφ
  obtain ⟨Cp, hCp1, hCp⟩ := prop_prescribed.{0} hT.le hf hfs hf₀ hφ
  obtain ⟨Ω₁, m₁, P₁, hP₁, X₀₁, V₀₁, W₁, hL₁std⟩ := exists_standardLaunch hf₀ 1
  have hBm := IsStandardLaunch.isBrownian3 hL₁std 0
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨-, Cs, CA, -, hCs, -, hmass, -⟩ := hL₁ L hL hT ME BE hBE0
  have hCp0 : 0 ≤ Cp := by linarith
  set Cst := Cp + Cs * Cp * Real.exp 3 * (1 + Real.exp 3 * T ^ 2) with hCst
  refine ⟨Cst, by positivity, fun A hA => ?_⟩
  obtain ⟨C_T, hC_T, hprep⟩ := prep_parameters A T
  refine ⟨C_T, hC_T, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨hlim1, hlim2, hb3, hbasic⟩ := hprep ν hpos hν0 hwin
  obtain ⟨c, hc, hwin'⟩ := hwin
  have hΓ := tendsto_gammaN_atTop hpos hν0 (by linarith) hwin'
  have hqk := (tendsto_q_kappa_sq_div hpos hlim2 hb3).2
  have hbud := (budget_consequences A T hA hpos hν0 hlim1).2
  set qs : ℕ → ℝ := fun N => (qParam N (ν N) : ℝ) with hqs
  set as : ℕ → ℝ := fun N => aParam N (ν N) with has
  set ds : ℕ → ℝ := fun N => aParam N (ν N) ^ 2 / mParam N (ν N) with hds
  have hq4 : ∀ᶠ N in atTop, 4 ≤ qs N := Eventually.of_forall fun N => four_le_qParam
  have hνev : ∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1 := by
    filter_upwards [hbasic, eventually_ge_atTop 1] with N h hN using ⟨hpos N hN, h.2.2.2.1⟩
  have hκ := tendsto_kappa_d_inv_cube hpos hν0 hb3 (CA * T)
  have hκp : Tendsto (fun N => Comparison.kappa (as N) (qs N) * (CA * |ds N| * T * (as N ^ 3)⁻¹))
      atTop (𝓝 0) := by
    refine hκ.congr fun N => ?_
    simp only [has, hqs, hds]; ring
  have hκm : Tendsto (fun N => Comparison.kappa (as N) (qs N) * (CA * |(-ds) N| * T *
      (as N ^ 3)⁻¹)) atTop (𝓝 0) := by
    refine hκp.congr fun N => ?_
    simp only [Pi.neg_apply, abs_neg]
  obtain ⟨N0p, hN0p⟩ := hmass qs ν as ds hq4 hνev hqk hκp
  obtain ⟨N0m, hN0m⟩ := hmass qs ν as (-ds) hq4 hνev hqk hκm
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hbasic.and (hb3.and (hbud.and
    ((hΓ.eventually_ge_atTop 0).and (eventually_ge_atTop 1)))))
  refine ⟨max (max N0p N0m) N1, fun N hN Ω mΩ P _ ℱ W W' hW' hae ψ ξ hψ hξ η χ p hη hη2 hχ hχ2 hp
    Y₀ hY₀ τ Y hY hτ hYU hlaw t ht x ℓ d hd => ?_⟩
  have hNp : N0p ≤ N := (le_max_left _ _).trans (le_max_left _ _) |>.trans hN
  have hNm : N0m ≤ N := (le_max_right _ _).trans (le_max_left _ _) |>.trans hN
  obtain ⟨⟨ha0, ha1, ha2e, hν1, hm1, -⟩, hb3N, hbudN, hΓN, hN1⟩ := hN1 N (le_of_max_le_right hN)
  have hνN : 0 < ν N := hpos N hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hR1 : 1 ≤ RParam N (ν N) := by unfold RParam; exact Real.one_le_exp (by positivity)
  have hqbt : ∀ s ∈ Icc 0 t, qs N * bParam A N (ν N) s ^ 2 ≤ ν N := fun s hs => by
    have := hbudN s ⟨hs.1, hs.2.trans ht.2⟩
    rwa [div_le_one hνN] at this
  have hd' : |d| * (aParam N (ν N) ^ 2)⁻¹ ≤ 1 := (abs_d_mul_inv_sq_le hN1 hνN ha2e hd).2
  obtain ⟨τ', hY', hτ', hYU', -⟩ := recLaunch_lifetime_everywhere hY hτ hYU
  have hbc := continuous_bParam A N (ν N)
  have hbpos : ∀ s, 0 < bParam A N (ν N) s := fun s => bParam_pos A s hN1 hνN hν1
  set Zc := testZ P₁ (W₁ 0) (ν N) (clampField 1 f T) f₀ φ (aParam N (ν N)) x ℓ d t with hZc
  set J := ∫ u in (0 : ℝ)..t, velLpD (qs N / (qs N - 1))
      (fun z => testW P₁ (W₁ 0) (ν N) (clampField 1 f T) f₀ φ (aParam N (ν N)) x ℓ d t u
        (toPhaseL z)) * (Comparison.kappa (aParam N (ν N)) (qs N) + bParam A N (ν N) u) with hJ
  set I := ∫ ω, Real.exp (d * ∑ j : Fin N, kernelComponent φ (aParam N (ν N)) x ℓ ((Y t ω).1 j))
    ∂P with hI
  -- the terminal mass (eq:zero + eq:barrier at the exact law)
  have hmassd : Zc⁻¹ ^ N * I ≤ 2 * Real.exp (16 * RParam N (ν N)) * Real.exp (Cs * N * J) := by
    rcases hd with h | h
    · subst h
      exact hN0p N hNp hN1 P ℱ hW' hae hψ hξ ha0 hbc hbpos hE hEM hBE huc hη hη2 hχ hχ2 hR1 hp
        hY₀ hY' hτ' hYU' hlaw ht.1 ht.2 ha1 x ℓ hd' P₁ (W₁ 0) hBm hqbt
    · subst h
      exact hN0m N hNm hN1 P ℱ hW' hae hψ hξ ha0 hbc hbpos hE hEM hBE huc hη hη2 hχ hχ2 hR1 hp
        hY₀ hY' hτ' hYU' hlaw ht.1 ht.2 ha1 x ℓ hd' P₁ (W₁ 0) hBm hqbt
  -- prop:prescribed: the normalizer and `D(u) ≤ C|d|(t-u) a^{-3/q} m^{1/p}`
  obtain ⟨hnorm, hw⟩ := hCp P₁ (W₁ 0) hBm (ν N) ⟨hνN.le, hν1⟩ (aParam N (ν N)) ha0 ha1 t ht x ℓ d
    hd'
  have hq4N : (4 : ℝ) ≤ qs N := four_le_qParam
  set a := aParam N (ν N) with ha
  set m := mParam N (ν N) with hm
  set κ := Comparison.kappa a (qs N) with hκdef
  have hm0 : 0 ≤ m := by linarith
  have hp1 : 1 ≤ qs N / (qs N - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hpexp : -3 * (1 - 1 / (qs N / (qs N - 1))) = -3 / qs N := by
    field_simp; ring
  have hmp : m ^ (1 / (qs N / (qs N - 1))) ≤ m := by
    conv_rhs => rw [← Real.rpow_one m]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by rw [div_le_one (by linarith)]; linarith)
  set K := Cp * Real.exp 3 * |d| * m with hK
  have hD : ∀ u ∈ Icc 0 t, velLpD (qs N / (qs N - 1))
      (fun z => testW P₁ (W₁ 0) (ν N) (clampField 1 f T) f₀ φ a x ℓ d t u (toPhaseL z)) ≤
      K * (t - u) := by
    intro u hu
    have hLp := (hw u hu).2.2 (qs N / (qs N - 1)) hp1
    have htu : 0 ≤ t - u := by linarith [hu.2]
    have hB0 : 0 ≤ Cp * |d| * (t - u) * a ^ (-3 * (1 - 1 / (qs N / (qs N - 1)))) *
        Real.log (2 / a) ^ (1 / (qs N / (qs N - 1))) := by positivity
    refine (velLpD_comp_toPhaseL_le (by linarith) hB0 hLp).trans ?_
    rw [hpexp]
    have hlog : Real.log (2 / a) = m := rfl
    rw [hlog]
    have h3 : a ^ (-3 / qs N) ≤ Real.exp 3 := hb3N
    have h30 : 0 ≤ a ^ (-3 / qs N) := Real.rpow_nonneg ha0.le _
    have hmp0 : 0 ≤ m ^ (1 / (qs N / (qs N - 1))) := Real.rpow_nonneg hm0 _
    calc Cp * |d| * (t - u) * a ^ (-3 / qs N) * m ^ (1 / (qs N / (qs N - 1)))
        ≤ Cp * |d| * (t - u) * Real.exp 3 * m := by gcongr
      _ = K * (t - u) := by rw [hK]; ring
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg ha0.le _
  have hκa : κ ≤ Real.exp 3 * a := by
    rw [hκdef, kappa_eq_mul ha0]
    have h3 : a ^ (-3 / qs N) ≤ Real.exp 3 := hb3N
    nlinarith
  have hK0 : 0 ≤ K := by positivity
  set X := ∫ u in (0 : ℝ)..t, (t - u) * (κ + bParam A N (ν N) u) with hX
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg ht.1 fun u hu => by
    have := hbpos u
    nlinarith [hu.2]
  have hJle : J ≤ K * X := by
    by_cases hint : IntervalIntegrable (fun u => velLpD (qs N / (qs N - 1))
        (fun z => testW P₁ (W₁ 0) (ν N) (clampField 1 f T) f₀ φ a x ℓ d t u (toPhaseL z)) *
        (κ + bParam A N (ν N) u)) volume 0 t
    · rw [hX, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 hint
        ((by fun_prop : Continuous fun u => K * ((t - u) * (κ + bParam A N (ν N) u))).intervalIntegrable
          _ _) fun u hu => ?_
      have := hbpos u
      calc velLpD (qs N / (qs N - 1))
            (fun z => testW P₁ (W₁ 0) (ν N) (clampField 1 f T) f₀ φ a x ℓ d t u (toPhaseL z)) *
            (κ + bParam A N (ν N) u) ≤ K * (t - u) * (κ + bParam A N (ν N) u) :=
            mul_le_mul_of_nonneg_right (hD u hu) (by positivity)
        _ = K * ((t - u) * (κ + bParam A N (ν N) u)) := by ring
    · rw [hJ, intervalIntegral.integral_undef hint]
      positivity
  -- `I > 0` and the centred integrand
  obtain ⟨hgc, Cg, hgC⟩ := expKernelSum_cont_bdd (N := N) hφ ha0 x ℓ d
  have hYm : Measurable (Y t) := (hY'.adapted t).mono (ℱ.le t) le_rfl
  have hIint : Integrable (fun ω => Real.exp (d * ∑ j : Fin N,
      kernelComponent φ a x ℓ ((Y t ω).1 j))) P :=
    Integrable.of_bound (hgc.measurable.comp hYm).aestronglyMeasurable Cg
      (Eventually.of_forall fun ω => hgC (Y t ω))
  have hIpos : 0 < I := integral_exp_pos hIint
  have hZpos : 0 < Zc := ((integral_testW_zero hBm.1 hBm.ae_continuous (ν N)
    hE.toIsLipSpaceField hf₀ hφ ha0 x ℓ d t).1)
  have hcent : ∫ ω, Real.exp (N * d * ((N : ℝ)⁻¹ * ∑ j : Fin N,
      kernelComponent φ a x ℓ ((Y t ω).1 j) - coulombField f t x ℓ)) ∂P =
      Real.exp (-(N * d * coulombField f t x ℓ)) * I := by
    rw [hI, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hcent]
  have halg := rec_exp_moment_algebra (N := N) (Cp := Cp) (ν := ν N) (m := m) (a := a) hNr hIpos
    hZpos hCs hmassd hnorm hJle
  refine halg.trans ?_
  -- collecting the terms (`κ ≤ e³ a`, `t ≤ T`)
  have hXeq : X = κ * (t ^ 2 / 2) + ∫ s in (0 : ℝ)..t, (t - s) * bParam A N (ν N) s :=
    integral_sub_mul_add hbc κ t
  set Bi := ∫ s in (0 : ℝ)..t, (t - s) * bParam A N (ν N) s with hBi
  have hBi0 : 0 ≤ Bi := intervalIntegral.integral_nonneg ht.1 fun u hu => by
    have := hbpos u
    nlinarith [hu.2]
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have hdd : d ^ 2 / a = |d| * (|d| / a) := by
    rw [← sq_abs]; ring
  have ht2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
  have hS1 : 0 ≤ ν N * m + a ^ 2 + |d| / a := by positivity
  have he3 : 0 < Real.exp 3 := Real.exp_pos 3
  have hkey : m * (κ * (t ^ 2 / 2)) ≤ (Real.exp 3 * T ^ 2) * (a * m) := by
    have h1 : κ * (t ^ 2 / 2) ≤ Real.exp 3 * a * T ^ 2 := by
      have : κ * t ^ 2 ≤ Real.exp 3 * a * T ^ 2 :=
        mul_le_mul hκa ht2 (sq_nonneg t) (by positivity)
      nlinarith [sq_nonneg t]
    calc m * (κ * (t ^ 2 / 2)) ≤ m * (Real.exp 3 * a * T ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hm0
      _ = (Real.exp 3 * T ^ 2) * (a * m) := by ring
  have hKX : Cs * N * (K * X) ≤
      (Cs * Cp * Real.exp 3 * (1 + Real.exp 3 * T ^ 2)) * N * |d| * (a * m + m * Bi) := by
    rw [hXeq, hK]
    have hA0 : 0 ≤ Cs * Cp * Real.exp 3 * N * |d| := by positivity
    have : m * (κ * (t ^ 2 / 2) + Bi) ≤ (1 + Real.exp 3 * T ^ 2) * (a * m + m * Bi) := by
      have h2 : 0 ≤ Real.exp 3 * T ^ 2 * (m * Bi) := by positivity
      have h3 : 0 ≤ a * m := by positivity
      nlinarith
    calc Cs * N * (Cp * Real.exp 3 * |d| * m * (κ * (t ^ 2 / 2) + Bi))
        = (Cs * Cp * Real.exp 3 * N * |d|) * (m * (κ * (t ^ 2 / 2) + Bi)) := by ring
      _ ≤ (Cs * Cp * Real.exp 3 * N * |d|) * ((1 + Real.exp 3 * T ^ 2) * (a * m + m * Bi)) :=
          mul_le_mul_of_nonneg_left this hA0
      _ = _ := by ring
  have hfirst : (N : ℝ) * (Cp * (|d| * (ν N * m + a ^ 2) + d ^ 2 / a)) =
      Cp * N * |d| * (ν N * m + a ^ 2 + |d| / a) := by
    rw [hdd]; ring
  rw [hfirst]
  have hS2 : 0 ≤ a * m + m * Bi := by positivity
  have hNd : 0 ≤ (N : ℝ) * |d| := by positivity
  rw [hCst]
  nlinarith [mul_nonneg (mul_nonneg hCp0 hNd) hS2,
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ Cs * Cp * Real.exp 3 * (1 + Real.exp 3 * T ^ 2))
      hNd) hS1]


end TerminalFieldCoulomb.Hierarchy
