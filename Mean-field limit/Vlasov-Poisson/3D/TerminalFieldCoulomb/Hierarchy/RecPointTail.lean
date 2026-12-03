import Mathlib
import TerminalFieldCoulomb.Hierarchy.RecExpMoment

/-!
# The pointwise tail of the empirical field (`rec_point_tail`, eq:pointtail; the corresponding source passage)

Source (the corresponding source passage): "`m∫₀ᵗ(t−s)b(s)ds ≤ b(t)/A²`. Choose `A` so that `C_*/A² < 1/32`, and choose
`C_T` afterwards. The other terms in parentheses are `o(b(0))` since `ν ≤ a` and `b(0) = Ram³`.
Markov's inequality for both signs now gives
`P_aux(|(K_a*μ_t^x)^ℓ(x) − E^ℓ(t,x)| > b(t)/4) ≤ C e^{−cRNa³m²}`. Here `16R` is absorbed since
`N|d|b(0) = RNa³m²` and `Na³m² → ∞`."

* `integral_sub_mul_exp_le`, `mParam_mul_integral_bParam_le`: `m∫₀ᵗ(t−s)b(s)ds ≤ b(t)/A²`.
* `one_le_natCast_mul_aParam_cube`: `N a³ ≥ 1` (so `N a³ m² ≥ m² → ∞`).
* `measureReal_ge_le_of_log_integral_exp_le`: one side of exponential Markov.
* `integrable_exp_centred_field`: the centred field has all exponential moments.
* `rec_point_tail`: eq:pointtail with `C = 4`, `c = 1/8`, for every `t ∈ [0,T]` (including
  `t = 0`), `x`, `ℓ`; `A = 32(C_* + 1)` (so `C_*/A² ≤ 1/32`) is chosen after `C_*` and before
  `C_T`. Same exact-system hypotheses as `rec_exp_moment` (collision-free only a.s.).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

/-- `∫₀ᵗ (t − s) e^{−λ(t−s)} ds ≤ 1/λ²` (the corresponding source passage: `∫₀^∞ u e^{−Au√m} du`). -/
theorem integral_sub_mul_exp_le {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(lam * (t - s))) ≤ 1 / lam ^ 2 := by
  have e : ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(lam * (t - s))) =
      ∫ u in (0 : ℝ)..t, u * Real.exp (-(lam * u)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => u * Real.exp (-(lam * u))) t]
    simp
  rw [e]
  set G : ℝ → ℝ := fun u => -(u / lam + 1 / lam ^ 2) * Real.exp (-(lam * u)) with hG
  have hd : ∀ u, HasDerivAt G (u * Real.exp (-(lam * u))) u := by
    intro u
    have h1 : HasDerivAt (fun u => -(u / lam + 1 / lam ^ 2)) (-(1 / lam)) u := by
      have := ((hasDerivAt_id u).div_const lam).add_const (1 / lam ^ 2)
      exact this.neg
    have h2 : HasDerivAt (fun u => Real.exp (-(lam * u))) (Real.exp (-(lam * u)) * (-lam)) u := by
      have := ((hasDerivAt_id u).const_mul lam).neg.exp
      simpa using this
    have := h1.mul h2
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous fun u => u * Real.exp (-(lam * u))).intervalIntegrable _ _)]
  have hpos : 0 ≤ (t / lam + 1 / lam ^ 2) * Real.exp (-(lam * t)) := by positivity
  have e2 : G t - G 0 = 1 / lam ^ 2 - (t / lam + 1 / lam ^ 2) * Real.exp (-(lam * t)) := by
    simp only [hG, mul_zero, neg_zero, Real.exp_zero, zero_div, zero_add, mul_one]
    ring
  rw [e2]
  linarith

/-- `m ∫₀ᵗ (t − s) b(s) ds ≤ b(t)/A²` for `b(s) = R a m³ e^{A s √m}` (the corresponding source passage). -/
theorem mParam_mul_integral_bParam_le {A : ℝ} (hA : 0 < A) {N : ℕ} {ν : ℝ}
    (ha : 0 < aParam N ν) (hm : 0 < mParam N ν) {t : ℝ} (ht : 0 ≤ t) :
    mParam N ν * ∫ s in (0 : ℝ)..t, (t - s) * bParam A N ν s ≤ bParam A N ν t / A ^ 2 := by
  set m := mParam N ν with hmdef
  set lam := A * Real.sqrt m with hlam
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hlam0 : 0 < lam := mul_pos hA hsq
  have hb0 : 0 ≤ bParam A N ν t := by unfold bParam RParam; positivity
  have e : ∀ s, (t - s) * bParam A N ν s =
      bParam A N ν t * ((t - s) * Real.exp (-(lam * (t - s)))) := fun s => by
    unfold bParam
    have : Real.exp (A * s * Real.sqrt m) =
        Real.exp (A * t * Real.sqrt m) * Real.exp (-(lam * (t - s))) := by
      rw [← Real.exp_add]; congr 1; rw [hlam]; ring
    rw [← hmdef, this]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  have h1 := integral_sub_mul_exp_le hlam0 ht
  have hl2 : lam ^ 2 = A ^ 2 * m := by
    rw [hlam, mul_pow, Real.sq_sqrt hm.le]
  calc m * (bParam A N ν t * ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(lam * (t - s))))
      ≤ m * (bParam A N ν t * (1 / lam ^ 2)) := by gcongr
    _ = bParam A N ν t / A ^ 2 := by rw [hl2]; field_simp

/-- `N a³ ≥ 1` for `a = max {N^{-1/3}, ν}` (`N ≥ 1`). -/
theorem one_le_natCast_mul_aParam_cube {N : ℕ} (hN : 1 ≤ N) (ν : ℝ) :
    1 ≤ (N : ℝ) * aParam N ν ^ 3 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ aParam N ν := le_max_left _ _
  have h2 : ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num [Real.rpow_neg_one]
  have h3 : (N : ℝ)⁻¹ ≤ aParam N ν ^ 3 := by
    rw [← h2]; exact pow_le_pow_left₀ (by positivity) h1 3
  calc (1 : ℝ) = N * (N : ℝ)⁻¹ := by field_simp
    _ ≤ N * aParam N ν ^ 3 := by gcongr

/-- One side of Markov's inequality for the exponential moment. -/
theorem measureReal_ge_le_of_log_integral_exp_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {δ β Λ : ℝ} (hδ : 0 ≤ δ)
    (hint : Integrable (fun ω => Real.exp (δ * X ω)) P)
    (hlog : Real.log (∫ ω, Real.exp (δ * X ω) ∂P) ≤ Λ) :
    P.real {ω | β ≤ X ω} ≤ Real.exp (-(δ * β) + Λ) := by
  have h := measure_ge_le_exp_mul_mgf β hδ hint
  have hpos : 0 < mgf X P δ := mgf_pos hint
  have hm : mgf X P δ ≤ Real.exp Λ := by
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.2 hlog
  refine h.trans ?_
  rw [Real.exp_add, neg_mul]
  exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le

/-- The centred empirical field observable has every exponential moment. -/
theorem integrable_exp_centred_field {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Z : Ω → PS N} (hZ : Measurable Z) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) (c e : ℝ) :
    Integrable (fun ω => Real.exp (c * ((N : ℝ)⁻¹ * ∑ j : Fin N,
      kernelComponent φ a x ℓ ((Z ω).1 j) - e))) P := by
  obtain ⟨hgc, Cg, hgC⟩ := expKernelSum_cont_bdd (N := N) hφ ha x ℓ (c * (N : ℝ)⁻¹)
  have hI : Integrable (fun ω => Real.exp (c * (N : ℝ)⁻¹ * ∑ j : Fin N,
      kernelComponent φ a x ℓ ((Z ω).1 j))) P :=
    Integrable.of_bound (hgc.measurable.comp hZ).aestronglyMeasurable Cg
      (Eventually.of_forall fun ω => hgC (Z ω))
  refine (hI.const_mul (Real.exp (-(c * e)))).congr (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 1600000 in
/-- **`rec_point_tail`** (eq:pointtail, the corresponding source passage): with `A` chosen after `C_*` so that
`C_*/A² < 1/32` and the window threshold `C_T` chosen afterwards, for all large `N`, every
`0 ≤ t ≤ T` (including `t = 0`), every `x` and `ℓ`,
`P_aux(|(K_a * μ_t^x)^ℓ(x) − E^ℓ(t,x)| > b(t)/4) ≤ 4 e^{−R N a³ m²/8}`
(`C = 4`, `c = 1/8`). Markov for both signs of `d = ±a²/m` applied to `rec_exp_moment`. -/
theorem rec_point_tail {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {T : ℝ} (hT : 0 < T) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ A : ℝ, 0 < A ∧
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
        (t : ℝ), t ∈ Icc 0 T → ∀ (x : Space) (ℓ : Fin 3),
        P {ω | bParam A N (ν N) t / 4 < |(N : ℝ)⁻¹ * ∑ j : Fin N,
            kernelComponent φ (aParam N (ν N)) x ℓ ((Y t ω).1 j) - coulombField f t x ℓ|} ≤
          ENNReal.ofReal (4 * Real.exp (-(1 / 8 * RParam N (ν N) * N * aParam N (ν N) ^ 3 *
            mParam N (ν N) ^ 2))) := by
  obtain ⟨L₀, hL₀⟩ := rec_exp_moment hf₀ hf hfs hφ hT
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨Cst, hCst0, hAx⟩ := hL₀ L hL
  set A : ℝ := 32 * (Cst + 1) with hAdef
  have hA0 : 0 < A := by positivity
  obtain ⟨C_T, hC_T, hexp⟩ := hAx A hA0.le
  obtain ⟨C_T', hC_T', hprep⟩ := prep_parameters A T
  refine ⟨A, hA0, max C_T C_T', le_max_of_le_left hC_T, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨c, hc, hwin'⟩ := hwin
  obtain ⟨N0, hN0⟩ := hexp ν hpos hν0 ⟨c, lt_of_le_of_lt (le_max_left _ _) hc, hwin'⟩
  obtain ⟨-, -, -, hbasic⟩ := hprep ν hpos hν0 ⟨c, lt_of_le_of_lt (le_max_right _ _) hc, hwin'⟩
  have hΓ := tendsto_gammaN_atTop hpos hν0 (by linarith [le_max_left C_T C_T']) hwin'
  have hm := (tendsto_mParam_atTop hpos hν0).2
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hbasic.and ((hΓ.eventually_ge_atTop 0).and
    ((hm.eventually_ge_atTop (16 * (Cst + 1))).and (eventually_ge_atTop 1))))
  refine ⟨max N0 N1, fun N hN Ω mΩ P _ ℱ W W' hW' hae ψ ξ hψ hξ η χ p hη hη2 hχ hχ2 hp
    Y₀ hY₀ τ Y hY hτ hYU hlaw t ht x ℓ => ?_⟩
  obtain ⟨⟨ha0, ha1, -, hν1, hm1, -⟩, hΓN, hmbig, hN1'⟩ := hN1 N (le_of_max_le_right hN)
  have hexpN := hN0 N (le_of_max_le_left hN) P ℱ hW' hae hψ hξ hη hη2 hχ hχ2 hp hY₀ hY hτ hYU
    hlaw t ht x ℓ
  have hνN : 0 < ν N := hpos N hN1'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1'
  have hR1 : 1 ≤ RParam N (ν N) := by unfold RParam; exact Real.one_le_exp (by positivity)
  set a := aParam N (ν N) with ha
  set m := mParam N (ν N) with hmdef
  set R := RParam N (ν N) with hRdef
  set b := bParam A N (ν N) with hbdef
  have hm0 : 0 < m := by linarith
  set dp := a ^ 2 / m with hdp
  have hd0 : 0 < dp := by positivity
  set Δ : Ω → ℝ := fun ω => (N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ ((Y t ω).1 j) -
    coulombField f t x ℓ with hΔ
  set Bi := ∫ s in (0 : ℝ)..t, (t - s) * b s with hBi
  set S := ν N * m + a ^ 2 + dp / a + a * m + m * Bi with hS
  -- `C_* S ≤ b(t)/16`
  have hbt0 : b 0 ≤ b t := bParam_mono hA0.le ht.1 hN1' hνN hν1
  have hb0 : b 0 = R * a * m ^ 3 := by simp [hbdef, bParam, hRdef, ha, hmdef]
  have hCS : Cst * S ≤ b t / 16 := by
    have hI := mParam_mul_integral_bParam_le hA0 ha0 hm0 ht.1
    have hbtp : 0 ≤ b t := (bParam_nonneg A t hN1' hνN hν1)
    have h1 : Cst * (m * Bi) ≤ b t / 32 := by
      have hA2 : 32 * Cst ≤ A ^ 2 := by rw [hAdef]; nlinarith
      calc Cst * (m * Bi) ≤ Cst * (b t / A ^ 2) := mul_le_mul_of_nonneg_left hI hCst0
        _ ≤ b t / 32 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    have hνa : ν N ≤ a := le_max_right _ _
    have h2 : ν N * m + a ^ 2 + dp / a + a * m ≤ 4 * (a * m) := by
      have e1 : dp / a = a / m := by rw [hdp]; field_simp
      have e2 : a / m ≤ a * m := by
        have hmm : 1 ≤ m * m := by nlinarith
        rw [div_le_iff₀ hm0]; nlinarith [mul_le_mul_of_nonneg_left hmm ha0.le]
      have e3 : a ^ 2 ≤ a * m := by nlinarith
      have e4 : ν N * m ≤ a * m := mul_le_mul_of_nonneg_right hνa hm0.le
      linarith
    have h3 : Cst * (4 * (a * m)) ≤ b t / 32 := by
      have hm2 : 128 * Cst ≤ m ^ 2 := by nlinarith
      have : 128 * Cst * (a * m) ≤ R * a * m ^ 3 := by
        have : 128 * Cst * (a * m) ≤ m ^ 2 * (a * m) := mul_le_mul_of_nonneg_right hm2 (by positivity)
        nlinarith [mul_nonneg (mul_nonneg ha0.le (pow_nonneg hm0.le 3)) (sub_nonneg.2 hR1)]
      linarith
    have h4 : Cst * (ν N * m + a ^ 2 + dp / a + a * m) ≤ Cst * (4 * (a * m)) :=
      mul_le_mul_of_nonneg_left h2 hCst0
    rw [hS]
    nlinarith
  -- the two one-sided bounds
  have hYm : Measurable (Y t) := (hY.adapted t).mono (ℱ.le t) le_rfl
  set δ := (N : ℝ) * dp with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hΘ : δ * b t ≥ R * N * a ^ 3 * m ^ 2 := by
    have : δ * b 0 = R * N * a ^ 3 * m ^ 2 := by
      rw [hb0, hδ, hdp]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left hbt0 hδ0
  have hNa := one_le_natCast_mul_aParam_cube hN1' (ν N)
  have h16 : 16 * R ≤ (R * N * a ^ 3 * m ^ 2) / 16 := by
    have hm2 : 256 ≤ m ^ 2 := by nlinarith
    have : 256 ≤ (N : ℝ) * a ^ 3 * m ^ 2 := by nlinarith
    nlinarith
  have hside : ∀ X : Ω → ℝ, (∃ d : ℝ, (d = a ^ 2 / m ∨ d = -(a ^ 2 / m)) ∧
      ∀ ω, δ * X ω = N * d * Δ ω) →
      P.real {ω | b t / 4 ≤ X ω} ≤ 2 * Real.exp (-(1 / 8 * R * N * a ^ 3 * m ^ 2)) := by
    rintro X ⟨d, hd, hX⟩
    have hdabs : |d| = dp := by
      rcases hd with h | h <;> rw [h]
      · exact abs_of_pos hd0
      · rw [abs_neg]; exact abs_of_pos hd0
    have hfun : (fun ω => Real.exp (δ * X ω)) = fun ω => Real.exp (N * d * Δ ω) :=
      funext fun ω => by rw [hX ω]
    have hint : Integrable (fun ω => Real.exp (δ * X ω)) P := by
      rw [hfun]
      exact integrable_exp_centred_field hYm hφ ha0 x ℓ (N * d) (coulombField f t x ℓ)
    have hlog : Real.log (∫ ω, Real.exp (δ * X ω) ∂P) ≤
        Real.log 2 + 16 * R + Cst * N * |d| * S := by
      rw [hfun]
      have h := hexpN d hd
      rw [hdabs] at h ⊢
      exact h
    refine (measureReal_ge_le_of_log_integral_exp_le hδ0 hint hlog).trans ?_
    rw [hdabs]
    have hδS : Cst * N * dp * S ≤ δ * (b t / 16) := by
      have := mul_le_mul_of_nonneg_left hCS hδ0
      rw [hδ] at this ⊢
      linarith
    have hexp_le : -(δ * (b t / 4)) + (Real.log 2 + 16 * R + Cst * N * dp * S) ≤
        Real.log 2 + -(1 / 8 * R * N * a ^ 3 * m ^ 2) := by
      nlinarith
    calc Real.exp (-(δ * (b t / 4)) + (Real.log 2 + 16 * R + Cst * N * dp * S))
        ≤ Real.exp (Real.log 2 + -(1 / 8 * R * N * a ^ 3 * m ^ 2)) := Real.exp_le_exp.2 hexp_le
      _ = 2 * Real.exp (-(1 / 8 * R * N * a ^ 3 * m ^ 2)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hplus := hside Δ ⟨dp, Or.inl rfl, fun ω => by rw [hδ]⟩
  have hminus := hside (fun ω => -Δ ω) ⟨-dp, Or.inr rfl, fun ω => by rw [hδ]; ring⟩
  have hsub : {ω | b t / 4 < |Δ ω|} ⊆ {ω | b t / 4 ≤ Δ ω} ∪ {ω | b t / 4 ≤ -Δ ω} := by
    intro ω hω
    rcases lt_abs.1 (show b t / 4 < |Δ ω| from hω) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hreal : ∀ s : Set Ω, P s = ENNReal.ofReal (P.real s) := fun s => by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P s)]
  calc P {ω | b t / 4 < |Δ ω|}
      ≤ P ({ω | b t / 4 ≤ Δ ω} ∪ {ω | b t / 4 ≤ -Δ ω}) := measure_mono hsub
    _ ≤ P {ω | b t / 4 ≤ Δ ω} + P {ω | b t / 4 ≤ -Δ ω} := measure_union_le _ _
    _ = ENNReal.ofReal (P.real {ω | b t / 4 ≤ Δ ω} + P.real {ω | b t / 4 ≤ -Δ ω}) := by
      rw [hreal {ω | b t / 4 ≤ Δ ω}, hreal {ω | b t / 4 ≤ -Δ ω},
        ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(1 / 8 * R * N * a ^ 3 * m ^ 2))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      linarith

end TerminalFieldCoulomb.Hierarchy
