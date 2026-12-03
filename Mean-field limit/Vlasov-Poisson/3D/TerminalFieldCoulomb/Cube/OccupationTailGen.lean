import Mathlib
import TerminalFieldCoulomb.Cube.OccupationTailMoment

/-!
# Occupation bound: the exponential-moment tail for a general test function (supporting estimate `cube_occupation`)

Source (the corresponding source passage--the corresponding source passage): for `U = P_{s,t}[φ_a(x - ·)]` with `0 ≤ U ≤ M_a = C₀ a^{-3}` and
`‖U‖_{L¹(σ)} ≤ K`, the expanded product of `1 + (e^{U/M_a} - 1)` over all labels gives
`E e^{N A_{s,t}(x)/M_a} ≤ 2e^{16R}(1+C/M_a)^N`, hence `P(A_{s,t}(x) > C_1) ≤ 2e^{16R - N a³}`.

* `occC1G C0 Bs K`: the explicit constant (`occC1 C0 Bs = occC1G C0 Bs cSigma.toReal`).
* `occ_tail_of_moments_gen`: the tail for any measurable `U : Phase1 → ℝ`, `0 ≤ U ≤ C₀/a³`,
  `∫ U σ ≤ K`, from the `k`-particle moment bound.
* `occ_tail_ss_of_gen`: the `s = t` case `occ_tail_of_moments` recovered as a corollary.
* `occ_two_exp_le_of_tendsto` / `occ_exp_le_half`: the `R = o(N a³)` folding step.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Finset Filter Topology
open scoped ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential

/-- The explicit large constant of the corresponding source passage with the `L¹(σ)` bound `K` of the test function. -/
noncomputable def occC1G (C0 Bs K : ℝ) : ℝ :=
  C0 * (Bs * (Real.exp 1 - 1) * max 1 (K / C0) * Real.exp 2 + 1)

theorem occC1_eq_occC1G (C0 Bs : ℝ) : occC1 C0 Bs = occC1G C0 Bs Comparison.cSigma.toReal := rfl

/-- **Exponential moment and tail for a general test function** (the corresponding source passage--the corresponding source passage). -/
theorem occ_tail_of_moments_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) (Z : Fin N → Ω → Phase1)
    (hZ : ∀ i, Measurable (Z i)) {C0 : ℝ} (hC0 : 1 ≤ C0) {a q R Bs K : ℝ} (ha : 0 < a)
    (hq : 1 < q) (haq : a ^ (-3 / q) ≤ Real.exp 2) (hR : 0 ≤ R) (hBs : 0 < Bs) (hK0 : 0 ≤ K)
    {U : Phase1 → ℝ} (hUm : Measurable U) (hu0 : ∀ z, 0 ≤ U z) (huM : ∀ z, U z ≤ C0 / a ^ 3)
    (hUσ : ∫⁻ z, ENNReal.ofReal (U z) * ENNReal.ofReal (occSigma z) ≤ ENNReal.ofReal K)
    (hk : ∀ k, 1 ≤ k → k ≤ N → ∀ ι : Fin k ↪ Fin N, ∀ G : Phase1 → ℝ≥0∞, Measurable G →
      ∫⁻ ω, ∏ i : Fin k, G (Z (ι i) ω) ∂P ≤
        ENNReal.ofReal (2 * Real.exp (16 * R)) *
          (ENNReal.ofReal Bs * occNorm q.conjExponent G) ^ k) :
    P {ω | occC1G C0 Bs K < (1 / (N : ℝ)) * ∑ i, U (Z i ω)} ≤
      ENNReal.ofReal (2 * Real.exp (16 * R - N * a ^ 3)) := by
  have hC0p : 0 < C0 := by linarith
  have ha3 : 0 < a ^ 3 := by positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set M : ℝ := C0 / a ^ 3 with hM
  have hMpos : 0 < M := by positivity
  have hpq : 1 ≤ q.conjExponent := (Real.HolderConjugate.conjExponent hq).symm.lt.le
  set g : Phase1 → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (U z / M) - 1) with hg
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (hUm.div_const M)).sub_const 1)
  have hnorm := occ_expm1_norm_le (U := U) (fun z => hu0 _) hMpos (fun z => huM _) hK0 hUσ hpq
  set x' : ℝ := Bs * ((Real.exp 1 - 1) * (K / M) ^ (1 / q.conjExponent)) with hx'
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx'0 : 0 ≤ x' :=
    mul_nonneg hBs.le (mul_nonneg he (Real.rpow_nonneg (div_nonneg hK0 hMpos.le) _))
  have hBg : ENNReal.ofReal Bs * occNorm q.conjExponent g ≤ ENNReal.ofReal x' := by
    calc ENNReal.ofReal Bs * occNorm q.conjExponent g
        ≤ ENNReal.ofReal Bs * ENNReal.ofReal ((Real.exp 1 - 1) * (K / M) ^ (1 / q.conjExponent)) :=
          by gcongr
      _ = ENNReal.ofReal x' := by rw [← ENNReal.ofReal_mul hBs.le]
  have hA1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.exp (16 * R)) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 16 * R by positivity)]
  have hexp := occ_lintegral_prod_one_add P Z hZ hgm hA1
    (B := ENNReal.ofReal Bs * occNorm q.conjExponent g)
    (fun k hk1 hkN ι => hk k hk1 hkN ι g hgm)
  -- the product of `1 + g` is `exp(Σ U/M)`
  have hprod : ∀ ω, ∏ i : Fin N, (1 + g (Z i ω)) =
      ENNReal.ofReal (Real.exp ((∑ i, U (Z i ω)) / M)) := by
    intro ω
    have h1 : ∀ i : Fin N, 1 + g (Z i ω) = ENNReal.ofReal (Real.exp (U (Z i ω) / M)) := by
      intro i
      have hy : 0 ≤ U (Z i ω) / M := div_nonneg (hu0 _) hMpos.le
      simp only [hg]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith [Real.one_le_exp hy])]
      congr 1; ring
    simp_rw [h1]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_div]
  simp_rw [hprod] at hexp
  have hbound : ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, U (Z i ω)) / M)) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (16 * R) * Real.exp (N * x')) := by
    refine hexp.trans ?_
    have h1 : (1 + ENNReal.ofReal Bs * occNorm q.conjExponent g) ^ N ≤
        (1 + ENNReal.ofReal x') ^ N := by gcongr
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx'0, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    calc (1 + x') ^ N ≤ (Real.exp x') ^ N := by
          gcongr; linarith [Real.add_one_le_exp x']
      _ = Real.exp (N * x') := by rw [← Real.exp_nat_mul]
  -- Markov
  set C' : ℝ := Bs * (Real.exp 1 - 1) * max 1 (K / C0) * Real.exp 2 with hC'
  have hxle : x' ≤ C' * a ^ 3 := occ_x_le hBs ha hq haq hK0 hC0
  have hC1 : occC1G C0 Bs K = C0 * (C' + 1) := rfl
  have hC1M : occC1G C0 Bs K / M = (C' + 1) * a ^ 3 := by
    rw [hC1, hM]; field_simp
  set ε : ℝ≥0∞ := ENNReal.ofReal (Real.exp (N * occC1G C0 Bs K / M)) with hε
  have hε0 : ε ≠ 0 := by
    simp only [hε, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfm : Measurable fun ω => ENNReal.ofReal (Real.exp ((∑ i, U (Z i ω)) / M)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun i _ => hUm.comp (hZ i)).div_const M))
  have hsub : {ω | occC1G C0 Bs K < (1 / (N : ℝ)) * ∑ i, U (Z i ω)} ⊆
      {ω | ε ≤ ENNReal.ofReal (Real.exp ((∑ i, U (Z i ω)) / M))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : (N : ℝ) * occC1G C0 Bs K < ∑ i, U (Z i ω) := by
      have := mul_lt_mul_of_pos_left hω hNpos
      rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at this
      simpa using this
    rw [div_le_div_iff_of_pos_right hMpos]
    exact h1.le
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P) hfm.aemeasurable ε
  have hrhs : ENNReal.ofReal (2 * Real.exp (16 * R) * Real.exp (N * x')) ≤
      ε * ENNReal.ofReal (2 * Real.exp (16 * R - N * a ^ 3)) := by
    rw [hε, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (N : ℝ) * occC1G C0 Bs K / M = N * ((C' + 1) * a ^ 3) := by
      rw [mul_div_assoc, hC1M]
    rw [e1]
    have e2 : Real.exp (N * ((C' + 1) * a ^ 3)) * (2 * Real.exp (16 * R - N * a ^ 3)) =
        2 * Real.exp (16 * R) * Real.exp (N * (C' * a ^ 3)) := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc 2, ← Real.exp_add]
      congr 2
      ring
    rw [e2]
    have : Real.exp (N * x') ≤ Real.exp (N * (C' * a ^ 3)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxle hNpos.le)
    gcongr
  have h3 : ε * P {ω | ε ≤ ENNReal.ofReal (Real.exp ((∑ i, U (Z i ω)) / M))} ≤
      ε * ENNReal.ofReal (2 * Real.exp (16 * R - N * a ^ 3)) :=
    hmk.trans (hbound.trans hrhs)
  have h4 := (ENNReal.mul_le_mul_iff_right hε0 hεtop).1 h3
  exact (measure_mono hsub).trans h4

/-- **The `s = t` tail** (`occ_tail_of_moments`) as the special case `U = φ_a(x - ·)`. -/
theorem occ_tail_ss_of_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) (Z : Fin N → Ω → Phase1)
    (hZ : ∀ i, Measurable (Z i)) {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {C0 : ℝ}
    (hC0 : 1 ≤ C0) (hφC : ∀ y, φ y ≤ C0) {a q R Bs : ℝ} (ha : 0 < a) (hq : 1 < q)
    (haq : a ^ (-3 / q) ≤ Real.exp 2) (hR : 0 ≤ R) (hBs : 0 < Bs)
    (hk : ∀ k, 1 ≤ k → k ≤ N → ∀ ι : Fin k ↪ Fin N, ∀ G : Phase1 → ℝ≥0∞, Measurable G →
      ∫⁻ ω, ∏ i : Fin k, G (Z (ι i) ω) ∂P ≤
        ENNReal.ofReal (2 * Real.exp (16 * R)) *
          (ENNReal.ofReal Bs * occNorm q.conjExponent G) ^ k)
    (x : Space) :
    P {ω | occC1 C0 Bs < (1 / (N : ℝ)) * ∑ i, mollScale φ a (x - (Z i ω).1)} ≤
      ENNReal.ofReal (2 * Real.exp (16 * R - N * a ^ 3)) := by
  have hu0 : ∀ y, 0 ≤ mollScale φ a y := hφ.mollScale_nonneg ha
  have hum : Measurable (mollScale φ a) := (hφ.continuous_mollScale a).measurable
  have huM : ∀ y, mollScale φ a y ≤ C0 / a ^ 3 := by
    intro y
    simp only [mollScale]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hφC _) (by positivity)
  have hKtop : ENNReal.ofReal Comparison.cSigma.toReal = Comparison.cSigma :=
    ENNReal.ofReal_toReal Comparison.cSigma_lt_top.ne
  have hUσ : ∫⁻ z, ENNReal.ofReal (mollScale φ a (x - z.1)) * ENNReal.ofReal (occSigma z) ≤
      ENNReal.ofReal Comparison.cSigma.toReal := by
    rw [hKtop]
    exact occ_u_sigma_le hum (by rw [occ_lintegral_mollScale hφ ha]) x
  exact occ_tail_of_moments_gen P hN Z hZ hC0 ha hq haq hR hBs ENNReal.toReal_nonneg
    (U := fun z => mollScale φ a (x - z.1))
    (hum.comp (measurable_const.sub measurable_fst)) (fun z => hu0 _) (fun z => huM _) hUσ hk

/-- **Folding `R = o(N a³)`** (the corresponding source passage): if `R/(N a³) → 0` along `𝓕` and `N a³ > 0` eventually then
`16 R ≤ N a³ / 2` eventually, hence `2 e^{16R - N a³} ≤ 2 e^{-N a³/2}`. -/
theorem occ_sixteen_le_half {𝓕 : Filter ℕ} {R A : ℕ → ℝ}
    (hA : ∀ᶠ N in 𝓕, 0 < A N) (ht : Tendsto (fun N => R N / A N) 𝓕 (𝓝 0)) :
    ∀ᶠ N in 𝓕, 16 * R N ≤ A N / 2 := by
  have h1 : ∀ᶠ N in 𝓕, R N / A N < 1 / 32 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hA, h1] with N hN hN1
  rw [div_lt_iff₀ hN] at hN1
  linarith

theorem occ_two_exp_le_half {R A : ℝ} (h : 16 * R ≤ A / 2) :
    ENNReal.ofReal (2 * Real.exp (16 * R - A)) ≤ ENNReal.ofReal (2 * Real.exp (-(A / 2))) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have : Real.exp (16 * R - A) ≤ Real.exp (-(A / 2)) := Real.exp_le_exp.2 (by linarith)
  linarith

end TerminalFieldCoulomb.Cube
