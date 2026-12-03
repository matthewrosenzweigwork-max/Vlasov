import Mathlib
import TerminalFieldCoulomb.Cube.OccupationTail

/-!
# Occupation bound: the tail at `s = t` from the `k`-particle moments (supporting estimate `cube_occupation`)

Source (the corresponding source passage--the corresponding source passage): `E e^{N A_{s,t}(x)/M_a} ≤ 2e^{16R}(1+C/M_a)^N ≤ 2e^{16R+CN/M_a}`, hence
`P(A_{s,t}(x) > C_1) ≤ C e^{-cNa³}`; "the bound holds for `s = t` too".

`occ_tail_of_moments`: for `Z : Fin N → Ω → Phase1` satisfying the `k`-particle moment bound (the corresponding source passage--the corresponding source passage,
the conclusion of `occupation_kparticle`) with `q' = q/(q-1)`, `φ ≤ C₀`, `M = C₀ a^{-3}`, the
`cube_parameters` premise `a^{-3/q} ≤ e²`, one has
`P((1/N) Σ_i φ_a(x - X_i) > occC1 C₀ Bs) ≤ 2 e^{16 R - N a³}` with the explicit constant `occC1`
(independent of `N, a, q, R`).  With `R = o(N a³)` this is `≤ 2 e^{-(1/2) N a³}` eventually.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Finset Filter Topology
open scoped ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential

theorem occ_conj_inv {q : ℝ} (hq : 1 < q) : 1 / q.conjExponent = 1 - 1 / q := by
  have h := (Real.HolderConjugate.conjExponent hq).inv_add_inv_eq_one
  rw [one_div]
  linarith [one_div q, show q⁻¹ = 1 / q from (one_div q).symm]

theorem occ_x_le {Bs a q K C0 : ℝ} (hBs : 0 < Bs) (ha : 0 < a) (hq : 1 < q)
    (haq : a ^ (-3 / q) ≤ Real.exp 2) (hK0 : 0 ≤ K) (hC0 : 1 ≤ C0) :
    Bs * ((Real.exp 1 - 1) * (K / (C0 / a ^ 3)) ^ (1 / q.conjExponent)) ≤
      (Bs * (Real.exp 1 - 1) * max 1 (K / C0) * Real.exp 2) * a ^ 3 := by
  have hC0p : 0 < C0 := by linarith
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hs0 : 0 ≤ 1 - 1 / q := by
    have : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hs1 : 1 - 1 / q ≤ 1 := by have : 0 ≤ 1 / q := by positivity
                                 linarith
  rw [occ_conj_inv hq]
  have e1 : K / (C0 / a ^ 3) = (K / C0) * a ^ 3 := by field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity)]
  have e2 : (a ^ 3) ^ (1 - 1 / q) = a ^ 3 * a ^ (-3 / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
    congr 1
    push_cast
    ring
  have e3 : (K / C0) ^ (1 - 1 / q) ≤ max 1 (K / C0) := by
    rcases le_total (K / C0) 1 with h | h
    · exact (Real.rpow_le_one (by positivity) h hs0).trans (le_max_left _ _)
    · calc (K / C0) ^ (1 - 1 / q) ≤ (K / C0) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h hs1
        _ = K / C0 := Real.rpow_one _
        _ ≤ _ := le_max_right _ _
  rw [e2]
  have hm0 : 0 ≤ max 1 (K / C0) := by positivity
  have h1 : 0 ≤ (K / C0) ^ (1 - 1 / q) := by positivity
  calc Bs * ((Real.exp 1 - 1) * ((K / C0) ^ (1 - 1 / q) * (a ^ 3 * a ^ (-3 / q))))
      ≤ Bs * ((Real.exp 1 - 1) * (max 1 (K / C0) * (a ^ 3 * Real.exp 2))) := by
        gcongr
    _ = _ := by ring

/-- **Exponential moment and tail at `s = t`** (the corresponding source passage--the corresponding source passage). -/
theorem occ_tail_of_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
  have hC0p : 0 < C0 := by linarith
  have ha3 : 0 < a ^ 3 := by positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set M : ℝ := C0 / a ^ 3 with hM
  have hMpos : 0 < M := by positivity
  set K : ℝ := Comparison.cSigma.toReal with hKdef
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hKtop : ENNReal.ofReal K = Comparison.cSigma := ENNReal.ofReal_toReal Comparison.cSigma_lt_top.ne
  set u : Space → ℝ := mollScale φ a with hu
  have hu0 : ∀ y, 0 ≤ u y := hφ.mollScale_nonneg ha
  have hum : Measurable u := (hφ.continuous_mollScale a).measurable
  have huM : ∀ y, u y ≤ M := by
    intro y
    simp only [hu, mollScale, hM]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hφC _) (by positivity)
  set U : Phase1 → ℝ := fun z => u (x - z.1) with hU
  have hUm : Measurable U := hum.comp (measurable_const.sub measurable_fst)
  have hUσ : ∫⁻ z, ENNReal.ofReal (U z) * ENNReal.ofReal (occSigma z) ≤ ENNReal.ofReal K := by
    rw [hKtop]
    exact occ_u_sigma_le hum (by rw [hu, occ_lintegral_mollScale hφ ha]) x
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
  have hC1 : occC1 C0 Bs = C0 * (C' + 1) := rfl
  have hC1M : occC1 C0 Bs / M = (C' + 1) * a ^ 3 := by
    rw [hC1, hM]; field_simp
  set ε : ℝ≥0∞ := ENNReal.ofReal (Real.exp (N * occC1 C0 Bs / M)) with hε
  have hε0 : ε ≠ 0 := by
    simp only [hε, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfm : Measurable fun ω => ENNReal.ofReal (Real.exp ((∑ i, U (Z i ω)) / M)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun i _ => hUm.comp (hZ i)).div_const M))
  have hsub : {ω | occC1 C0 Bs < (1 / (N : ℝ)) * ∑ i, mollScale φ a (x - (Z i ω).1)} ⊆
      {ω | ε ≤ ENNReal.ofReal (Real.exp ((∑ i, U (Z i ω)) / M))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : (N : ℝ) * occC1 C0 Bs < ∑ i, U (Z i ω) := by
      have := mul_lt_mul_of_pos_left hω hNpos
      rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at this
      simpa [hU, hu] using this
    rw [div_le_div_iff_of_pos_right hMpos]
    exact h1.le
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P) hfm.aemeasurable ε
  have hrhs : ENNReal.ofReal (2 * Real.exp (16 * R) * Real.exp (N * x')) ≤
      ε * ENNReal.ofReal (2 * Real.exp (16 * R - N * a ^ 3)) := by
    rw [hε, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (N : ℝ) * occC1 C0 Bs / M = N * ((C' + 1) * a ^ 3) := by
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

end TerminalFieldCoulomb.Cube
