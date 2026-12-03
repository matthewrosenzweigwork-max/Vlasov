import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierInitGL

/-!
# The initial constant `C₀` uniform in `q` (`cmp_barrier`, `lem_comparison`; the corresponding source passage, the corresponding source passage, the corresponding source passage)

The source exponent `q = max{4, ⌈m⌉}` grows with `N` (the corresponding source passage), while `B_* = B(T)` must be fixed
before `N` (the corresponding source passage). The initial constant `(1 + C)^8 ‖f₀‖_q` of `levelNormQ_prepared_init_le_GL`
is bounded by `(1 + C)^8 max(1, sup f₀)` for every `q ≥ 1`, since `∫ f₀ = 1`.

* `integral_f₀_rpow_inv_le`: `(∫ f₀^q)^{1/q} ≤ max 1 M` for `f₀ ≤ M`, `q ≥ 1`.
* `levelNormQ_prepared_init_le_GL_unif`: `∃ C₀(f₀, L), ∀ q ≥ 1`, both initial bounds of the corresponding source passage.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- `‖f₀‖_q ≤ max 1 ‖f₀‖_∞` for every `q ≥ 1` (`∫ f₀ = 1`): the `q`-dependence of the initial
constant is uniformly bounded. -/
theorem integral_f₀_rpow_inv_le {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {M : ℝ}
    (hM : ∀ z, f₀ z ≤ M) {q : ℝ} (hq : 1 ≤ q) :
    (∫ z : Phase1, f₀ (toPhaseL z) ^ q) ^ (1 / q) ≤ max 1 M := by
  set M' := max 1 M
  have hM1 : 1 ≤ M' := le_max_left _ _
  have hq0 : 0 < q := by linarith
  set e : Phase1 ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm
  have hf₁ : Integrable fun z : Phase1 => f₀ (toPhaseL z) :=
    (hf₀.2.1.continuous.comp toPhaseL.continuous).integrable_of_hasCompactSupport
      (hf₀.2.2.1.comp_homeomorph e.toHomeomorph)
  have hmp := WithLp.volume_preserving_toLp Space Space
  have e1 : ∫ z : Phase1, f₀ (toPhaseL z) = 1 := by
    rw [show ∫ z : Phase1, f₀ (toPhaseL z) = ∫ z : Phase, f₀ z from
      hmp.integral_comp (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding f₀]
    exact hf₀.2.2.2
  have hpt : ∀ z : Phase1, f₀ (toPhaseL z) ^ q ≤ M' ^ (q - 1) * f₀ (toPhaseL z) := fun z => by
    have h0 := hf₀.1 (toPhaseL z)
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hq0.ne']; simp
    · have e2 : f₀ (toPhaseL z) ^ q = f₀ (toPhaseL z) ^ (q - 1) * f₀ (toPhaseL z) := by
        rw [Real.rpow_sub_one h.ne']; field_simp
      rw [e2]
      gcongr
      · exact (hM _).trans (le_max_right _ _)
  have hJ : ∫ z : Phase1, f₀ (toPhaseL z) ^ q ≤ M' ^ (q - 1) := by
    calc ∫ z : Phase1, f₀ (toPhaseL z) ^ q ≤ ∫ z : Phase1, M' ^ (q - 1) * f₀ (toPhaseL z) :=
          integral_mono (integrable_comp_toPhaseL_rpow hf₀ hq0) (hf₁.const_mul _) hpt
      _ = M' ^ (q - 1) := by rw [integral_const_mul, e1, mul_one]
  have hJ0 : 0 ≤ ∫ z : Phase1, f₀ (toPhaseL z) ^ q :=
    integral_nonneg fun z => Real.rpow_nonneg (hf₀.1 _) _
  calc (∫ z : Phase1, f₀ (toPhaseL z) ^ q) ^ (1 / q) ≤ (M' ^ (q - 1)) ^ (1 / q) :=
        Real.rpow_le_rpow hJ0 hJ (by positivity)
    _ = M' ^ ((q - 1) / q) := by
        rw [← Real.rpow_mul (by linarith)]; congr 1; ring
    _ ≤ M' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1
        (by rw [div_le_one hq0]; linarith)
    _ = M' := Real.rpow_one _

/-- `levelNormQ_prepared_init_le_offDiag` with the constant `C₀(f₀, L)` chosen before `q ≥ 1`
(the corresponding source passage: "`C₀` independent of `R`"; the source exponent `q = q_N` varies with `N`). -/
theorem levelNormQ_prepared_init_le_offDiag_unif {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (q : ℝ), 1 ≤ q → ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (Gp : Space → ℝ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      (∀ x, 0 ≤ Gp x) → Measurable Gp → (∀ x, x ≠ 0 → Gp x ≤ coulombPotential x) →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * C0 ^ k * Real.exp (16 * R) ∧
          levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * C0 ^ k * ordWeight R k := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := hf₀.2.2.1.isCompact.isBounded.subset_closedBall 0
    exact ⟨r, fun z hz => by
      simpa using hr (subset_tsupport f₀ (Function.mem_support.2 hz))⟩
  have hsupp : ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ r ∧ ‖z.vel‖ ≤ r := fun z hz =>
    ⟨(WithLp.norm_fst_le (x := z)).trans (hr z hz), (WithLp.norm_snd_le (x := z)).trans (hr z hz)⟩
  obtain ⟨Mf, hMf⟩ : ∃ Mf, ∀ z, f₀ z ≤ Mf := by
    obtain ⟨Mf, hMf⟩ := hf₀.2.1.continuous.bounded_above_of_compact_support hf₀.2.2.1
    exact ⟨Mf, fun z => (le_abs_self _).trans (hMf z)⟩
  set C : ℝ := 2 + r ^ 2 + L + r ^ 2
  have hC : 0 ≤ C := by positivity
  refine ⟨(1 + C) ^ 8 * max 1 Mf, by positivity, ?_⟩
  intro q hq1 η χ R p N Gp w hη hχ hR hN hp hGp0 hGpm hGp hwm hw0 hint hnorm k hk
  have hq : 0 < q := by linarith
  set J : ℝ := ∫ z : Phase1, f₀ (toPhaseL z) ^ q
  have hJ : 0 ≤ J := integral_nonneg fun z => Real.rpow_nonneg (hf₀.1 _) _
  have hJM : J ^ (1 / q) ≤ max 1 Mf := integral_f₀_rpow_inv_le hf₀ hMf hq1
  have hup : ∀ {W : ℝ}, 0 ≤ W → 2 * ((1 + C) ^ 8 * J ^ (1 / q)) ^ k * W ≤
      2 * ((1 + C) ^ 8 * max 1 Mf) ^ k * W := fun hW => by gcongr
  have hp0 : 0 < p := by linarith
  have hc2 : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp0 two_pos]; linarith
  have h : k + (N - k) = N := Nat.add_sub_cancel' hk
  have hG0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp0.le
  have hGm : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  set S := {Z : Fin k → Phase1 | ∀ i j : Fin k, i ≠ j → (Z i).1 ≠ (Z j).1} with hS
  have hSm : MeasurableSet S := measurableSet_retained_pos_ne k
  set H := markedMarginalCast k (N - k) h (preparedDensityPS χ η R p f₀) w with hHdef
  have hHm : Measurable H := measurable_markedMarginal k (N - k) (hGm.comp (measurable_castPS h)) hwm
  have hH0 : ∀ Z, 0 ≤ H Z := markedMarginal_nonneg k (N - k) (fun _ => hG0 _) hw0
  have hHf := markedMarginalCast_prepared_le (η := η) (R := R) hχ hp0 hf₀.1 hw0 hint hnorm h
  set Gp' : Space → ℝ := fun x => if x = 0 then 0 else Gp x
  have hGp' : ∀ x, Gp' x ≤ coulombPotential x := fun x => by
    by_cases hx : x = 0
    · simp [Gp', hx, coulombPotential]
    · simpa [Gp', hx] using hGp x hx
  have hen : ∀ Z, S.indicator H Z ≠ 0 → retEnergy N Gp Z ≤ C * k + 2 * R := fun Z hZ => by
    have hZS : Z ∈ S := by
      by_contra hc; exact hZ (Set.indicator_of_notMem hc _)
    have hHZ : H Z ≠ 0 := by rwa [Set.indicator_of_mem hZS] at hZ
    rw [retEnergy_eq_offDiag Gp hZS]
    have := retEnergy_le_of_markedMarginalCast_ne_zero (Gp := Gp') (w := w) (p := p) hη hL hχ
      hR hN hGp' hsupp h Z hHZ
    simp only [C]; linarith
  have hIm : Measurable (S.indicator H) := hHm.indicator hSm
  have hI0 : ∀ Z, 0 ≤ S.indicator H Z := fun Z => Set.indicator_nonneg (fun Z _ => hH0 Z) Z
  have hIf : ∀ Z, S.indicator H Z ≤ p⁻¹ * ∏ i, f₀ (toPhaseL (Z i)) := fun Z => by
    by_cases hZ : Z ∈ S
    · rw [Set.indicator_of_mem hZ]; exact hHf Z
    · rw [Set.indicator_of_notMem hZ]
      exact mul_nonneg (inv_nonneg.2 hp0.le) (Finset.prod_nonneg fun i _ => hf₀.1 _)
  have hfq := integrable_comp_toPhaseL_rpow hf₀ hq
  have hae : ∫ Z, (retWeight N Gp Z * H Z) ^ q = ∫ Z, (retWeight N Gp Z * S.indicator H Z) ^ q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_retained_pos_ne k] with Z hZ
    rw [Set.indicator_of_mem (show Z ∈ S from hZ)]
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 h, hae]
  constructor
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * Real.exp (16 * R)) (by positivity) (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hIm hI0 hIf
      (fun Z hZ => retWeight_le_of_retEnergy_le hGp0 hC hR.le (hen Z hZ))
    refine this.trans ?_
    rw [← mul_assoc]
    exact (init_const_bridge hc2 hC hJ (Real.exp_pos _).le k).trans (hup (Real.exp_pos _).le)
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * ordWeight R k) (by have := ordWeight_pos hR.le k; positivity)
      (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hIm hI0 hIf
      (fun Z hZ => retWeight_le_ord_of_retEnergy_le hGp0 hC hR.le (hen Z hZ))
    refine this.trans ?_
    rw [← mul_assoc]
    exact (init_const_bridge hc2 hC hJ (ordWeight_pos hR.le k).le k).trans
      (hup (ordWeight_pos hR.le k).le)

/-- **`hinit` at the source weight `G_L`, uniformly in `q ≥ 1`** (the corresponding source passage): `C₀(f₀, L)` is chosen
before `q`, the mollifier,
`ζ < a`, the cuts, `R`, `p`, `N` and the mark. -/
theorem levelNormQ_prepared_init_le_GL_unif {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (q : ℝ), 1 ≤ q → ∀ (ψ : Space → ℝ) (ζ a : ℝ), IsRadialMollifier ψ → 0 < ζ → ζ < a →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R) ∧
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k := by
  obtain ⟨C0, hC0, h⟩ := levelNormQ_prepared_init_le_offDiag_unif hf₀ hL
  refine ⟨C0, hC0, fun q hq ψ ζ a hψ hζ hζa η χ R p N w hη hχ hR hN hp hwm hw0 hint hnorm => ?_⟩
  obtain ⟨hGp, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  exact h q hq η χ R p N _ w hη hχ hR hN hp hGp0 hGp.continuous.measurable
    (fun x hx => ((hψ.zeta_regularized hζ hζa).2.1 x hx).2) hwm hw0 hint hnorm

end TerminalFieldCoulomb.Hierarchy
