import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitFatou

/-!
# Level-norm lower semicontinuity with integrability of the limit (`hier_j_limit`; the corresponding source passage)

Strengthens `levelNormQ_le_of_tendsto` (review finding: its conclusion alone is vacuous off
integrability, since `levelNormQ` and `markedMarginal` are Bochner integrals). With measurable
`G_j, w_j, G_p`, `levelNormQ_le_of_tendsto_integrable` also concludes a.e. integrability of the
limit's inner marginal integrand and integrability of the limit's outer `(P_k H_k)^q` integrand;
the proof bounds the `ℝ≥0∞` double integral by `M` (two Fatou steps in lintegral form).
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-- **Lower semicontinuity of the level norms, with integrability of the limit** (the corresponding source passage). Same
hypotheses as `levelNormQ_le_of_tendsto` plus measurability of `G_j, w_j, G_p`. The conclusion
includes a.e. integrability of the limit's inner marginal integrand and integrability of the
limit's outer weighted `q`-th power, so `N_k(G, w) ≤ M` is not a Bochner-integral artefact: the
genuine `ℝ≥0∞`-valued double integral `∫⁻ (P_k ∫⁻ G ∏ w)^q` is bounded by `M`. -/
theorem levelNormQ_le_of_tendsto_integrable {N k m : ℕ} (h : k + m = N) {Gp : Space → ℝ}
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) {q : ℝ} (hq : 0 < q)
    {G : Existence.PS N → ℝ} {Gj : ℕ → Existence.PS N → ℝ} {w : Phase1 → ℝ}
    {wj : ℕ → Phase1 → ℝ} (hGj0 : ∀ j z, 0 ≤ Gj j z) (hwj0 : ∀ j z, 0 ≤ wj j z)
    (hGjm : ∀ j, Measurable (Gj j)) (hwjm : ∀ j, Measurable (wj j))
    (hG : ∀ z, Tendsto (fun j => Gj j z) atTop (𝓝 (G z)))
    (hw : ∀ z, Tendsto (fun j => wj j z) atTop (𝓝 (w z)))
    (hin : ∀ j, ∀ᵐ Zk : Fin k → Phase1, Integrable (fun Z' : Fin m → Phase1 =>
      Gj j (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, wj j (Z' i)))
    (hout : ∀ j, Integrable (fun Z : Fin k → Phase1 =>
      (retWeight N Gp Z * markedMarginalCast k m h (Gj j) (wj j) Z) ^ q))
    {M : ℕ → ℝ} {Ml : ℝ} (hM : ∀ᶠ j in atTop, levelNormQ N Gp q (Gj j) (wj j) k ≤ M j)
    (hMl : Tendsto M atTop (𝓝 Ml)) :
    (∀ᵐ Zk : Fin k → Phase1, Integrable (fun Z' : Fin m → Phase1 =>
      G (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, w (Z' i))) ∧
    Integrable (fun Z : Fin k → Phase1 =>
      (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q) ∧
    levelNormQ N Gp q G w k ≤ Ml := by
  have := sigmaFinite_volume_pi m
  have hG0 : ∀ z, 0 ≤ G z := fun z => ge_of_tendsto' (hG z) fun j => hGj0 j z
  have hw0 : ∀ z, 0 ≤ w z := fun z => ge_of_tendsto' (hw z) fun j => hwj0 j z
  have hGm : Measurable G := measurable_of_tendsto_metrizable hGjm (tendsto_pi_nhds.2 hG)
  have hwm : Measurable w := measurable_of_tendsto_metrizable hwjm (tendsto_pi_nhds.2 hw)
  have hL : ∀ j, levelNormQ N Gp q (Gj j) (wj j) k =
      ∫ Z, (retWeight N Gp Z * markedMarginalCast k m h (Gj j) (wj j) Z) ^ q :=
    fun j => levelNormQ_eq_rpow hGp0 (hGj0 j) (hwj0 j) h
  have hr0 : ∀ Z : Fin k → Phase1, 0 < retWeight N Gp Z := fun Z =>
    Comparison.weightP_pos hGp0 _
  have hmmj0 : ∀ j Z, 0 ≤ markedMarginalCast k m h (Gj j) (wj j) Z := fun j Z =>
    markedMarginal_nonneg k m (fun _ => hGj0 j _) (hwj0 j) Z
  have hLj0 : ∀ j, 0 ≤ levelNormQ N Gp q (Gj j) (wj j) k := fun j => by
    rw [hL j]
    exact integral_nonneg fun Z => Real.rpow_nonneg (mul_nonneg (hr0 Z).le (hmmj0 j Z)) _
  have hMl0 : 0 ≤ Ml := ge_of_tendsto hMl (hM.mono fun j hj => (hLj0 j).trans hj)
  -- the limit inner integrand and its lintegral
  set F : (Fin k → Phase1) × (Fin m → Phase1) → ℝ := fun p =>
    G (castPS h ((markSplit k m).symm p)) * ∏ i, w (p.2 i) with hFdef
  have hFm : Measurable F :=
    ((hGm.comp (measurable_castPS h)).comp (markSplit k m).symm.measurable).mul
      ((measurable_prod_mark hwm).comp measurable_snd)
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (hG0 _) (Finset.prod_nonneg fun i _ => hw0 _)
  set I : (Fin k → Phase1) → ℝ≥0∞ := fun Zk => ∫⁻ Z', ENNReal.ofReal (F (Zk, Z')) with hIdef
  have hIm : Measurable I := (ENNReal.measurable_ofReal.comp hFm).lintegral_prod_right'
  -- inner Fatou in lintegral form
  have hinner : ∀ᵐ Zk : Fin k → Phase1, I Zk ≤
      liminf (fun j => ENNReal.ofReal (markedMarginalCast k m h (Gj j) (wj j) Zk)) atTop := by
    filter_upwards [ae_all_iff.2 hin] with Zk hZk
    calc I Zk ≤ ∫⁻ Z', liminf (fun j => ENNReal.ofReal
          (Gj j (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, wj j (Z' i))) atTop := by
          refine lintegral_mono fun Z' => ?_
          have ht : Tendsto (fun j => Gj j (castPS h ((markSplit k m).symm (Zk, Z'))) *
              ∏ i, wj j (Z' i)) atTop (𝓝 (F (Zk, Z'))) :=
            (hG _).mul (tendsto_finsetProd _ fun i _ => hw _)
          exact ((ENNReal.tendsto_ofReal ht).liminf_eq).ge
      _ ≤ liminf (fun j => ∫⁻ Z', ENNReal.ofReal
          (Gj j (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, wj j (Z' i))) atTop :=
          lintegral_liminf_le' fun j => (hZk j).aemeasurable.ennreal_ofReal
      _ = _ := by
          congr 1; funext j
          unfold markedMarginalCast markedMarginal
          rw [ofReal_integral_eq_lintegral_ofReal (hZk j) (ae_of_all _ fun Z' =>
            mul_nonneg (hGj0 j _) (Finset.prod_nonneg fun i _ => hwj0 j _))]
  -- outer Fatou
  have hbound : ∫⁻ Z, (ENNReal.ofReal (retWeight N Gp Z) * I Z) ^ q ≤ ENNReal.ofReal Ml := by
    calc ∫⁻ Z, (ENNReal.ofReal (retWeight N Gp Z) * I Z) ^ q
        ≤ ∫⁻ Z, liminf (fun j => ENNReal.ofReal
            ((retWeight N Gp Z * markedMarginalCast k m h (Gj j) (wj j) Z) ^ q)) atTop := by
          refine lintegral_mono_ae ?_
          filter_upwards [hinner] with Z hZ
          simp only [fun j => ofReal_mul_rpow_eq (hr0 Z).le (hmmj0 j Z) hq.le]
          rw [← mul_rpow_liminf_eq ENNReal.ofReal_ne_top hq.le]
          gcongr
      _ ≤ liminf (fun j => ∫⁻ Z, ENNReal.ofReal
            ((retWeight N Gp Z * markedMarginalCast k m h (Gj j) (wj j) Z) ^ q)) atTop :=
          lintegral_liminf_le' fun j => (hout j).aemeasurable.ennreal_ofReal
      _ = liminf (fun j => ENNReal.ofReal (levelNormQ N Gp q (Gj j) (wj j) k)) atTop := by
          congr 1; funext j
          rw [hL j, ofReal_integral_eq_lintegral_ofReal (hout j) (ae_of_all _ fun Z =>
            Real.rpow_nonneg (mul_nonneg (hr0 Z).le (hmmj0 j Z)) _)]
      _ ≤ ENNReal.ofReal Ml := by
          rw [← (ENNReal.tendsto_ofReal hMl).liminf_eq]
          exact liminf_le_liminf (hM.mono fun j hj => ENNReal.ofReal_le_ofReal hj)
  have hfin : ∫⁻ Z, (ENNReal.ofReal (retWeight N Gp Z) * I Z) ^ q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hOm : Measurable fun Z => (ENNReal.ofReal (retWeight N Gp Z) * I Z) ^ q :=
    ((ENNReal.measurable_ofReal.comp (measurable_retWeight hGpm)).mul hIm).pow_const _
  have hIfin : ∀ᵐ Zk : Fin k → Phase1, I Zk < ∞ := by
    filter_upwards [ae_lt_top' hOm.aemeasurable hfin] with Z hZ
    have h1 := (ENNReal.rpow_lt_top_iff_of_pos hq).1 hZ
    rcases ENNReal.mul_lt_top_iff.1 h1 with h2 | h2 | h2
    · exact h2.2
    · exact absurd h2 (ENNReal.ofReal_pos.2 (hr0 Z)).ne'
    · rw [h2]; exact ENNReal.zero_lt_top
  have hinner_int : ∀ᵐ Zk : Fin k → Phase1, Integrable (fun Z' : Fin m → Phase1 => F (Zk, Z')) := by
    filter_upwards [hIfin] with Zk hZk
    exact ⟨(hFm.comp measurable_prodMk_left).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z' => hF0 _)).2 hZk⟩
  have hmmI : ∀ᵐ Zk : Fin k → Phase1,
      ENNReal.ofReal (markedMarginalCast k m h G w Zk) = I Zk := by
    filter_upwards [hinner_int] with Zk hZk
    exact ofReal_integral_eq_lintegral_ofReal hZk (ae_of_all _ fun Z' => hF0 _)
  have hmm0 : ∀ Z, 0 ≤ markedMarginalCast k m h G w Z := fun Z =>
    markedMarginal_nonneg k m (fun _ => hG0 _) hw0 Z
  have hOeq : ∀ᵐ Z : Fin k → Phase1,
      ENNReal.ofReal ((retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q) =
        (ENNReal.ofReal (retWeight N Gp Z) * I Z) ^ q := by
    filter_upwards [hmmI] with Z hZ
    rw [ofReal_mul_rpow_eq (hr0 Z).le (hmm0 Z) hq.le, hZ]
  have hmmm : Measurable (markedMarginalCast k m h G w) :=
    measurable_markedMarginal k m (hGm.comp (measurable_castPS h)) hwm
  have hOint : Integrable (fun Z : Fin k → Phase1 =>
      (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q) := by
    refine ⟨(((measurable_retWeight hGpm).mul hmmm).pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z =>
      Real.rpow_nonneg (mul_nonneg (hr0 Z).le (hmm0 Z)) _), lintegral_congr_ae hOeq]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨hinner_int, hOint, ?_⟩
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 h]
  rw [← ENNReal.ofReal_le_ofReal_iff hMl0, ofReal_integral_eq_lintegral_ofReal hOint
    (ae_of_all _ fun Z => Real.rpow_nonneg (mul_nonneg (hr0 Z).le (hmm0 Z)) _),
    lintegral_congr_ae hOeq]
  exact hbound

end TerminalFieldCoulomb.Hierarchy
