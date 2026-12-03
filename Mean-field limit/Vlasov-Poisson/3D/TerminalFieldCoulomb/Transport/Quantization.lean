import Mathlib
import TerminalFieldCoulomb.Frozen.Wasserstein
import TerminalFieldCoulomb.Frozen.EmpiricalMeasure
import TerminalFieldCoulomb.Frozen.DensityLaw
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Transport.EmpiricalMoments
import TerminalFieldCoulomb.Transport.DensityFacts
import TerminalFieldCoulomb.Transport.GridCoupling

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Transport

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section CellTerm

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]

/-- Arithmetic-mean bound `x ≤ t/2 + x²/(2t)` applied to the signed cell-mass error. -/
noncomputable def cellTerm (μ : Measure E) (Z : Fin N → Ω → E) (A : Set E) (t : ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  ENNReal.ofReal (t / 2 + (((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω)
      - μ.real A) ^ 2) / (2 * t))

theorem aemeasurable_cellTerm (Z : Fin N → Ω → E) (hZ : ∀ i, AEMeasurable (Z i) P)
    {A : Set E} (hA : MeasurableSet A) (t : ℝ) :
    AEMeasurable (cellTerm μ Z A t) P := by
  unfold cellTerm
  refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
  have hs : AEMeasurable (fun ω => ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (measurable_const.indicator hA).comp_aemeasurable (hZ i)
  exact AEMeasurable.const_add (AEMeasurable.div_const
    (AEMeasurable.pow_const (AEMeasurable.sub_const (AEMeasurable.const_mul hs _) _) 2) _) _

/-- Expected value of the arithmetic-mean-bounded one-sided cell error. -/
theorem lintegral_cellTerm_le (hN : 0 < N) (Z : Fin N → Ω → E)
    (hlaw : ∀ i, HasLaw (Z i) μ P) (hind : iIndepFun Z P) {A : Set E} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, cellTerm μ Z A t ω ∂P ≤ ENNReal.ofReal (t / 2 + (1 / (2 * t)) * (μ.real A / N)) := by
  unfold cellTerm
  have h1 : ∀ ω, ENNReal.ofReal (t / 2 + (((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω)
      - μ.real A) ^ 2) / (2 * t)) = ENNReal.ofReal (t / 2) + ENNReal.ofReal (1 / (2 * t)) *
      ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω)
      - μ.real A) ^ 2) := by
    intro ω
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  simp_rw [h1]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (t / 2) + ENNReal.ofReal (1 / (2 * t)) * ∫⁻ ω, ENNReal.ofReal
        (((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) - μ.real A) ^ 2) ∂P
      ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (1 / (2 * t)) *
          ENNReal.ofReal (μ.real A / N) := by
        gcongr
        exact lintegral_ofReal_sq_empirical_mass_sub_le hN Z hlaw hind hA
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]

/-- Pointwise: the one-sided cell error of the empirical measure is below `cellTerm`. -/
theorem empirical_sub_le_cellTerm (hN : 0 < N) (Z : Fin N → Ω → E) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    empiricalMeasure (fun i => Z i ω) A - μ A ≤ cellTerm μ Z A t ω := by
  rw [empiricalMeasure_apply_real hN _ hA]
  have hq : μ A = ENNReal.ofReal (μ.real A) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hq, ← ENNReal.ofReal_sub _ measureReal_nonneg]
  unfold cellTerm
  refine ENNReal.ofReal_le_ofReal ?_
  set x := (N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) - μ.real A
  have : x ≤ t / 2 + x ^ 2 / (2 * t) := by
    rw [← sub_nonneg]
    have : t / 2 + x ^ 2 / (2 * t) - x = (x - t) ^ 2 / (2 * t) := by field_simp; ring
    rw [this]; positivity
  exact this

end CellTerm

section Param

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem sum_real_gridCell_le_one (ν : Measure Phase) [IsProbabilityMeasure ν] (s : ℝ) (K : ℤ) :
    ∑ κ ∈ gridBox K, ν.real (gridCell s κ) ≤ 1 := by
  have hd : (↑(gridBox K) : Set _).Pairwise (Function.onFun Disjoint (gridCell s)) := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun z hzi hzj => hij (hzi.symm.trans hzj)
  have := measureReal_biUnion_finset (μ := ν) hd (fun κ _ => measurableSet_gridCell s κ)
  rw [← this]
  exact measureReal_le_one

/-- Expected squared `W₂` for fixed grid parameters. -/
theorem lintegral_wasserstein_sq_le {f₀ : Phase → ℝ} (hf : IsAdmissibleDatum f₀) {R : ℝ}
    (hR : densityLaw f₀ (Metric.closedBall (0 : Phase) R)ᶜ = 0) (hN : 0 < N)
    (Z : Fin N → Ω → Phase) (hlaw : ∀ i, HasLaw (Z i) (densityLaw f₀) P) (hind : iIndepFun Z P)
    {s : ℝ} (hs : 0 < s) {K : ℤ} (hRK : R ≤ K * s) {Q : ℝ} (hQ : (2 * K + 1) * s ≤ Q)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => Z i ω) (densityLaw f₀) ^ 2 ∂P ≤
      ENNReal.ofReal (6 * s ^ 2) + ENNReal.ofReal (6 * Q ^ 2) *
        ENNReal.ofReal ((gridBox K).card * (t / 2) + 1 / (2 * t) * (1 / N)) := by
  have := isProbabilityMeasure_densityLaw hf
  set ν := densityLaw f₀ with hν
  have hgood : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ Metric.closedBall (0 : Phase) R := by
    rw [ae_all_iff]
    intro i
    refine ae_of_ae_map (hlaw i).aemeasurable ?_
    rw [(hlaw i).map_eq]
    exact ae_iff.2 hR
  have hpt : ∀ᵐ ω ∂P, wasserstein 2 (empiricalMeasure fun i => Z i ω) ν ^ 2 ≤
      ENNReal.ofReal (6 * s ^ 2) + ENNReal.ofReal (6 * Q ^ 2) *
        ∑ κ ∈ gridBox K, cellTerm ν Z (gridCell s κ) t ω := by
    filter_upwards [hgood] with ω hω
    have := isProbabilityMeasure_empiricalMeasure hN (fun i => Z i ω)
    have hemp : empiricalMeasure (fun i => Z i ω) (Metric.closedBall (0 : Phase) R)ᶜ = 0 := by
      rw [empiricalMeasure_apply _ Metric.isClosed_closedBall.measurableSet.compl]
      have : ∀ i, (Metric.closedBall (0 : Phase) R)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (Z i ω)
          = 0 := fun i => Set.indicator_of_notMem (by simpa using hω i) _
      simp [this]
    refine (wasserstein_two_sq_le_grid _ ν hs hRK hQ hemp hR).trans ?_
    gcongr with κ hκ
    exact empirical_sub_le_cellTerm hN Z (measurableSet_gridCell s κ) ht ω
  refine (lintegral_mono_ae hpt).trans ?_
  have hmeas : ∀ κ ∈ gridBox K, AEMeasurable (cellTerm ν Z (gridCell s κ) t) P := fun κ _ =>
    aemeasurable_cellTerm Z (fun i => (hlaw i).aemeasurable) (measurableSet_gridCell s κ) t
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ hmeas]
  gcongr
  calc ∑ κ ∈ gridBox K, ∫⁻ ω, cellTerm ν Z (gridCell s κ) t ω ∂P
      ≤ ∑ κ ∈ gridBox K, ENNReal.ofReal (t / 2 + (1 / (2 * t)) * (ν.real (gridCell s κ) / N)) :=
        Finset.sum_le_sum fun κ _ =>
          lintegral_cellTerm_le hN Z hlaw hind (measurableSet_gridCell s κ) ht
    _ = ENNReal.ofReal (∑ κ ∈ gridBox K, (t / 2 + (1 / (2 * t)) *
          (ν.real (gridCell s κ) / N))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro κ _
        positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_div]
        have h1 := sum_real_gridCell_le_one ν s K
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        have : (∑ κ ∈ gridBox K, ν.real (gridCell s κ)) / N ≤ 1 / N := by gcongr
        have h2 : 1 / (2 * t) * ((∑ κ ∈ gridBox K, ν.real (gridCell s κ)) / N) ≤
            1 / (2 * t) * (1 / N) := by gcongr
        linarith

end Param

section Main

theorem quantization_arith {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (a : ℝ) (K : ℤ), 1 ≤ a ∧ a ^ 10 = N ∧ (N : ℝ) ^ (-(1 / 5 : ℝ)) = 1 / a ^ 2 ∧
      R ≤ K * (1 / a) ∧ (2 * K + 1) * (1 / a) ≤ 2 * R + 3 ∧
      ((gridBox K).card : ℝ) ≤ ((2 * R + 3) * a) ^ 6 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hN1 (by norm_num)
  have hapos : 0 < a := by linarith
  have ha10 : a ^ 10 = N := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have ha2 : (N : ℝ) ^ (-(1 / 5 : ℝ)) = 1 / a ^ 2 := by
    have : a ^ 2 = (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
    rw [this, Real.rpow_neg hN0]
    exact (one_div _).symm
  refine ⟨a, ⌈R * a⌉, ha1, ha10, ha2, ?_, ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hapos]
    exact Int.le_ceil _
  · have h1 := Int.ceil_lt_add_one (R * a)
    rw [mul_one_div, div_le_iff₀ hapos]
    nlinarith
  · have hK0 : 0 ≤ ⌈R * a⌉ := Int.ceil_nonneg (by positivity)
    rw [card_gridBox]
    have h1 := Int.ceil_lt_add_one (R * a)
    have h2 : ((2 * ⌈R * a⌉ + 1).toNat : ℝ) = 2 * (⌈R * a⌉ : ℝ) + 1 := by
      have : ((2 * ⌈R * a⌉ + 1).toNat : ℤ) = 2 * ⌈R * a⌉ + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    push_cast
    rw [h2]
    gcongr
    nlinarith

/-- **T1 (`rec_quantization`).** Expected squared `W₂` between the empirical measure of `N` i.i.d.
samples from `f₀` and `f₀` is `O(N^{-1/5})` with a constant depending only on `f₀`. -/
theorem quantization {f₀ : Phase → ℝ} (hf : IsAdmissibleDatum f₀) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z : Fin N → Ω → Phase),
      (∀ i, HasLaw (Z i) (densityLaw f₀) P) → iIndepFun Z P →
      ∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => Z i ω) (densityLaw f₀) ^ 2 ∂P ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 5 : ℝ))) := by
  obtain ⟨R, hRpos, hR⟩ := exists_densityLaw_compl_closedBall hf
  set Q : ℝ := 2 * R + 3 with hQdef
  have hQpos : 0 < Q := by positivity
  refine ⟨6 + 3 * Q ^ 2 * (Q ^ 6 + 1), fun N hN Ω _ P _ Z hlaw hind => ?_⟩
  obtain ⟨a, K, ha1, ha10, ha2, hRK, hQK, hcard⟩ := quantization_arith hRpos hN
  have hapos : 0 < a := by linarith
  have hN0 : 0 < N := hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have ht : 0 < 1 / a ^ 8 := by positivity
  have hmain := lintegral_wasserstein_sq_le hf hR hN0 Z hlaw hind (s := 1 / a)
    (by positivity) hRK hQK ht
  refine hmain.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ha2]
  have hc : ((gridBox K).card : ℝ) * (1 / a ^ 8 / 2) ≤ Q ^ 6 / (2 * a ^ 2) := by
    calc ((gridBox K).card : ℝ) * (1 / a ^ 8 / 2) ≤ (Q * a) ^ 6 * (1 / a ^ 8 / 2) := by gcongr
      _ = Q ^ 6 / (2 * a ^ 2) := by field_simp
  have hd : 1 / (2 * (1 / a ^ 8)) * (1 / (N : ℝ)) = 1 / (2 * a ^ 2) := by
    rw [← ha10]; field_simp
  rw [hd]
  have h3 : 6 * Q ^ 2 * ((gridBox K).card * (1 / a ^ 8 / 2) + 1 / (2 * a ^ 2)) ≤
      6 * Q ^ 2 * (Q ^ 6 / (2 * a ^ 2) + 1 / (2 * a ^ 2)) := by gcongr
  have h4 : 6 * (1 / a) ^ 2 + 6 * Q ^ 2 * (Q ^ 6 / (2 * a ^ 2) + 1 / (2 * a ^ 2)) =
      (6 + 3 * Q ^ 2 * (Q ^ 6 + 1)) * (1 / a ^ 2) := by field_simp; ring
  linarith

end Main

end TerminalFieldCoulomb.Transport
