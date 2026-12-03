import Mathlib
import TerminalFieldCoulomb.Cube.OccupationHolder
import TerminalFieldCoulomb.Comparison.PhaseIntegrals

/-!
# Occupation bound: product expansion and the `L^{q'}(σ)` estimate of `e^{U/M}-1`
(supporting estimate `cube_occupation`, the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage--the corresponding source passage): "As `e^{U/M_a}-1 ≤ (e-1)U/M_a`, interpolation gives
`‖e^{U/M_a}-1‖_{L^{q'}(σ)} ≤ C M_a^{-1+1/q}`.  Expand the product of `1+(e^{U/M_a}-1)` over all
labels."

* `occ_lintegral_prod_one_add`: if the `k`-particle moments satisfy `E ∏_{i<k} g(Z_{ι i}) ≤ A B^k`
  for every injection `ι : Fin k ↪ Fin N` (`1 ≤ k ≤ N`) and `A ≥ 1`, then
  `E ∏_{i<N} (1 + g(Z_i)) ≤ A (1+B)^N` (expansion over subsets of the labels).
* `occ_expm1_norm_le`: `‖e^{U/M}-1‖_{L^p(σ)} ≤ (e-1) (K/M)^{1/p}` when `0 ≤ U ≤ M`,
  `∫ U σ ≤ K`, `p ≥ 1`.
* `occ_u_sigma_le`: `∫ u(x-y) σ(y,v) ≤ cSigma` when `u ≥ 0`, `∫ u ≤ 1`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Finset
open scoped ENNReal
open TerminalFieldCoulomb.Hierarchy

/-- Expansion of `∏ (1 + g)` over subsets, with injective sub-label moments. -/
theorem occ_lintegral_prod_one_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (Z : Fin N → Ω → Phase1) (hZ : ∀ i, Measurable (Z i))
    {g : Phase1 → ℝ≥0∞} (hg : Measurable g) {A B : ℝ≥0∞} (hA : 1 ≤ A)
    (hk : ∀ k, 1 ≤ k → k ≤ N → ∀ ι : Fin k ↪ Fin N,
      ∫⁻ ω, ∏ i : Fin k, g (Z (ι i) ω) ∂P ≤ A * B ^ k) :
    ∫⁻ ω, ∏ i : Fin N, (1 + g (Z i ω)) ∂P ≤ A * (1 + B) ^ N := by
  have hexp : ∀ ω, ∏ i : Fin N, (1 + g (Z i ω)) =
      ∑ S ∈ (univ : Finset (Fin N)).powerset, ∏ i ∈ S, g (Z i ω) := fun ω =>
    Finset.prod_one_add _
  simp_rw [hexp]
  have hm : ∀ S : Finset (Fin N), Measurable fun ω => ∏ i ∈ S, g (Z i ω) := fun S =>
    Finset.measurable_prod _ fun i _ => hg.comp (hZ i)
  rw [lintegral_finsetSum _ (fun S _ => hm S)]
  have hS : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ∫⁻ ω, ∏ i ∈ S, g (Z i ω) ∂P ≤ A * B ^ S.card := by
    intro S _
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [Finset.card_eq_zero.1 h0]
      simpa using hA
    · set ι := S.orderEmbOfFin rfl with hι
      have hprod : ∀ ω, ∏ i ∈ S, g (Z i ω) = ∏ j : Fin S.card, g (Z (ι j) ω) := by
        intro ω
        have himg : (univ : Finset (Fin S.card)).image ι = S := by
          simpa [hι] using Finset.image_orderEmbOfFin_univ S rfl
        conv_lhs => rw [← himg]
        exact Finset.prod_image (fun x _ y _ h => ι.injective h)
      have hk' := hk S.card hpos (by simpa using Finset.card_le_univ S) ι.toEmbedding
      simp_rw [hprod]
      exact hk'
  calc ∑ S ∈ (univ : Finset (Fin N)).powerset, ∫⁻ ω, ∏ i ∈ S, g (Z i ω) ∂P
      ≤ ∑ S ∈ (univ : Finset (Fin N)).powerset, A * B ^ S.card := Finset.sum_le_sum hS
    _ = A * ∑ S ∈ (univ : Finset (Fin N)).powerset, B ^ S.card * 1 ^ (N - S.card) := by
        rw [Finset.mul_sum]; simp
    _ = A * (1 + B) ^ N := by
        have h := Finset.sum_pow_mul_eq_add_pow B 1 (univ : Finset (Fin N))
        simp only [Finset.card_univ, Fintype.card_fin] at h
        rw [h, add_comm]

theorem occ_exp_sub_one_le_chord {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp y - 1 ≤ (Real.exp 1 - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.2 h1) h0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
  nlinarith

theorem occ_expm1_pow_le {u M p : ℝ} (hM : 0 < M) (hu0 : 0 ≤ u) (huM : u ≤ M) (hp : 1 ≤ p) :
    (Real.exp (u / M) - 1) ^ p ≤ (Real.exp 1 - 1) ^ p / M * u := by
  have hy0 : 0 ≤ u / M := div_nonneg hu0 hM.le
  have hy1 : u / M ≤ 1 := (div_le_one hM).2 huM
  have hr0 : 0 ≤ Real.exp (u / M) - 1 := by linarith [Real.add_one_le_exp (u / M)]
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (Real.exp (u / M) - 1) ^ p ≤ ((Real.exp 1 - 1) * (u / M)) ^ p :=
        Real.rpow_le_rpow hr0 (occ_exp_sub_one_le_chord hy0 hy1) (by linarith)
    _ = (Real.exp 1 - 1) ^ p * (u / M) ^ p := Real.mul_rpow he hy0
    _ ≤ (Real.exp 1 - 1) ^ p * (u / M) := by
        gcongr
        exact Real.rpow_le_self_of_le_one hy0 hy1 hp
    _ = (Real.exp 1 - 1) ^ p / M * u := by ring

/-- `‖e^{U/M} - 1‖_{L^p(σ)} ≤ (e-1)(K/M)^{1/p}` (the corresponding source passage--the corresponding source passage). -/
theorem occ_expm1_norm_le {U : Phase1 → ℝ} (hU0 : ∀ z, 0 ≤ U z) {M : ℝ} (hM : 0 < M)
    (hUM : ∀ z, U z ≤ M) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∫⁻ z, ENNReal.ofReal (U z) * ENNReal.ofReal (occSigma z) ≤ ENNReal.ofReal K)
    {p : ℝ} (hp : 1 ≤ p) :
    occNorm p (fun z => ENNReal.ofReal (Real.exp (U z / M) - 1)) ≤
      ENNReal.ofReal ((Real.exp 1 - 1) * (K / M) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold occNorm
  have hpt : ∀ z, ENNReal.ofReal (Real.exp (U z / M) - 1) ^ p * ENNReal.ofReal (occSigma z) ≤
      ENNReal.ofReal ((Real.exp 1 - 1) ^ p / M) *
        (ENNReal.ofReal (U z) * ENNReal.ofReal (occSigma z)) := by
    intro z
    have hy0 : 0 ≤ U z / M := div_nonneg (hU0 z) hM.le
    have hr0 : 0 ≤ Real.exp (U z / M) - 1 := by linarith [Real.one_le_exp hy0]
    have hs := (occSigma_pos z).le
    have hc : 0 ≤ (Real.exp 1 - 1) ^ p / M := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hr0 hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0 p),
      ← ENNReal.ofReal_mul (hU0 z), ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have := occ_expm1_pow_le hM (hU0 z) (hUM z) hp
    nlinarith
  calc (∫⁻ z, ENNReal.ofReal (Real.exp (U z / M) - 1) ^ p * ENNReal.ofReal (occSigma z)) ^ (1 / p)
      ≤ (ENNReal.ofReal ((Real.exp 1 - 1) ^ p / M) * ENNReal.ofReal K) ^ (1 / p) := by
        gcongr
        calc _ ≤ ∫⁻ z, ENNReal.ofReal ((Real.exp 1 - 1) ^ p / M) *
              (ENNReal.ofReal (U z) * ENNReal.ofReal (occSigma z)) := lintegral_mono hpt
          _ = ENNReal.ofReal ((Real.exp 1 - 1) ^ p / M) * ∫⁻ z,
              ENNReal.ofReal (U z) * ENNReal.ofReal (occSigma z) := by
            rw [lintegral_const_mul']
            exact ENNReal.ofReal_ne_top
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal ((Real.exp 1 - 1) * (K / M) ^ (1 / p)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        have : (Real.exp 1 - 1) ^ p / M * K = ((Real.exp 1 - 1) ^ p) * (K / M) := by ring
        rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul he,
          mul_one_div_cancel hp0.ne', Real.rpow_one]

theorem occ_u_sigma_le {u : Space → ℝ} (hum : Measurable u)
    (hu1 : ∫⁻ y, ENNReal.ofReal (u y) ≤ 1) (x : Space) :
    ∫⁻ z : Phase1, ENNReal.ofReal (u (x - z.1)) * ENNReal.ofReal (occSigma z) ≤
      Comparison.cSigma := by
  have hle : ∀ z : Phase1, ENNReal.ofReal (occSigma z) ≤ Comparison.sigV z.2 := fun z =>
    Comparison.ofReal_sigmaW_le (WithLp.toLp 2 z)
  have hm1 : Measurable fun y : Space => ENNReal.ofReal (u (x - y)) :=
    ENNReal.measurable_ofReal.comp (hum.comp (measurable_const.sub measurable_id))
  calc ∫⁻ z : Phase1, ENNReal.ofReal (u (x - z.1)) * ENNReal.ofReal (occSigma z)
      ≤ ∫⁻ z : Phase1, ENNReal.ofReal (u (x - z.1)) * Comparison.sigV z.2 :=
        lintegral_mono fun z => by gcongr; exact hle z
    _ = (∫⁻ y : Space, ENNReal.ofReal (u (x - y))) * ∫⁻ v : Space, Comparison.sigV v := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hm1.aemeasurable Comparison.measurable_sigV.aemeasurable
    _ ≤ 1 * Comparison.cSigma := by
        rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (u y)) x]
        exact mul_le_mul' hu1 le_rfl
    _ = _ := one_mul _

end TerminalFieldCoulomb.Cube
