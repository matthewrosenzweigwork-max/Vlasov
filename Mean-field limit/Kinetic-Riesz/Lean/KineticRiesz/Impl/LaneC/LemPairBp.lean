module

public import KineticRiesz.Impl.LaneC.LemPairDeriv
public import KineticRiesz.Impl.LaneC.LemPairRows

/-!
# lem:pair, row 8: the `L^p` estimate eq:Bp (l.1431-1440)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- eq:occupation with exponent `p ≥ 1` for the occupation time of the `2ρ`-ball. -/
theorem pair_occ_rpow {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t ρ : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8) (hρ : 0 < ρ)
    (zz : Phase d × Phase d) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1)) ^ p ≤ ENNReal.ofReal (12 * ρ) ^ (p - 1) *
      ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-(p - 1)) := by
  set Y : ℝ → Pos d := fun u => (P zz u).1.1 - (P zz u).2.1 with hYdef
  set W : ℝ → Pos d := fun u => (P zz u).1.2 - (P zz u).2.2 with hWdef
  obtain ⟨hY, hW⟩ := pairPath_relative hP zz
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hΛ : 0 ≤ (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) :=
    add_nonneg L.2 (mul_nonneg zero_le_two (mul_nonneg hc0 LR.2))
  have hG : ∀ y, ‖KR K χ R y‖ ≤ (LR : ℝ) * ‖y‖ := fun y => by
    have := hKR.dist_le_mul y 0
    rwa [KR_zero hχ, dist_zero_right, dist_zero_right] at this
  have hA : ∀ s ∈ Icc u₀ t, ‖vlasovForce K (f s) (P zz s).1.1 - vlasovForce K (f s) (P zz s).2.1 +
      ((N : ℝ) - 1)⁻¹ • (KR K χ R ((P zz s).1.1 - (P zz s).2.1) -
        KR K χ R ((P zz s).2.1 - (P zz s).1.1))‖ ≤
      ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * ‖Y s‖ := fun s hs =>
    rel_accel_le (hF s hs) hG hN _ _
  set E : Set ℝ := {s | s ∈ Icc u₀ t ∧ ‖Y s‖ ≤ 2 * ρ} with hEdef
  have hYc : ContinuousOn Y (Icc u₀ t) := fun s hs => (hY s hs).continuousWithinAt
  have hEc : IsClosed E := by
    have := hYc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_closedBall (x := (0 : Pos d)) (ε := 2 * ρ))
    convert this using 1
    ext s; simp [hEdef, mem_closedBall, dist_zero_right]
  have hEm : MeasurableSet E := hEc.measurableSet
  set J : ℝ → ℝ≥0∞ := E.indicator fun _ => 1 with hJdef
  have hind : ∀ u ∈ Icc u₀ t, J u =
      (closedBall (0 : Pos d) (2 * ρ)).indicator 1 (Y u) := by
    intro u hu
    by_cases h : ‖Y u‖ ≤ 2 * ρ
    · rw [hJdef, indicator_of_mem (show u ∈ E from ⟨hu, h⟩), indicator_of_mem
        (by simpa [mem_closedBall, dist_zero_right] using h)]; rfl
    · rw [hJdef, indicator_of_notMem (fun hE => h hE.2), indicator_of_notMem
        (by simpa [mem_closedBall, dist_zero_right] using h)]
  have hJint : ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1 (Y u) =
      ∫⁻ u, J u := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Icc u₀ t
    · rw [indicator_of_mem hu, hind u hu]
    · rw [indicator_of_notMem hu, hJdef, indicator_of_notMem (fun hE => hu hE.1)]
  set c : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (12 * ρ) * ‖W u‖ₑ ^ (-1 : ℝ) with hcdef
  have hc : ∀ u ∈ E, volume E ≤ c u := by
    intro u hu
    by_cases hW0 : W u = 0
    · have : ‖W u‖ₑ ^ (-1 : ℝ) = ⊤ := by
        rw [hW0, enorm_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
      simp only [hcdef, this]
      rw [ENNReal.mul_top (by simp; linarith)]
      exact le_top
    · have hWp : 0 < ‖W u‖ := norm_pos_iff.2 hW0
      have hocc := (geo_occupation hΛ hY hW hA hsmall hu.1 hu.2 hWp).2
      refine hocc.trans (le_of_eq ?_)
      simp only [hcdef]
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_pos hWp, ← ENNReal.ofReal_mul (by linarith),
        Real.rpow_neg_one, div_eq_mul_inv]
  have hsupp : ∀ u ∉ E, J u = 0 := fun u hu => indicator_of_notMem hu _
  have key := occupation_weighted (J := J) hEm (measurable_const.indicator hEm) hsupp hp hc
  rw [hJint]
  refine key.trans ?_
  have hp1 : 0 ≤ p - 1 := by linarith
  have hpt : ∀ u ∈ E, c u ^ (p - 1) * J u ^ p =
      ENNReal.ofReal (12 * ρ) ^ (p - 1) * ‖W u‖ₑ ^ (-(p - 1)) := by
    intro u hu
    rw [hJdef, indicator_of_mem hu, ENNReal.one_rpow, mul_one, hcdef,
      ENNReal.mul_rpow_of_nonneg _ _ hp1, ← ENNReal.rpow_mul]
    congr 2; ring
  rw [setLIntegral_congr_fun hEm hpt]
  have hWc : ContinuousOn W (Icc u₀ t) := fun s hs => (hW s hs).continuousWithinAt
  have hWm : AEMeasurable (fun u => ‖W u‖ₑ ^ (-(p - 1))) (volume.restrict E) :=
    ((hWc.mono (fun s hs => hs.1)).aemeasurable hEm).enorm.pow_const _
  rw [lintegral_const_mul'' _ hWm]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_indicator hEm, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ E
  · rw [indicator_of_mem hu, indicator_of_mem hu.1, indicator_of_mem (by
      simpa [mem_closedBall, dist_zero_right] using hu.2), Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hu]; exact bot_le

/-- Jensen/Hölder in time on a window of length `t - u₀`. -/
theorem time_rpow_le {g : ℝ → ℝ≥0∞} {u₀ t : ℝ} (hg : AEMeasurable g (volume.restrict (Icc u₀ t)))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ u in Icc u₀ t, g u) ^ p ≤ ENNReal.ofReal (t - u₀) ^ (p - 1) * ∫⁻ u in Icc u₀ t, g u ^ p := by
  rcases hp.eq_or_lt with h1 | h1
  · subst h1; simp
  have hpq := Real.HolderConjugate.conjExponent h1
  set q := p.conjExponent
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc u₀ t)) hpq hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul,
    Real.volume_Icc] at key
  have hp0 : 0 ≤ p := by linarith
  calc (∫⁻ u in Icc u₀ t, g u) ^ p
      ≤ ((∫⁻ u in Icc u₀ t, g u ^ p) ^ (1 / p) * ENNReal.ofReal (t - u₀) ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow key hp0
    _ = (∫⁻ u in Icc u₀ t, g u ^ p) * ENNReal.ofReal (t - u₀) ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have hq : 1 / q * p = p - 1 := by
          have hp1 : p - 1 ≠ 0 := by linarith
          simp only [q, Real.conjExponent]
          field_simp
        rw [hq, one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]
    _ = _ := mul_comm _ _

end KineticRiesz.Impl.LaneC.LemPairAux
