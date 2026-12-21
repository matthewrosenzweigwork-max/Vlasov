module
public import KineticRiesz.Impl.LaneC.LemPairB2

/-! Weighted specialization of LemPairB2.pair_occupation_sq, retaining g². -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow
variable {d : ℕ}

theorem speed_occupation_sq {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t r : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8) (hr : 0 < r)
    (zz : Phase d × Phase d) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hgM : ∀ u ∈ Icc u₀ t, ¬ ‖(P zz u).1.1 - (P zz u).2.1‖ ≤ 2*r → g u = 0) :
    (∫⁻ u in Icc u₀ t, g u) ^ (2 : ℝ) ≤ ENNReal.ofReal (12*r) *
      ∫⁻ u in Icc u₀ t, ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-1 : ℝ) * g u ^ (2:ℝ) := by
  set Y : ℝ → Pos d := fun u => (P zz u).1.1 - (P zz u).2.1 with hYdef
  set W : ℝ → Pos d := fun u => (P zz u).1.2 - (P zz u).2.2 with hWdef
  obtain ⟨hY, hW⟩ := pairPath_relative hP zz
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hΛ : 0 ≤ (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) := by positivity
  have hG : ∀ y, ‖KR K χ R y‖ ≤ (LR : ℝ) * ‖y‖ := fun y => by
    have := hKR.dist_le_mul y 0
    rwa [KR_zero hχ, dist_zero_right, dist_zero_right] at this
  have hA : ∀ s ∈ Icc u₀ t, ‖vlasovForce K (f s) (P zz s).1.1 - vlasovForce K (f s) (P zz s).2.1 +
      ((N : ℝ) - 1)⁻¹ • (KR K χ R ((P zz s).1.1 - (P zz s).2.1) -
        KR K χ R ((P zz s).2.1 - (P zz s).1.1))‖ ≤
      ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * ‖Y s‖ := fun s hs =>
    rel_accel_le (hF s hs) hG hN _ _
  have hsm8 : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8 := hsmall
  set E : Set ℝ := {s | s ∈ Icc u₀ t ∧ ‖Y s‖ ≤ 2 * r} with hEdef
  have hYc : ContinuousOn Y (Icc u₀ t) := fun s hs => (hY s hs).continuousWithinAt
  have hEc : IsClosed E := by
    have := hYc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_closedBall (x := (0 : Pos d)) (ε := 2 * r))
    convert this using 1
    ext s; simp [hEdef, mem_closedBall, dist_zero_right]
  have hEm : MeasurableSet E := hEc.measurableSet
  set J : ℝ → ℝ≥0∞ := (Icc u₀ t).indicator g with hJdef
  have hJm : Measurable J := hg.indicator measurableSet_Icc
  have hsupp : ∀ u ∉ E, J u = 0 := by
    intro u hu
    by_cases hut : u ∈ Icc u₀ t
    · have hYu : ¬‖Y u‖ ≤ 2 * r := fun h => hu ⟨hut, h⟩
      rw [hJdef,indicator_of_mem hut,hgM u hut hYu]
    · simp [hJdef, indicator_of_notMem hut]
  set c : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (12 * r) * ‖W u‖ₑ ^ (-1 : ℝ) with hcdef
  have hc : ∀ u ∈ E, volume E ≤ c u := by
    intro u hu
    by_cases hW0 : W u = 0
    · have : ‖W u‖ₑ ^ (-1 : ℝ) = ⊤ := by
        rw [hW0, enorm_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
      simp only [hcdef, this]
      rw [ENNReal.mul_top (by simp; linarith)]
      exact le_top
    · have hWp : 0 < ‖W u‖ := norm_pos_iff.2 hW0
      have hocc := (geo_occupation hΛ hY hW hA hsm8 hu.1 hu.2 hWp).2
      refine hocc.trans (le_of_eq ?_)
      simp only [hcdef]
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_pos hWp, ← ENNReal.ofReal_mul (by linarith),
        Real.rpow_neg_one, div_eq_mul_inv]
  have key := occupation_weighted hEm hJm hsupp (p := 2) (by norm_num) hc
  have hJint : ∫⁻ u, J u = ∫⁻ u in Icc u₀ t, g u := lintegral_indicator measurableSet_Icc _
  rw [hJint] at key
  refine key.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (show E ⊆ Icc u₀ t from fun _ hs => hs.1))
  refine setLIntegral_mono' hEm fun u hu => ?_
  rw [show (2:ℝ)-1 = 1 by norm_num, ENNReal.rpow_one,hJdef,indicator_of_mem hu.1,hcdef,
    hWdef,mul_assoc]

#print axioms speed_occupation_sq
end KineticRiesz.Pro.MainC
