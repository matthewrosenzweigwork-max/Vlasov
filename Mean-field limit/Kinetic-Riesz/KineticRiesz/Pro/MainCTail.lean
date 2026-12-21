module
public import KineticRiesz.Pro.MainCTailPair
public import KineticRiesz.Pro.MainCUstatL1

/-! The small-radius U-statistic is negligible in integrated L¹.
The strict gap c₂(d−1−s)>1 absorbs a loss in the radial exponent. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {χ : Pos d → ℝ}

theorem tail_tendsto (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ)
    {c : ℝ} (hc : 0 < c) (hcd : 1 < c * ((d : ℝ) - (1 + s)))
    {r : ℕ → ℝ} (hR : ∀ᶠ N in atTop, 0 < r N ∧ r N ≤ (N : ℝ) ^ (-c)) :
    Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
      ‖ustat (fluct (near K χ (r N)) (f t)) Z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  have hi : 1 / c < (d : ℝ) - (1 + s) := by
    rw [div_lt_iff₀ hc, mul_comm]
    exact hcd
  obtain ⟨u, hu, hu'⟩ := exists_between hi
  have hu0 : 0 < u := (by positivity : 0 < 1 / c).trans hu
  have hcu : 0 < c * u - 1 := by
    rw [div_lt_iff₀ hc, mul_comm] at hu
    exact sub_pos.mpr hu
  obtain ⟨B,hB,h⟩ := near_pair_moment hd hK2 hs hKb hr hw hf₀ hT hsol hχ hu0 (by linarith)
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(c * u - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hcu).comp tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (B * (N : ℝ) ^ (-(c * u - 1)) * (T : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ((hlim.const_mul B).mul_const (T : ℝ))
  have hcut : Tendsto (fun N : ℕ => (N : ℝ) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hR, eventually_ge_atTop 2, hcut.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with N hR' hN hk
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have he : B * (N : ℝ) ^ (-(c * u - 1)) = N * (B * ((N : ℝ) ^ (-c)) ^ u) := by
    rw [← Real.rpow_mul hN0.le,
      show -(c * u - 1) = 1 + -c * u by ring, Real.rpow_add hN0, Real.rpow_one]
    ring
  have heT : ENNReal.ofReal (T : ℝ) = volume (Icc (0 : ℝ) T) := by
    rw [Real.volume_Icc, sub_zero]
  rw [he, ENNReal.ofReal_mul (by positivity), heT, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  obtain ⟨hm,hb⟩ := h (r N) ⟨hR'.1, hR'.2.trans hk.le⟩ t ht
  rw [ENNReal.ofReal_mul hN0.le, ENNReal.ofReal_natCast]
  refine (ustat_l1 hN _ hm).trans (mul_le_mul_right (hb.trans ?_) _)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hR'.1.le hR'.2 hu0.le) hB)

#print axioms tail_tendsto
end KineticRiesz.Pro.MainC
