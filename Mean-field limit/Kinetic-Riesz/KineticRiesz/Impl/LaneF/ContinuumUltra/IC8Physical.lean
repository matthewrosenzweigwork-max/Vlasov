module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC8Context
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICMixedHLS

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Filter Set Metric KineticRiesz
open KineticRiesz.Impl.LaneI X7gIC5
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def densityTimeMoment (p b : ℝ) (F : ℝ × Pos d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, (∫⁻ x, F (t,x) ^ p) ∂(timeSlab b)

/-- The exact physical bootstrap inequality for two cutoffs, before choosing the low cutoff
and absorbing. Both densities are pushforwards of the original subfamilies. -/
theorem ic8_physical_step (hd : 4 ≤ d) :
    ∃ H : ℝ, 0 < H ∧ ∀ {s : ℝ} (_hs0 : 0 < s) (_hs2 : s ≤ 2) (S : ℝ)
      {f₀ : Phase d → ℝ} (_hp : IsProbDensity f₀)
      (_hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
      {b : ℝ} (_hb : 0 < b) {f : ℝ → Phase d → ℝ} (_hf : IsSmoothRieszSol s 1 f₀ 0 b f)
      {Φ : ℝ → Phase d → Phase d} (_hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
      {Yi : ℝ → Phase d → Phase d} (_hCtx : IC8Context s f₀ b f Φ Yi) {lam L : ℝ}
      (_hlam : 1 ≤ lam) (_hL : 1 ≤ L),
      let p := ((d : ℝ) + 3) / (d : ℝ)
      let j := phaseCost (s := s) (b := b) f₀ f Φ (tailSet (accel s f Φ b) lam)
      let F := Function.uncurry (labelDensityE (tailSet (accel s f Φ b) lam) f₀ Yi)
      let G := Function.uncurry (labelDensityE (tailSet (accel s f Φ b) L) f₀ Yi)
      j ≤ ENNReal.ofReal b * (IC8LowConstant d s S * ENNReal.ofReal (L ^ (3 : ℝ)) + 1) *
          (j / ENNReal.ofReal lam) +
        ENNReal.ofReal H * (j / ENNReal.ofReal lam) ^ (1 - 3 / (d : ℝ)) *
          (densityTimeMoment p b F) ^ ((3 / (d : ℝ)) / p) * (densityTimeMoment p b G) ^ (1 / p) := by
  obtain ⟨H, hH, hMix⟩ := inversecube_mixed_HLS hd
  refine ⟨H, hH, ?_⟩
  intro s hs0 hs2 S f₀ hp hS b hb f hf Φ hΦ Yi hCtx lam L hlam hL p j F G
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : s + 1 < (d : ℝ) := by linarith
  let A := tailSet (accel s f Φ b) lam
  let B := tailSet (accel s f Φ b) L
  let M := labelWeight f₀ A
  let K := IC8LowConstant d s S * ENNReal.ofReal (L ^ (3 : ℝ)) + 1
  let τ := timeSlab b
  have ham := measurable_accel hs0 hsd hb hf hΦ
  have hA : MeasurableSet A := measurableSet_le measurable_const ham
  have hB : MeasurableSet B := measurableSet_le measurable_const ham
  have hFm : Measurable F :=
    measurable_labelDensityE hA hCtx.data_cont.measurable hCtx.cont.measurable
  have hGm : Measurable G :=
    measurable_labelDensityE hB hCtx.data_cont.measurable hCtx.cont.measurable
  have hLwm : Measurable (Function.uncurry (labelDensityE Bᶜ f₀ Yi)) :=
    measurable_labelDensityE hB.compl hCtx.data_cont.measurable hCtx.cont.measurable
  have hmlam : M ≤ j / ENNReal.ofReal lam := by
    have hlam' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hlam)).ne'
    exact (ENNReal.le_div_iff_mul_le (Or.inl hlam') (Or.inl ENNReal.ofReal_ne_top)).2
      (by simpa only [M,j,labelWeight,phaseCost,A,tailSet,mul_comm (ENNReal.ofReal lam),mul_comm (accel s f Φ b _)] using
        tailMass_mul_le_cost volume ham hCtx.data_cont.measurable hp.1 (zero_le_one.trans hlam))
  have hper : ∀ t ∈ Ioo (0 : ℝ) b, ∫⁻ x, F (t,x) * ‖rieszFieldSmooth s (f t) x‖ₑ ≤
      K * M + ∫⁻ x, F (t,x) * ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G (t,y) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) b := Ioo_subset_Icc_self ht
    have hy : Measurable (Yi t) := hCtx.cont.measurable.comp (measurable_const.prodMk measurable_id)
    have hM (A' : Set (Phase d)) (hA' : MeasurableSet A') :
        ∫⁻ x, labelDensityE A' f₀ Yi t x ≤ 1 :=
      (le_of_eq (ic8_context_mass hCtx ht' hA')).trans (labelWeight_le_one hp A')
    have hsplit (y : Pos d) : ENNReal.ofReal (spatialDensity (f t) y) =
        labelDensityE Bᶜ f₀ Yi t y + G (t,y) := by
      rw [← hCtx.fullDensity t ht' y]
      change labelDensityE univ f₀ Yi t y = labelDensityE Bᶜ f₀ Yi t y + labelDensityE B f₀ Yi t y
      rw [add_comm, labelDensityE_add_compl hB hCtx.data_cont.measurable hy]
      simp only [labelDensityE, indicator_univ]
    have hD (y : Pos d) : labelDensityE Bᶜ f₀ Yi t y ≤
        IC8DensConstant d S * ENNReal.ofReal (L ^ d) :=
      (low_acceleration_slice hs0 hsd hp.1 hb hf hΦ ht' (hCtx.inv t ht').2 (zero_le_one.trans hL) y).trans
        (densPConstE_le_pow hL hS)
    obtain ⟨hρ, hρc, hρ0⟩ := hCtx.space t ht'
    have hU (x : Pos d) : ‖rieszFieldSmooth s (f t) x‖ₑ ≤
        K + ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G (t,y) :=
      force_split hs0 hs2 hsd hρ hρc hρ0 (hLwm.comp measurable_prodMk_left)
        (hGm.comp measurable_prodMk_left) hsplit (hM _ hB.compl) (hM _ hB) hL hD x
    calc _ ≤ ∫⁻ x, F (t,x) * (K + ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G (t,y)) :=
          lintegral_mono fun x => mul_le_mul_right (hU x) _
      _ = _ := by
        simp_rw [mul_add]
        have hm : Measurable (fun x : Pos d => F (t,x)) := hFm.comp measurable_prodMk_left
        rw [lintegral_add_left (hm.mul_const K), lintegral_mul_const K hm]
        change (∫⁻ x, labelDensityE A f₀ Yi t x) * K + _ = K * M + _
        rw [ic8_context_mass hCtx ht' hA, mul_comm K M]
  have hτ : τ univ = ENNReal.ofReal b := by
    change (volume.restrict (Ioo (0 : ℝ) b)) univ = _
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have hM' : ∀ᵐ t ∂τ, ∫⁻ x, F (t,x) ≤ j / ENNReal.ofReal lam := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact (le_of_eq (ic8_context_mass hCtx (Ioo_subset_Icc_self ht) hA)).trans hmlam
  have hJ := ic8_context_cost hs0 hsd hp.1 hb hf hΦ hCtx hA
  calc j = ∫⁻ t, (∫⁻ x, F (t,x) * ‖rieszFieldSmooth s (f t) x‖ₑ) ∂τ := hJ.symm
    _ ≤ ∫⁻ t, (K * M + ∫⁻ x, F (t,x) * ∫⁻ y,
        ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G (t,y)) ∂τ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
        exact hper t ht
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, hτ, mul_comm (K * M), ← mul_assoc]
      exact add_le_add (mul_le_mul_right hmlam _)
        (hMix τ F G hFm hGm (j / ENNReal.ofReal lam) hM')

end KineticRiesz.Impl.LaneF.ContinuumUltra
