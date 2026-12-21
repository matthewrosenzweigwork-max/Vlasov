module

public import KineticRiesz.Impl.LaneC.LemPairB2

/-!
# lem:pair, eq:rows / eq:B2: integrating the occupation bound over one endpoint (l.1392-1405)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- Per pair: `F² ≤ (M S)² · 12 r · ∫ 1_{|Y|≤2r} |W|⁻¹` whenever `F ≤ ∫ |G_u|` and
`|G_u| ≤ M S 1_{|Y(u)| ≤ 2r}` on `[u₀,t]`. -/
theorem pair_sq_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t r : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8) (hr : 0 < r)
    {G : ℝ → Phase d × Phase d → ℝ≥0∞} {Fv : Phase d × Phase d → ℝ≥0∞} {Mz : Phase d × Phase d → ℝ≥0∞}
    (hG : ∀ zz, ∀ u ∈ Icc u₀ t, G u zz ≤ Mz zz * (closedBall (0 : Pos d) (2 * r)).indicator 1
      ((P zz u).1.1 - (P zz u).2.1))
    (hFG : ∀ zz, Fv zz ≤ ∫⁻ u in Icc u₀ t, G u zz) (zz : Phase d × Phase d) :
    Fv zz ^ (2 : ℝ) ≤ Mz zz ^ (2 : ℝ) * ENNReal.ofReal (12 * r) *
      ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * r)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-1 : ℝ) := by
  refine le_trans ?_ (pair_lintegral_sq hχ hP hF hKR hN hsmall hr zz (Mz zz))
  refine ENNReal.rpow_le_rpow ((hFG zz).trans ?_) (by norm_num)
  exact setLIntegral_mono' measurableSet_Icc (hG zz)

/-- eq:rows, second endpoint integrated (`z₁` fixed), and the first endpoint integrated (`z₂` fixed),
against `g dz` with `g ≤ C_w wt` resp. `g S² ≤ C_w wt` (l.1399-1403). -/
theorem rows_bound (hd : 1 ≤ d) : ∃ A₁ A₂ : ℝ≥0, ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h r : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    IsRadialCutoff χ → IsPairPath K χ f N R u₀ t P →
    (∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u))) →
    LipschitzWith LR (KR K χ R) → 2 ≤ N → 0 < h → u₀ ≤ t → t - u₀ ≤ h →
    ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 → 0 < r →
    ∀ {G : ℝ → Phase d × Phase d → ℝ≥0∞} {Fv : Phase d × Phase d → ℝ≥0∞} {M : ℝ≥0∞}
      {S : Phase d → ℝ≥0∞}, M ≠ ⊤ → (∀ z, S z ≠ ⊤) →
    (∀ zz, ∀ u ∈ Icc u₀ t, G u zz ≤ M * S zz.1 * (closedBall (0 : Pos d) (2 * r)).indicator 1
      ((P zz u).1.1 - (P zz u).2.1)) →
    (∀ zz, Fv zz ≤ ∫⁻ u in Icc u₀ t, G u zz) →
    ∀ {wt g : Phase d → ℝ} {m : Pos d → ℝ} {Me M1 Pd Cw : ℝ}, Measurable wt → Measurable g →
    Measurable m → Integrable m → (∀ v, 0 ≤ m v ∧ m v ≤ Me) → ∫ v, m v ≤ M1 →
    (∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v) →
    (∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd) →
    0 ≤ Cw →
    let Bnd : ℝ≥0 → ℝ≥0∞ := fun A => ENNReal.ofReal (12 * r) * ENNReal.ofReal h *
      ENNReal.ofReal Cw * ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * (volume (closedBall (0 : Pos d) (2 * r)) *
        (ENNReal.ofReal Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-1 : ℝ))) +
          ENNReal.ofReal M1))
    ((∀ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (Cw * wt z)) →
      ∀ z₁, ∫⁻ z₂, Fv (z₁, z₂) ^ (2 : ℝ) ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
        (M * S z₁) ^ (2 : ℝ) * Bnd A₁) ∧
    ((∀ z, ENNReal.ofReal (g z) * S z ^ (2 : ℝ) ≤ ENNReal.ofReal (Cw * wt z)) →
      ∀ z₂, ∫⁻ z₁, Fv (z₁, z₂) ^ (2 : ℝ) ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
        M ^ (2 : ℝ) * Bnd A₂) := by
  obtain ⟨A₁, hA₁⟩ := occint_second d hd
  obtain ⟨A₂, hA₂⟩ := occint_first d hd
  refine ⟨A₁, A₂, ?_⟩
  intro K χ f N R u₀ t h r L LR P hχ hP hF hKR hN hh hut hth hsmall hr G Fv M S hMt hSt hG hFG
    wt g m Me M1 Pd Cw hwt hg hm hmi hmM hmI henv hdrift hCw Bnd
  have hsm8 : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hΛ : 0 ≤ (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) := by
      have : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
      positivity
    have : (t - u₀) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by linarith) hth 2
    nlinarith [mul_le_mul_of_nonneg_left this hΛ]
  have hsq := fun zz => pair_sq_le (Mz := fun zz => M * S zz.1) hχ hP hF hKR hN hsm8 hr hG hFG zz
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hgm : Measurable fun z => ENNReal.ofReal (g z) := hg.ennreal_ofReal
  set I : Phase d × Phase d → ℝ≥0∞ := fun zz => ∫⁻ u in Icc u₀ t,
    (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) *
      ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-1 : ℝ) with hI
  have hvol : ENNReal.ofReal (t - u₀) ≤ ENNReal.ofReal h := ENNReal.ofReal_le_ofReal hth
  constructor
  · intro hgw z₁
    have hT := tonelli_endpoint hPc (e := fun z₂ => (z₁, z₂)) (by fun_prop) hwt (r := r) (b' := 1)
      (fun u hu => hA₁ hP hF hKR hN hh hut hth hsmall hu z₁ zero_le_one hm hmi hmM hmI henv
        (hdrift u hu) r)
    calc ∫⁻ z₂, Fv (z₁, z₂) ^ (2 : ℝ) ∂(volume.withDensity fun z => ENNReal.ofReal (g z))
        ≤ ∫⁻ z₂, ENNReal.ofReal (g z₂) * Fv (z₁, z₂) ^ (2 : ℝ) :=
          lintegral_withDensity_le_lintegral_mul _ hgm _
      _ ≤ ∫⁻ z₂, (M * S z₁) ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ENNReal.ofReal Cw *
            (I (z₁, z₂) * ENNReal.ofReal (wt z₂)) := by
          refine lintegral_mono fun z₂ => ?_
          have h1 := hsq (z₁, z₂)
          have h2 := hgw z₂
          rw [ENNReal.ofReal_mul hCw] at h2
          calc ENNReal.ofReal (g z₂) * Fv (z₁, z₂) ^ (2 : ℝ)
              ≤ ENNReal.ofReal Cw * ENNReal.ofReal (wt z₂) *
                  ((M * S z₁) ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * I (z₁, z₂)) :=
                mul_le_mul' h2 h1
            _ = _ := by ring
      _ = (M * S z₁) ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ENNReal.ofReal Cw *
            ∫⁻ z₂, I (z₁, z₂) * ENNReal.ofReal (wt z₂) := by
          rw [lintegral_const_mul']
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
            (by norm_num) (ENNReal.mul_ne_top hMt (hSt z₁))) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top
      _ ≤ (M * S z₁) ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ENNReal.ofReal Cw *
            (ENNReal.ofReal h * (((A₁ * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) *
              (volume (closedBall (0 : Pos d) (2 * r)) *
              (ENNReal.ofReal Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-1 : ℝ))) +
                ENNReal.ofReal M1)))) := by
          gcongr
          exact hT.trans (mul_le_mul' hvol le_rfl)
      _ = (M * S z₁) ^ (2 : ℝ) * Bnd A₁ := by simp only [Bnd]; ring
  · intro hgS z₂
    have hT := tonelli_endpoint hPc (e := fun z₁ => (z₁, z₂)) (by fun_prop) hwt (r := r) (b' := 1)
      (fun u hu => hA₂ hP hF hKR hN hh hut hth hsmall hu z₂ zero_le_one hm hmi hmM hmI henv
        (hdrift u hu) r)
    calc ∫⁻ z₁, Fv (z₁, z₂) ^ (2 : ℝ) ∂(volume.withDensity fun z => ENNReal.ofReal (g z))
        ≤ ∫⁻ z₁, ENNReal.ofReal (g z₁) * Fv (z₁, z₂) ^ (2 : ℝ) :=
          lintegral_withDensity_le_lintegral_mul _ hgm _
      _ ≤ ∫⁻ z₁, M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ENNReal.ofReal Cw *
            (I (z₁, z₂) * ENNReal.ofReal (wt z₁)) := by
          refine lintegral_mono fun z₁ => ?_
          have h1 := hsq (z₁, z₂)
          have h2 := hgS z₁
          rw [ENNReal.ofReal_mul hCw] at h2
          simp only at h1
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h1
          calc ENNReal.ofReal (g z₁) * Fv (z₁, z₂) ^ (2 : ℝ)
              ≤ ENNReal.ofReal (g z₁) * (M ^ (2 : ℝ) * S z₁ ^ (2 : ℝ) * ENNReal.ofReal (12 * r) *
                  I (z₁, z₂)) := mul_le_mul' le_rfl h1
            _ = (ENNReal.ofReal (g z₁) * S z₁ ^ (2 : ℝ)) *
                  (M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * I (z₁, z₂)) := by ring
            _ ≤ (ENNReal.ofReal Cw * ENNReal.ofReal (wt z₁)) *
                  (M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * I (z₁, z₂)) := mul_le_mul' h2 le_rfl
            _ = _ := by ring
      _ = M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ENNReal.ofReal Cw *
            ∫⁻ z₁, I (z₁, z₂) * ENNReal.ofReal (wt z₁) := by
          rw [lintegral_const_mul']
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
            (by norm_num) hMt) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      _ ≤ M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ENNReal.ofReal Cw *
            (ENNReal.ofReal h * (((A₂ * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) *
              (volume (closedBall (0 : Pos d) (2 * r)) *
              (ENNReal.ofReal Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-1 : ℝ))) +
                ENNReal.ofReal M1)))) := by
          gcongr
          exact hT.trans (mul_le_mul' hvol le_rfl)
      _ = M ^ (2 : ℝ) * Bnd A₂ := by simp only [Bnd]; ring

end KineticRiesz.Impl.LaneC.LemPairAux
