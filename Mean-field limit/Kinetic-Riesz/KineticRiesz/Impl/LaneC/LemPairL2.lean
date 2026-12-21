module

public import KineticRiesz.Impl.LaneC.LemPairRows
public import KineticRiesz.Impl.LaneC.LemPairMeas

/-!
# lem:pair, eq:rows / eq:B2 in `L²` form (l.1392-1405)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- The occupation constant of `rows_bound`. -/
@[expose] noncomputable def occBnd (d : ℕ) (r h Cw Me M1 : ℝ) (A : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (12 * r) * ENNReal.ofReal h * ENNReal.ofReal Cw *
    ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * (volume (closedBall (0 : Pos d) (2 * r)) *
      (ENNReal.ofReal Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-1 : ℝ))) +
        ENNReal.ofReal M1))

theorem occBnd_mono {r h Cw Me M1 : ℝ} {A A' : ℝ≥0} (hA : A ≤ A') :
    occBnd d r h Cw Me M1 A ≤ occBnd d r h Cw Me M1 A' := by
  unfold occBnd; gcongr

theorem occBnd_ne_top (hd : 2 ≤ d) (r h Cw Me M1 : ℝ) (A : ℝ≥0) :
    occBnd d r h Cw Me M1 A ≠ ⊤ := by
  have hI := lintegral_ball_rpow_lt_top (d := d) (by omega) (b' := 1)
    (by exact_mod_cast (show 1 < d by omega))
  unfold occBnd
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (ENNReal.mul_ne_top
    measure_closedBall_lt_top.ne (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hI.ne, ENNReal.ofReal_ne_top⟩))

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

theorem mul_sq_rpow_half (x y : ℝ≥0∞) : (x ^ (2 : ℝ) * y) ^ (1 / 2 : ℝ) = x * y ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half]

theorem eLpNorm_two_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : Measurable F) : eLpNorm F 2 μ = (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hF.aestronglyMeasurable]
  simp

/-- eq:rows and eq:B2 for any Borel `F` dominated by `∫ |G_u|` with `|G_u| ≤ M S(z₁) 1_{|Y|≤2r}`. -/
theorem pair_L2_generic (hd : 2 ≤ d) : ∃ A : ℝ≥0, ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h r : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    IsRadialCutoff χ → IsPairPath K χ f N R u₀ t P →
    (∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u))) →
    LipschitzWith LR (KR K χ R) → 2 ≤ N → 0 < h → u₀ ≤ t → t - u₀ ≤ h →
    ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 → 0 < r →
    ∀ {G : ℝ → Phase d × Phase d → ℝ≥0∞} {M : ℝ} {S : Phase d → ℝ},
    (∀ zz, ∀ u ∈ Icc u₀ t, G u zz ≤ ENNReal.ofReal M * ENNReal.ofReal (S zz.1) *
      (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1)) →
    ∀ {wt g : Phase d → ℝ} {m : Pos d → ℝ} {Me M1 Pd Cw C₂ : ℝ}, Measurable wt → Measurable g →
    Measurable m → Integrable m → (∀ v, 0 ≤ m v ∧ m v ≤ Me) → ∫ v, m v ≤ M1 →
    (∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v) →
    (∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd) →
    0 ≤ Cw → (∀ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (Cw * wt z)) →
    (∀ z, ENNReal.ofReal (g z) * ENNReal.ofReal (S z) ^ (2 : ℝ) ≤ ENNReal.ofReal (Cw * wt z)) →
    ∫⁻ z, ENNReal.ofReal (S z) ^ (2 : ℝ) ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal C₂ →
    ∀ F : Phase d × Phase d → ℝ, Measurable F →
    (∀ zz, ‖F zz‖ₑ ≤ ∫⁻ u in Icc u₀ t, G u zz) →
    (∀ z, eLpNorm (fun z' => F (z, z')) 2 (volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (S z) * occBnd d r h Cw Me M1 A ^ (1 / 2 : ℝ)) ∧
    (∀ z, eLpNorm (fun z' => F (z', z)) 2 (volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal M * occBnd d r h Cw Me M1 A ^ (1 / 2 : ℝ)) ∧
    eLpNorm F 2 ((volume.withDensity fun z => ENNReal.ofReal (g z)).prod
        (volume.withDensity fun z => ENNReal.ofReal (g z))) ≤
      ENNReal.ofReal M * (ENNReal.ofReal C₂ * occBnd d r h Cw Me M1 A) ^ (1 / 2 : ℝ) := by
  obtain ⟨A₁, A₂, hA⟩ := rows_bound (d := d) (by omega)
  refine ⟨max A₁ A₂, ?_⟩
  intro K χ f N R u₀ t h r L LR P hχ hP hF hKR hN hh hut hth hsmall hr G M S hG wt g m Me M1 Pd
    Cw C₂ hwt hg hm hmi hmM hmI henv hdrift hCw hgw hgS hS2 F hFm hFG
  set μ := volume.withDensity fun z => ENNReal.ofReal (g z) with hμ
  have hR := hA hχ hP hF hKR hN hh hut hth hsmall hr (Fv := fun zz => ‖F zz‖ₑ)
    (M := ENNReal.ofReal M) (S := fun z => ENNReal.ofReal (S z)) ENNReal.ofReal_ne_top
    (fun _ => ENNReal.ofReal_ne_top) hG hFG hwt hg hm hmi hmM hmI henv hdrift hCw
  have h1 := hR.1 hgw
  have h2 := hR.2 hgS
  have hB1 : occBnd d r h Cw Me M1 A₁ ≤ occBnd d r h Cw Me M1 (max A₁ A₂) :=
    occBnd_mono (le_max_left _ _)
  have hB2 : occBnd d r h Cw Me M1 A₂ ≤ occBnd d r h Cw Me M1 (max A₁ A₂) :=
    occBnd_mono (le_max_right _ _)
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · rw [eLpNorm_two_eq (F := fun z' => F (z, z')) (hFm.comp measurable_prodMk_left),
      ← mul_sq_rpow_half]
    refine ENNReal.rpow_le_rpow ((h1 z).trans ?_) (by norm_num)
    exact mul_le_mul' le_rfl hB1
  · rw [eLpNorm_two_eq (F := fun z' => F (z', z)) (hFm.comp measurable_prodMk_right),
      ← mul_sq_rpow_half]
    refine ENNReal.rpow_le_rpow ((h2 z).trans ?_) (by norm_num)
    exact mul_le_mul' le_rfl hB2
  · rw [eLpNorm_two_eq hFm, ← mul_sq_rpow_half]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hBt := occBnd_ne_top hd r h Cw Me M1 (max A₁ A₂)
    calc ∫⁻ zz, ‖F zz‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)
        ≤ ∫⁻ z₁, ∫⁻ z₂, ‖F (z₁, z₂)‖ₑ ^ (2 : ℝ) ∂μ ∂μ := lintegral_prod_le _
      _ ≤ ∫⁻ z₁, (ENNReal.ofReal M ^ (2 : ℝ) * occBnd d r h Cw Me M1 (max A₁ A₂)) *
            ENNReal.ofReal (S z₁) ^ (2 : ℝ) ∂μ := by
          refine lintegral_mono fun z₁ => (h1 z₁).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          calc ENNReal.ofReal M ^ (2 : ℝ) * ENNReal.ofReal (S z₁) ^ (2 : ℝ) *
                occBnd d r h Cw Me M1 A₁
              ≤ ENNReal.ofReal M ^ (2 : ℝ) * ENNReal.ofReal (S z₁) ^ (2 : ℝ) *
                occBnd d r h Cw Me M1 (max A₁ A₂) := mul_le_mul' le_rfl hB1
            _ = _ := by ring
      _ = (ENNReal.ofReal M ^ (2 : ℝ) * occBnd d r h Cw Me M1 (max A₁ A₂)) *
            ∫⁻ z₁, ENNReal.ofReal (S z₁) ^ (2 : ℝ) ∂μ := by
          rw [lintegral_const_mul']
          exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
            ENNReal.ofReal_ne_top) hBt
      _ ≤ (ENNReal.ofReal M ^ (2 : ℝ) * occBnd d r h Cw Me M1 (max A₁ A₂)) *
            ENNReal.ofReal C₂ := mul_le_mul' le_rfl hS2
      _ = _ := by ring

end KineticRiesz.Impl.LaneC.LemPairAux
