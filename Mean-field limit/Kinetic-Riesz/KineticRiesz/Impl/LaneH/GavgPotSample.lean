module

public import KineticRiesz.Impl.LaneH.GavgPotCross

/-! # Lane H checked helpers: lem:gavg chain, node G10 (potential energy), one sample
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
`ipos_sample`: for `g = (1/L) Σ F_j` with unit-mass components localized within `r` of `8B`-separated
centers (`2r ≤ θ 8B`) and self-convolutions `≤ Lσ`,
`|H₊(g) - L^{-2} Σ_{i≠j} g_s(c_i - c_j)| ≤ γ(θ) U + σ` (l.7875-7903). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- The cross-term distortion factor `γ(θ) = ((1-θ)^{-s} - 1) + (1 - (1+θ)^{-s})`. -/
@[expose] noncomputable def gammaS (s θ : ℝ) : ℝ := ((1 - θ) ^ (-s) - 1) + (1 - (1 + θ) ^ (-s))

theorem lintegral_spatialDensityL {F : Phase d → ℝ} (hFm : Measurable F) :
    ∫⁻ x, spatialDensityL F x = ∫⁻ z, ENNReal.ofReal (F z) := by
  unfold spatialDensityL
  rw [show (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume from rfl,
    lintegral_prod _ hFm.ennreal_ofReal.aemeasurable]

theorem spatialDensityL_eq_zero {F : Phase d → ℝ} {x : Pos d} (h : ∀ v, F (x, v) = 0) :
    spatialDensityL F x = 0 := by
  unfold spatialDensityL; simp [h]

theorem self_pair_le {s : ℝ} {ρ : Pos d → ℝ≥0∞} (hρm : Measurable ρ) (h1 : ∫⁻ x, ρ x = 1)
    {K : ℝ≥0∞} (hK : ∀ x, ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * ρ y ≤ K) :
    ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ρ q.1 * ρ q.2 ≤ K := by
  have hm : Measurable fun q : Pos d × Pos d =>
      ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ρ q.1 * ρ q.2 :=
    ((measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
      (hρm.comp measurable_fst) |>.mul (hρm.comp measurable_snd)
  rw [show (volume : Measure (Pos d × Pos d)) = (volume : Measure (Pos d)).prod volume from rfl,
    lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * ρ x * ρ y
      = ∫⁻ x, ρ x * ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * ρ y := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul (ρ x) (f := fun y => ENNReal.ofReal (rieszPotential s (x - y)) * ρ y)
          (((measurable_rieszPotential s).comp
            (measurable_const.sub measurable_id)).ennreal_ofReal.mul hρm)]
        refine lintegral_congr fun y => ?_; ring
    _ ≤ ∫⁻ x, ρ x * K := lintegral_mono fun x => mul_le_mul' le_rfl (hK x)
    _ = K := by rw [lintegral_mul_const _ hρm, h1, one_mul]

theorem ipos_sample (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {L : ℕ} (hL : 1 ≤ L)
    {F : Fin L → Phase d → ℝ} (hFm : ∀ j, Measurable (F j)) (hF0 : ∀ j z, 0 ≤ F j z)
    (hF1 : ∀ j, ∫⁻ z, ENNReal.ofReal (F j z) = 1) {c : Fin L → Pos d} {r θ B : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hsep : ∀ i j, i ≠ j → 8 * B < ‖c i - c j‖) (hB : 0 ≤ B)
    (hr : 2 * r ≤ θ * (8 * B)) (hloc : ∀ j z, F j z ≠ 0 → ‖z.1 - c j‖ ≤ r) {σ : ℝ} (hσ : 0 ≤ σ)
    (hself : ∀ j x, ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * spatialDensityL (F j) y ≤
      ENNReal.ofReal (L * σ)) :
    |(interactionPos s (fun z => (1 / (L : ℝ)) * ∑ j, F j z)).toReal -
        ((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
          rieszPotential s (c q.1 - c q.2)| ≤
      gammaS s θ * (((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
          rieszPotential s (c q.1 - c q.2)) + σ := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set ρ : Fin L → Pos d → ℝ≥0∞ := fun j => spatialDensityL (F j)
  have hρm : ∀ j, Measurable (ρ j) := fun j => measurable_spatialDensityL' (hFm j)
  have hρ1 : ∀ j, ∫⁻ x, ρ j x = 1 := fun j => by
    simp only [ρ]; rw [lintegral_spatialDensityL (hFm j), hF1 j]
  have hρloc : ∀ j x, ρ j x ≠ 0 → ‖x - c j‖ ≤ r := fun j x hx => by
    by_contra hc
    exact hx (spatialDensityL_eq_zero fun v => by
      by_contra hv; exact hc (hloc j (x, v) hv))
  set I : Fin L → Fin L → ℝ≥0∞ := fun i j => ∫⁻ q : Pos d × Pos d,
    ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ρ i q.1 * ρ j q.2
  have hWnn : ∀ z : Pos d, 0 ≤ rieszPotential s z := fun z => by
    simp only [rieszPotential, hs.ne', ite_false]; positivity
  have hcross : ∀ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
      ENNReal.ofReal ((1 + θ) ^ (-s) * rieszPotential s (c q.1 - c q.2)) ≤ I q.1 q.2 ∧
      I q.1 q.2 ≤ ENNReal.ofReal ((1 - θ) ^ (-s) * rieszPotential s (c q.1 - c q.2)) := by
    intro q hq
    have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.1 hq).2.2
    have hs8 := hsep q.1 q.2 hne
    have hcne : c q.1 ≠ c q.2 := by
      intro h; rw [h, sub_self, norm_zero] at hs8; linarith
    exact pair_bounds hs (hρm _) (hρm _) (hρ1 _) (hρ1 _) hθ0 hθ1 hcne
      (hr.trans (mul_le_mul_of_nonneg_left hs8.le hθ0)) (hρloc _) (hρloc _)
  have hdiag : ∀ j, I j j ≤ ENNReal.ofReal (L * σ) := fun j =>
    self_pair_le (hρm j) (hρ1 j) (hself j)
  have hsplit : ∑ i, ∑ j, I i j = ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, I q.1 q.2 +
      ∑ q ∈ (Finset.univ : Finset (Fin L)).diag, I q.1 q.2 := by
    rw [← Finset.sum_product' (f := I), ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), add_comm]
  set S := ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, rieszPotential s (c q.1 - c q.2)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ => hWnn _
  have hlowE : ENNReal.ofReal ((1 + θ) ^ (-s) * S) ≤
      ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, I q.1 q.2 := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun q _ =>
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (hWnn _)]
    exact Finset.sum_le_sum fun q hq => (hcross q hq).1
  have hupE : ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, I q.1 q.2 ≤
      ENNReal.ofReal ((1 - θ) ^ (-s) * S) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun q _ =>
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (hWnn _)]
    exact Finset.sum_le_sum fun q hq => (hcross q hq).2
  have hdiagE : ∑ q ∈ (Finset.univ : Finset (Fin L)).diag, I q.1 q.2 ≤
      ENNReal.ofReal ((L : ℝ) * (L * σ)) := by
    calc ∑ q ∈ (Finset.univ : Finset (Fin L)).diag, I q.1 q.2
        ≤ ∑ q ∈ (Finset.univ : Finset (Fin L)).diag, ENNReal.ofReal (L * σ) :=
          Finset.sum_le_sum fun q hq => by
            have := (Finset.mem_diag.1 hq).2
            rw [← this]; exact hdiag q.1
      _ = _ := by
          rw [Finset.sum_const, Finset.diag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hLc : ((L : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hip : interactionPos s (fun z => (1 / (L : ℝ)) * ∑ j, F j z) =
      ((L : ℝ≥0∞) ^ 2)⁻¹ * ∑ i, ∑ j, I i j := interactionPos_avg hL hFm hF0
  have hup : interactionPos s (fun z => (1 / (L : ℝ)) * ∑ j, F j z) ≤
      ENNReal.ofReal ((1 - θ) ^ (-s) * (((L : ℝ) ^ 2)⁻¹ * S) + σ) := by
    rw [hip, hsplit, hLc]
    calc ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * (∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
          I q.1 q.2 + ∑ q ∈ (Finset.univ : Finset (Fin L)).diag, I q.1 q.2)
        ≤ ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * (ENNReal.ofReal ((1 - θ) ^ (-s) * S) +
            ENNReal.ofReal ((L : ℝ) * (L * σ))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (by linarith) _) hS0)
          (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  have hlow : ENNReal.ofReal ((1 + θ) ^ (-s) * (((L : ℝ) ^ 2)⁻¹ * S)) ≤
      interactionPos s (fun z => (1 / (L : ℝ)) * ∑ j, F j z) := by
    rw [hip, hsplit, hLc]
    calc ENNReal.ofReal ((1 + θ) ^ (-s) * (((L : ℝ) ^ 2)⁻¹ * S))
        = ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * ENNReal.ofReal ((1 + θ) ^ (-s) * S) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ ≤ _ := by gcongr; exact hlowE.trans le_self_add
  have hfin : interactionPos s (fun z => (1 / (L : ℝ)) * ∑ j, F j z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have h1 := ENNReal.toReal_le_of_le_ofReal (by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 1 - θ by linarith) (-s)
    positivity) hup
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlow
  have hU0 : 0 ≤ ((L : ℝ) ^ 2)⁻¹ * S := by positivity
  have a1 : (1 + θ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have a2 : 1 ≤ (1 - θ) ^ (-s) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  have b1 := mul_le_mul_of_nonneg_right a1 hU0
  have b2 := mul_le_mul_of_nonneg_right a2 hU0
  rw [abs_le]
  simp only [gammaS]
  constructor <;> nlinarith

end KineticRiesz.Impl.LaneH
