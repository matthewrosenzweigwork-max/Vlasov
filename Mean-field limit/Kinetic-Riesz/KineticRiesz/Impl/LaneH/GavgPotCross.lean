module

public import KineticRiesz.Impl.LaneH.GavgMeas
public import KineticRiesz.Frozen.Shared.interactionPos

/-! # Lane H checked helpers: lem:gavg chain, node G10 (potential energy), cross terms
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
Source l.7875-7884: for different components the distance differs from `|c_i - c_j|` by `O(ℓ)`, so the
cross interaction equals `g_s(c_i - c_j)` up to a factor `1 + O(ℓ/B)`.
* `riesz_ratio`: `(1+θ)^{-s} g_s(D) ≤ g_s(z) ≤ (1-θ)^{-s} g_s(D)` when `|z - D| ≤ θ|D|`;
* `pair_bounds`: the two-component interaction of unit-mass densities localized near `c_i ≠ c_j`;
* `spatialDensityL_avg`, `interactionPos_avg`: `H₊((1/L) Σ F_j) = L^{-2} Σ_{i,j} I(ρ_i, ρ_j)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

theorem riesz_ratio {s : ℝ} (hs : 0 < s) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {D z : Pos d}
    (hD : D ≠ 0) (hz : ‖z - D‖ ≤ θ * ‖D‖) :
    (1 + θ) ^ (-s) * rieszPotential s D ≤ rieszPotential s z ∧
      rieszPotential s z ≤ (1 - θ) ^ (-s) * rieszPotential s D := by
  have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD
  have h1 : (1 - θ) * ‖D‖ ≤ ‖z‖ := by
    have : ‖D‖ ≤ ‖D - z‖ + ‖z‖ := by
      calc ‖D‖ = ‖(D - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at this; nlinarith
  have h2 : ‖z‖ ≤ (1 + θ) * ‖D‖ := by
    have : ‖z‖ ≤ ‖z - D‖ + ‖D‖ := by
      calc ‖z‖ = ‖(z - D) + D‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  have hp1 : 0 < (1 - θ) * ‖D‖ := mul_pos (by linarith) hDn
  have hzpos : 0 < ‖z‖ := hp1.trans_le h1
  simp only [rieszPotential, hs.ne', ite_false]
  constructor
  · rw [mul_div_assoc', ← Real.mul_rpow (by linarith) hDn.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hzpos h2 (by linarith)) hs.le
  · rw [mul_div_assoc', ← Real.mul_rpow (by linarith) hDn.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hp1 h1 (by linarith)) hs.le

theorem pair_bounds {s : ℝ} (hs : 0 < s) {ρi ρj : Pos d → ℝ≥0∞} (hi : Measurable ρi)
    (hj : Measurable ρj) (hi1 : ∫⁻ x, ρi x = 1) (hj1 : ∫⁻ x, ρj x = 1) {ci cj : Pos d} {r θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hne : ci ≠ cj) (hr : 2 * r ≤ θ * ‖ci - cj‖)
    (hsi : ∀ x, ρi x ≠ 0 → ‖x - ci‖ ≤ r) (hsj : ∀ y, ρj y ≠ 0 → ‖y - cj‖ ≤ r) :
    ENNReal.ofReal ((1 + θ) ^ (-s) * rieszPotential s (ci - cj)) ≤
        ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ρi q.1 * ρj q.2 ∧
      ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ρi q.1 * ρj q.2 ≤
        ENNReal.ofReal ((1 - θ) ^ (-s) * rieszPotential s (ci - cj)) := by
  have hD : ci - cj ≠ 0 := sub_ne_zero.2 hne
  have hpm : Measurable fun q : Pos d × Pos d => ρi q.1 * ρj q.2 :=
    (hi.comp measurable_fst).mul (hj.comp measurable_snd)
  have hprod : ∫⁻ q : Pos d × Pos d, ρi q.1 * ρj q.2 = 1 := by
    rw [show (volume : Measure (Pos d × Pos d)) = (volume : Measure (Pos d)).prod volume from rfl,
      lintegral_prod_mul hi.aemeasurable hj.aemeasurable, hi1, hj1, one_mul]
  have hpt : ∀ q : Pos d × Pos d, ρi q.1 ≠ 0 → ρj q.2 ≠ 0 →
      ‖(q.1 - q.2) - (ci - cj)‖ ≤ θ * ‖ci - cj‖ := fun q h1 h2 => by
    have e : (q.1 - q.2) - (ci - cj) = (q.1 - ci) - (q.2 - cj) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hsi _ h1, hsj _ h2]
  constructor
  · calc ENNReal.ofReal ((1 + θ) ^ (-s) * rieszPotential s (ci - cj))
        = ∫⁻ q : Pos d × Pos d, ENNReal.ofReal ((1 + θ) ^ (-s) * rieszPotential s (ci - cj)) *
            (ρi q.1 * ρj q.2) := by rw [lintegral_const_mul _ hpm, hprod, mul_one]
      _ ≤ _ := by
        refine lintegral_mono fun q => ?_
        rw [mul_assoc]
        by_cases h1 : ρi q.1 = 0
        · simp [h1]
        by_cases h2 : ρj q.2 = 0
        · simp [h2]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal
          (riesz_ratio hs hθ0 hθ1 hD (hpt q h1 h2)).1) le_rfl
  · calc ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ρi q.1 * ρj q.2
        ≤ ∫⁻ q : Pos d × Pos d, ENNReal.ofReal ((1 - θ) ^ (-s) * rieszPotential s (ci - cj)) *
            (ρi q.1 * ρj q.2) := by
          refine lintegral_mono fun q => ?_
          rw [mul_assoc]
          by_cases h1 : ρi q.1 = 0
          · simp [h1]
          by_cases h2 : ρj q.2 = 0
          · simp [h2]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal
            (riesz_ratio hs hθ0 hθ1 hD (hpt q h1 h2)).2) le_rfl
      _ = _ := by rw [lintegral_const_mul _ hpm, hprod, mul_one]

theorem spatialDensityL_avg {L : ℕ} (hL : 1 ≤ L) {F : Fin L → Phase d → ℝ}
    (hFm : ∀ j, Measurable (F j)) (hF0 : ∀ j z, 0 ≤ F j z) (x : Pos d) :
    spatialDensityL (fun z => (1 / (L : ℝ)) * ∑ j, F j z) x =
      (L : ℝ≥0∞)⁻¹ * ∑ j, spatialDensityL (F j) x := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  unfold spatialDensityL
  have e : ∀ v : Pos d, ENNReal.ofReal ((1 / (L : ℝ)) * ∑ j, F j (x, v)) =
      (L : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal (F j (x, v)) := fun v => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun j _ => hF0 j _),
      one_div, ENNReal.ofReal_inv_of_pos hLpos, ENNReal.ofReal_natCast]
  simp_rw [e]
  have hm : ∀ j, Measurable fun v : Pos d => ENNReal.ofReal (F j (x, v)) := fun j =>
    ((hFm j).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm j),
    lintegral_finsetSum _ fun j _ => hm j]

theorem measurable_spatialDensityL' {F : Phase d → ℝ} (hF : Measurable F) :
    Measurable (spatialDensityL F) := by
  unfold spatialDensityL
  exact Measurable.lintegral_prod_right' (f := fun q : Pos d × Pos d => ENNReal.ofReal (F q))
    hF.ennreal_ofReal

theorem interactionPos_avg {s : ℝ} {L : ℕ} (hL : 1 ≤ L) {F : Fin L → Phase d → ℝ}
    (hFm : ∀ j, Measurable (F j)) (hF0 : ∀ j z, 0 ≤ F j z) :
    interactionPos s (fun z => (1 / (L : ℝ)) * ∑ j, F j z) =
      ((L : ℝ≥0∞) ^ 2)⁻¹ * ∑ i, ∑ j, ∫⁻ q : Pos d × Pos d,
        ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * spatialDensityL (F i) q.1 *
          spatialDensityL (F j) q.2 := by
  unfold interactionPos
  simp_rw [spatialDensityL_avg hL hFm hF0]
  have hρm := fun j => measurable_spatialDensityL' (hFm j)
  have hW : Measurable fun q : Pos d × Pos d => ENNReal.ofReal (rieszPotential s (q.1 - q.2)) :=
    ((measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have e : ∀ q : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) *
      ((L : ℝ≥0∞)⁻¹ * ∑ i, spatialDensityL (F i) q.1) *
      ((L : ℝ≥0∞)⁻¹ * ∑ j, spatialDensityL (F j) q.2) =
      ((L : ℝ≥0∞) ^ 2)⁻¹ * ∑ i, ∑ j, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) *
        spatialDensityL (F i) q.1 * spatialDensityL (F j) q.2 := fun q => by
    calc _ = ((L : ℝ≥0∞)⁻¹) ^ 2 * (ENNReal.ofReal (rieszPotential s (q.1 - q.2)) *
          ((∑ i, spatialDensityL (F i) q.1) * (∑ j, spatialDensityL (F j) q.2))) := by ring
      _ = _ := by
        rw [Finset.sum_mul_sum, Finset.mul_sum, ENNReal.inv_pow]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  simp_rw [e]
  rw [lintegral_const_mul _ (f := fun q : Pos d × Pos d => ∑ i, ∑ j,
      ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * spatialDensityL (F i) q.1 *
        spatialDensityL (F j) q.2) (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hW.mul ((hρm i).comp measurable_fst)).mul ((hρm j).comp measurable_snd))]
  congr 1
  rw [lintegral_finsetSum _ (f := fun i (q : Pos d × Pos d) => ∑ j,
      ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * spatialDensityL (F i) q.1 *
        spatialDensityL (F j) q.2) fun i _ => Finset.measurable_sum _ fun j _ =>
      (hW.mul ((hρm i).comp measurable_fst)).mul ((hρm j).comp measurable_snd)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ (f := fun j (q : Pos d × Pos d) =>
      ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * spatialDensityL (F i) q.1 *
        spatialDensityL (F j) q.2) fun j _ =>
      (hW.mul ((hρm i).comp measurable_fst)).mul ((hρm j).comp measurable_snd)]

end KineticRiesz.Impl.LaneH
