module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertMom
public import KineticRiesz.Impl.LaneC.PropGradientHilbertPt

/-!
# prop:gradient G2 (d), part 6: the fourth moment for operator-valued fields (source l.2451-2453)

`Pos d →L[ℝ] Pos d` is not an inner-product space, so `weighted_sum_sq_sq` is applied column by
column: `‖D‖ ≤ Σ_i ‖D e_i‖` (`opNorm_le_sum_cols`), each column `y ↦ G(z,y) e_i` is centered,
bounded, and has the same `L²(ω)` bound.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

theorem opNorm_le_sum_cols (D : Pos d →L[ℝ] Pos d) :
    ‖D‖ ≤ ∑ i : Fin d, ‖D (EuclideanSpace.single i (1 : ℝ))‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  calc ‖D v‖ = ‖∑ i : Fin d, v i • D (EuclideanSpace.single i (1 : ℝ))‖ := by
        conv_lhs => rw [hv]
        rw [map_sum]
        simp only [map_smul]
    _ ≤ ∑ i : Fin d, ‖v i • D (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖v‖ * ‖D (EuclideanSpace.single i (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem col_norm_le (D : Pos d →L[ℝ] Pos d) (i : Fin d) :
    ‖D (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖D‖ := by
  have h := D.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  rwa [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i, mul_one] at h

theorem enn_sq_sum_le_card {ι : Type*} (S : Finset ι) (X : ι → ℝ≥0∞) :
    (∑ i ∈ S, X i) ^ 2 ≤ (S.card : ℝ≥0∞) * ∑ i ∈ S, X i ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have h := enn_sq_sum_le S X (fun _ => 1) (fun _ _ => one_pos)
  simpa [div_one] using h

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- Abstract aggregation over `d` columns. -/
theorem cols_agg (μP : Measure (Fin N → X)) (ν : Measure X) [SFinite ν] {ω : X → ℝ≥0∞}
    (hω : Measurable ω) {W : (Fin N → X) → X → ℝ≥0∞} {Y : Fin d → (Fin N → X) → X → ℝ≥0∞}
    (hY : ∀ i, Measurable (Function.uncurry (Y i))) (hpt : ∀ Z z, W Z z ≤ ∑ i : Fin d, Y i Z z) :
    ∫⁻ Z, (∫⁻ z, W Z z ^ 2 * ω z ∂ν) ^ 2 ∂μP ≤
      (d : ℝ≥0∞) ^ 3 * ∑ i : Fin d, ∫⁻ Z, (∫⁻ z, Y i Z z ^ 2 * ω z ∂ν) ^ 2 ∂μP := by
  have hcard : ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) = (d : ℝ≥0∞) := by simp
  have hjm : ∀ i, Measurable (Function.uncurry fun Z z => Y i Z z ^ 2 * ω z) := fun i =>
    ((hY i).pow_const 2).mul (hω.comp measurable_snd)
  have hWm : ∀ i, Measurable fun Z => ∫⁻ z, Y i Z z ^ 2 * ω z ∂ν := fun i =>
    (hjm i).lintegral_prod_right'
  have hin : ∀ Z, ∫⁻ z, W Z z ^ 2 * ω z ∂ν ≤
      (d : ℝ≥0∞) * ∑ i : Fin d, ∫⁻ z, Y i Z z ^ 2 * ω z ∂ν := fun Z => by
    have hmi : ∀ i, Measurable fun z => Y i Z z ^ 2 * ω z := fun i =>
      (hjm i).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_finsetSum _ fun i _ => hmi i,
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i)]
    refine lintegral_mono fun z => ?_
    calc W Z z ^ 2 * ω z ≤ (∑ i : Fin d, Y i Z z) ^ 2 * ω z :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hpt Z z) 2) le_rfl
      _ ≤ ((d : ℝ≥0∞) * ∑ i : Fin d, Y i Z z ^ 2) * ω z := by
          refine mul_le_mul' ?_ le_rfl
          have := enn_sq_sum_le_card (Finset.univ : Finset (Fin d)) fun i => Y i Z z
          rwa [hcard] at this
      _ = _ := by rw [mul_assoc, Finset.sum_mul]
  have hout : ∀ Z, (∫⁻ z, W Z z ^ 2 * ω z ∂ν) ^ 2 ≤
      (d : ℝ≥0∞) ^ 3 * ∑ i : Fin d, (∫⁻ z, Y i Z z ^ 2 * ω z ∂ν) ^ 2 := fun Z => by
    calc _ ≤ ((d : ℝ≥0∞) * ∑ i : Fin d, ∫⁻ z, Y i Z z ^ 2 * ω z ∂ν) ^ 2 :=
          pow_le_pow_left₀ zero_le (hin Z) 2
      _ = (d : ℝ≥0∞) ^ 2 * (∑ i : Fin d, ∫⁻ z, Y i Z z ^ 2 * ω z ∂ν) ^ 2 := by rw [mul_pow]
      _ ≤ (d : ℝ≥0∞) ^ 2 * ((d : ℝ≥0∞) * ∑ i : Fin d, (∫⁻ z, Y i Z z ^ 2 * ω z ∂ν) ^ 2) := by
          refine mul_le_mul' le_rfl ?_
          have := enn_sq_sum_le_card (Finset.univ : Finset (Fin d)) fun i => ∫⁻ z, Y i Z z ^ 2 * ω z ∂ν
          rwa [hcard] at this
      _ = _ := by ring
  calc _ ≤ ∫⁻ Z, (d : ℝ≥0∞) ^ 3 * ∑ i : Fin d, (∫⁻ z, Y i Z z ^ 2 * ω z ∂ν) ^ 2 ∂μP :=
        lintegral_mono hout
    _ = _ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hWm i).pow_const 2),
          lintegral_finsetSum _ fun i _ => (hWm i).pow_const 2]

theorem cols_sum_sq_sq (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure X) [SFinite ν] {ω : X → ℝ}
    (hω0 : ∀ z, 0 ≤ ω z) (hωm : Measurable ω) (hωi : Integrable ω ν)
    {G : X → X → (Pos d →L[ℝ] Pos d)} (hGm : StronglyMeasurable (Function.uncurry G)) {b : ℝ}
    (hGb : ∀ z y, ‖G z y‖ ≤ b) (hG0 : ∀ z, ∫ y, G z y ∂μ = 0) {V : ℝ}
    (hV : ∀ y, ∫ z, ω z * ‖G z y‖ ^ 2 ∂ν ≤ V) (I : Finset (Fin N)) :
    ∫⁻ Z, (∫⁻ z, ‖∑ k ∈ I, G z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (ω z) ∂ν) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal ((d : ℝ) ^ 4 * (6 * (I.card : ℝ) ^ 2 * V ^ 2)) := by
  have hFm : ∀ i : Fin d, StronglyMeasurable (Function.uncurry fun z y =>
      G z y (EuclideanSpace.single i (1 : ℝ))) := fun i =>
    (ContinuousLinearMap.apply ℝ (Pos d) (EuclideanSpace.single i (1 : ℝ))).continuous.comp_stronglyMeasurable hGm
  have hGi : ∀ z, Integrable (fun y => G z y) μ := fun z =>
    Integrable.of_bound (sm_snd_slice hGm z).aestronglyMeasurable b
      (Filter.Eventually.of_forall fun y => hGb z y)
  have hW : ∀ i : Fin d, ∫⁻ Z, (∫⁻ z, ‖∑ k ∈ I, G z (Z k) (EuclideanSpace.single i (1 : ℝ))‖ₑ ^ 2 *
      ENNReal.ofReal (ω z) ∂ν) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (6 * (I.card : ℝ) ^ 2 * V ^ 2) := fun i => by
    refine weighted_sum_sq_sq μ ν hω0 hωm hωi (hFm i) (b := b) (fun z y => (col_norm_le _ i).trans (hGb z y))
      (fun z => ?_) (fun y => ?_) I
    · rw [← ContinuousLinearMap.integral_apply (hGi z), hG0 z]; rfl
    · have hbig : Integrable (fun z => ω z * ‖G z y‖ ^ 2) ν := by
        refine (hωi.mul_const (b ^ 2)).mono'
          (hωm.aestronglyMeasurable.mul ((sm_fst_slice hGm y).norm.pow 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hω0 z) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hGb z y) 2) (hω0 z)
      refine le_trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun z => mul_nonneg (hω0 z) (sq_nonneg _)) hbig
        (Filter.Eventually.of_forall fun z => ?_)) (hV y)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (col_norm_le _ i) 2) (hω0 z)
  have hY : ∀ i : Fin d, Measurable (Function.uncurry fun (Z : Fin N → X) (z : X) =>
      ‖∑ k ∈ I, G z (Z k) (EuclideanSpace.single i (1 : ℝ))‖ₑ) := fun i => by
    have hk : ∀ k : Fin N, StronglyMeasurable fun p : (Fin N → X) × X =>
        G p.2 (p.1 k) (EuclideanSpace.single i (1 : ℝ)) := fun k =>
      (hFm i).comp_measurable (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
    exact (Finset.stronglyMeasurable_fun_sum I fun k _ => hk k).measurable.enorm
  have hpt : ∀ (Z : Fin N → X) z, ‖∑ k ∈ I, G z (Z k)‖ₑ ≤
      ∑ i : Fin d, ‖∑ k ∈ I, G z (Z k) (EuclideanSpace.single i (1 : ℝ))‖ₑ := fun Z z => by
    have h := opNorm_le_sum_cols (∑ k ∈ I, G z (Z k))
    simp only [FunLike.coe_sum, Finset.sum_apply] at h
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
    exact ENNReal.ofReal_le_ofReal h
  refine (cols_agg (Measure.pi fun _ : Fin N => μ) ν (ENNReal.measurable_ofReal.comp hωm) hY hpt).trans ?_
  calc (d : ℝ≥0∞) ^ 3 * ∑ i : Fin d, _ ≤ (d : ℝ≥0∞) ^ 3 * ∑ i : Fin d, ENNReal.ofReal (6 * (I.card : ℝ) ^ 2 * V ^ 2) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hW i)
    _ = ENNReal.ofReal ((d : ℝ) ^ 4 * (6 * (I.card : ℝ) ^ 2 * V ^ 2)) := by
        have e : ENNReal.ofReal ((d : ℝ) ^ 4 * (6 * (I.card : ℝ) ^ 2 * V ^ 2)) =
            (d : ℝ≥0∞) ^ 4 * ENNReal.ofReal (6 * (I.card : ℝ) ^ 2 * V ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]
        ring

end KineticRiesz.Impl.LaneC.PropGradientAux
