import Mathlib
import TerminalFieldCoulomb.Banuelos.ConvolutionWeak11
import TerminalFieldCoulomb.Banuelos.Lemma71

open MeasureTheory Set Metric Convolution ContinuousLinearMap
open scoped ENNReal

/-!
# Euclidean transfer and weak type `(1,1)` on `EuclideanSpace ℝ (Fin n)`

Transfer layer (`toLpME`, `PiLp.volume_preserving_toLp`) between the sup carrier `Fin n → ℝ`
(where Whitney/CZ live) and `EuclideanSpace ℝ (Fin n)`: convolution, `L^p` norms, measures commute.
Hörmander's integral condition on the sup carrier is derived from `‖∇K(x)‖ ≤ B ‖x‖^{-(n+1)}` by the
mean value inequality on balls avoiding `0`, with dilation factor `M = √n` (the Euclidean/sup
comparison `‖z‖∞ ≤ ‖z‖₂ ≤ √n ‖z‖∞`) and `radial_tail`.  Main export: `weak_one_one_euclid`.
-/

namespace TerminalFieldCoulomb.Banuelos
variable {n : ℕ}

theorem norm_le_norm_toLp (z : Fin n → ℝ) : ‖z‖ ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) i

theorem norm_toLp_le (w : Fin n → ℝ) :
    ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ ≤ Real.sqrt n * ‖w‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n)).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := norm_le_pi_norm w i
        simp only [WithLp.ofLp_toLp]
        gcongr
    _ = _ := by simp [mul_comm]
  
/-- Mean value bound for a kernel with `‖∇K(X)‖ ≤ B ‖X‖^{-(n+1)}` off the origin. -/
theorem kernel_diff_bound {K : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} (hn : 0 < n) (hB : 0 ≤ B)
    (hdiff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X)
    (hgrad : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z w : Fin n → ℝ} (hz : Real.sqrt n * ℓ ≤ ‖z‖) (hw : ‖w‖ ≤ ℓ / 2) :
    ‖K (WithLp.toLp 2 (z - w)) - K (WithLp.toLp 2 z)‖ ≤
      B * 2 ^ n * (Real.sqrt n * ℓ) * (‖z‖ ^ (n + 1))⁻¹ := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  set Z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z with hZ
  set W : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w with hW
  have hZn : ‖z‖ ≤ ‖Z‖ := norm_le_norm_toLp z
  have hWn : ‖W‖ ≤ Real.sqrt n * ℓ / 2 := by
    refine (norm_toLp_le w).trans ?_
    calc Real.sqrt n * ‖w‖ ≤ Real.sqrt n * (ℓ / 2) := by gcongr
      _ = _ := by ring
  have hsub : (WithLp.toLp 2 (z - w) : EuclideanSpace ℝ (Fin n)) = Z - W := by simp [hZ, hW]
  rw [hsub]
  set r := ‖z‖ / 2 with hr
  have hmem : ∀ Y ∈ closedBall Z r, ‖z‖ / 2 ≤ ‖Y‖ := by
    intro Y hY
    rw [mem_closedBall, dist_eq_norm] at hY
    have := norm_sub_norm_le Z Y
    rw [norm_sub_rev] at this
    linarith
  have hCB : ∀ Y ∈ closedBall Z r, ‖fderiv ℝ K Y‖ ≤ B * 2 ^ (n + 1) * (‖z‖ ^ (n + 1))⁻¹ := by
    intro Y hY
    have h1 := hmem Y hY
    have hY0 : Y ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    refine (hgrad Y hY0).trans ?_
    have : (‖Y‖ ^ (n + 1))⁻¹ ≤ 2 ^ (n + 1) * (‖z‖ ^ (n + 1))⁻¹ := by
      have hp : (0:ℝ) < (‖z‖ / 2) ^ (n + 1) := by positivity
      calc (‖Y‖ ^ (n + 1))⁻¹ ≤ ((‖z‖ / 2) ^ (n + 1))⁻¹ := by
            apply inv_anti₀ hp; gcongr
        _ = _ := by rw [div_pow, inv_div]; field_simp
    calc B * (‖Y‖ ^ (n + 1))⁻¹ ≤ B * (2 ^ (n + 1) * (‖z‖ ^ (n + 1))⁻¹) := by gcongr
      _ = _ := by ring
  have hdiffCB : ∀ Y ∈ closedBall Z r, DifferentiableAt ℝ K Y := by
    intro Y hY
    have h1 := hmem Y hY
    refine hdiff Y fun h => ?_
    rw [h, norm_zero] at h1; linarith
  have hZW : Z - W ∈ closedBall Z r := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    refine hWn.trans ?_
    linarith
  have := (convex_closedBall Z r).norm_image_sub_le_of_norm_fderiv_le hdiffCB hCB
    (mem_closedBall_self (by positivity)) hZW
  have hC : 0 ≤ B * 2 ^ (n + 1) * (‖z‖ ^ (n + 1))⁻¹ := by positivity
  have hnorm : ‖Z - W - Z‖ = ‖W‖ := by rw [sub_sub_cancel_left, norm_neg]
  rw [hnorm] at this
  refine this.trans ?_
  calc B * 2 ^ (n + 1) * (‖z‖ ^ (n + 1))⁻¹ * ‖W‖ ≤
      B * 2 ^ (n + 1) * (‖z‖ ^ (n + 1))⁻¹ * (Real.sqrt n * ℓ / 2) := mul_le_mul_of_nonneg_left hWn hC
    _ = _ := by ring

/-- Hörmander integral condition on the sup carrier from the gradient bound. -/
theorem hormander_of_grad {K : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} (hn : 0 < n) (hB : 0 ≤ B)
    (hdiff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X)
    (hgrad : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {w : Fin n → ℝ} (hw : ‖w‖ ≤ ℓ / 2) :
    ∫⁻ z in {z : Fin n → ℝ | Real.sqrt n * ℓ ≤ ‖z‖},
        ‖K (WithLp.toLp 2 (z - w)) - K (WithLp.toLp 2 z)‖ₑ ≤
      ENNReal.ofReal (B * 2 ^ n * n * (volume : Measure (Fin n → ℝ)).real (ball (0 : Fin n → ℝ) 1)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hr : 0 < Real.sqrt n * ℓ := by positivity
  have hset : MeasurableSet {z : Fin n → ℝ | Real.sqrt n * ℓ ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  have htail := radial_tail (volume : Measure (Fin n → ℝ)) (Real.sqrt n * ℓ) hr
  rw [Module.finrank_fin_fun] at htail
  have hc : 0 ≤ B * 2 ^ n * (Real.sqrt n * ℓ) := by positivity
  calc ∫⁻ z in {z : Fin n → ℝ | Real.sqrt n * ℓ ≤ ‖z‖},
        ‖K (WithLp.toLp 2 (z - w)) - K (WithLp.toLp 2 z)‖ₑ
      ≤ ∫⁻ z in {z : Fin n → ℝ | Real.sqrt n * ℓ ≤ ‖z‖},
          ENNReal.ofReal (B * 2 ^ n * (Real.sqrt n * ℓ)) *
            ENNReal.ofReal ((‖z‖ ^ (n + 1))⁻¹) := by
        refine setLIntegral_mono' hset fun z hz => ?_
        rw [← ENNReal.ofReal_mul hc, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (kernel_diff_bound hn hB hdiff hgrad hℓ hz hw)
    _ = ENNReal.ofReal (B * 2 ^ n * (Real.sqrt n * ℓ)) *
          ∫⁻ z in {z : Fin n → ℝ | Real.sqrt n * ℓ ≤ ‖z‖}, ENNReal.ofReal ((‖z‖ ^ (n + 1))⁻¹) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B * 2 ^ n * (Real.sqrt n * ℓ)) *
          ENNReal.ofReal ((n : ℝ) * (volume : Measure (Fin n → ℝ)).real (ball (0 : Fin n → ℝ) 1) /
            (Real.sqrt n * ℓ)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        field_simp

/-- The linear isometry-coordinate map `(Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toLpME : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph.toMeasurableEquiv

theorem toLpME_apply (x : Fin n → ℝ) : toLpME x = WithLp.toLp 2 x := rfl

theorem toLpME_mp : MeasurePreserving (toLpME (n := n)) volume volume :=
  PiLp.volume_preserving_toLp (Fin n)

theorem conv_eq_integral_euclid (K f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (K ⋆[mul ℝ ℝ] f) x = ∫ y, K (x - y) * f y := by
  rw [convolution_def]
  simp only [mul_apply']
  rw [← integral_sub_left_eq_self (fun y => K (x - y) * f y) volume x]
  simp

/-- Convolution commutes with the coordinate transfer. -/
theorem conv_toLp (K g : EuclideanSpace ℝ (Fin n) → ℝ) (x : Fin n → ℝ) :
    ((fun z => K (WithLp.toLp 2 z)) ⋆[mul ℝ ℝ] (fun z => g (WithLp.toLp 2 z))) x =
      (K ⋆[mul ℝ ℝ] g) (WithLp.toLp 2 x) := by
  rw [conv_eq_integral, conv_eq_integral_euclid]
  have := toLpME_mp.integral_comp' (f := toLpME (n := n))
    (fun Y => K (WithLp.toLp 2 x - Y) * g Y)
  simp only [toLpME_apply, WithLp.toLp_sub] at this ⊢
  exact this

theorem lintegral_comp_toLp (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ z : Fin n → ℝ, u (WithLp.toLp 2 z) = ∫⁻ X, u X :=
  toLpME_mp.lintegral_comp_emb toLpME.measurableEmbedding u

theorem measure_preimage_toLp (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((fun z : Fin n → ℝ => (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))) ⁻¹' S) = volume S :=
  toLpME_mp.measure_preimage_equiv S

/-- **Weak type `(1,1)` on `EuclideanSpace ℝ (Fin n)`** for kernels with `K ∈ L²`, an `L²` operator
bound for `g ∈ L¹ ∩ L²`, and `‖∇K(x)‖ ≤ B ‖x‖^{-(n+1)}` off the origin. -/
theorem weak_one_one_euclid (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℝ} (hKm : Measurable K)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL2 : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g volume → MemLp g 2 volume →
      eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume ≤ ENNReal.ofReal A * eLpNorm g 2 volume)
    (hdiff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X)
    (hgrad : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf1 : Integrable f volume) {α : ℝ} (hα : 0 < α) :
    volume {X | α < |(K ⋆[mul ℝ ℝ] f) X|} ≤
      ENNReal.ofReal ((4 * A ^ 2 * 10 ^ n + (2 * Real.sqrt n) ^ n * 4 ^ n +
          4 * (B * 2 ^ n * n * (volume : Measure (Fin n → ℝ)).real (ball (0 : Fin n → ℝ) 1))) / α) *
        ∫⁻ X, ‖f X‖ₑ := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hH0 : 0 ≤ B * 2 ^ n * n * (volume : Measure (Fin n → ℝ)).real (ball (0 : Fin n → ℝ) 1) := by
    positivity
  have hKm' : Measurable fun z : Fin n → ℝ => K (WithLp.toLp 2 z) :=
    hKm.comp (PiLp.continuous_toLp 2 _).measurable
  have hf1' : Integrable (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) volume :=
    (toLpME_mp.integrable_comp_emb toLpME.measurableEmbedding).2 hf1
  have h := weak_one_one_of_hormander (n := n) hn (M := Real.sqrt n) hsn
    (K := fun z => K (WithLp.toLp 2 z)) hKm' (by
      have := lintegral_comp_toLp (fun X => ‖K X‖ₑ ^ 2)
      simp only at this; rw [this]; exact hK2) hA hH0 (by
      intro g' hg1 hg2
      set g : EuclideanSpace ℝ (Fin n) → ℝ := fun X => g' (WithLp.ofLp X) with hgdef
      have hgg : (fun z : Fin n → ℝ => g (WithLp.toLp 2 z)) = g' := by
        funext z; simp [hgdef]
      have hg1' : Integrable (fun z : Fin n → ℝ => g (WithLp.toLp 2 z)) volume := by rw [hgg]; exact hg1
      have hgI : Integrable g volume := (toLpME_mp.integrable_comp_emb toLpME.measurableEmbedding).1 hg1'
      have hgm : AEStronglyMeasurable g volume := hgI.1
      have e1 : eLpNorm g' 2 volume = eLpNorm g 2 volume := by
        rw [← hgg]; exact eLpNorm_comp_measurePreserving (f := fun z : Fin n → ℝ => WithLp.toLp 2 z) hgm
          toLpME_mp
      have hKg : AEStronglyMeasurable (K ⋆[mul ℝ ℝ] g) volume :=
        hKm.aestronglyMeasurable.convolution (mul ℝ ℝ) hgm
      have e2 : eLpNorm ((fun z => K (WithLp.toLp 2 z)) ⋆[mul ℝ ℝ] g') 2 volume =
          eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume := by
        rw [← hgg]
        have : ((fun z => K (WithLp.toLp 2 z)) ⋆[mul ℝ ℝ] fun z => g (WithLp.toLp 2 z)) =
            (K ⋆[mul ℝ ℝ] g) ∘ fun z : Fin n → ℝ => (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) := by
          funext x; exact conv_toLp K g x
        rw [this]
        exact eLpNorm_comp_measurePreserving (f := fun z : Fin n → ℝ => WithLp.toLp 2 z) hKg toLpME_mp
      have hgL : MemLp g 2 volume := by rw [memLp_iff, ← e1]; exact hg2
      rw [e1, e2]; exact hL2 g hgI hgL)
    (fun ℓ hℓ w hw => hormander_of_grad hn hB hdiff hgrad hℓ hw) hf1' hα
  have e3 : {x : Fin n → ℝ | α < |((fun z => K (WithLp.toLp 2 z)) ⋆[mul ℝ ℝ]
      fun z => f (WithLp.toLp 2 z)) x|} =
      (fun z : Fin n → ℝ => (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))) ⁻¹'
        {X | α < |(K ⋆[mul ℝ ℝ] f) X|} := by
    ext x; simp only [mem_setOf_eq, mem_preimage, conv_toLp]
  rw [e3, measure_preimage_toLp, lintegral_comp_toLp (fun X => ‖f X‖ₑ)] at h
  exact h
end TerminalFieldCoulomb.Banuelos
