import Mathlib
import TerminalFieldCoulomb.Banuelos.EuclideanWeak11
import TerminalFieldCoulomb.Banuelos.MarcinkiewiczClass

/-!
# Strong `(p,p)` bounds for `f ↦ K ⋆ f` on `EuclideanSpace ℝ (Fin n)`, `1 < p < 2`, on `L¹ ∩ L²`

Instantiates `marcinkiewicz_interpolation_class` with the class `P f := Measurable f ∧ f ∈ L¹ ∩ L²`
between weak `(1,1)` (`weak_one_one_euclid`) and weak `(2,2)` (Chebyshev from the `L²` bound).
The constant blows up as `p → 2` (as in `marcinkiewicz_interpolation_class`); uniformity near `p = 2`
is NOT obtained here.
-/

open MeasureTheory Set Metric Convolution ContinuousLinearMap
open scoped ENNReal

namespace TerminalFieldCoulomb.Banuelos
variable {n : ℕ}

/-- `L² * L¹`: the absolute convolution integral is finite a.e. -/
theorem lintegral_conv_enorm_sq_le_euclid {K f : EuclideanSpace ℝ (Fin n) → ℝ} (hK : AEStronglyMeasurable K volume)
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≤ (∫⁻ t, ‖K t‖ₑ ^ 2) * (∫⁻ t, ‖f t‖ₑ) ^ 2 := by
  have hKm : AEMeasurable (fun t => ‖K t‖ₑ) volume := hK.enorm
  have hfm : AEMeasurable (fun t => ‖f t‖ₑ) volume := hf.enorm
  have hfsq : ∀ x : EuclideanSpace ℝ (Fin n), AEMeasurable (fun t => ‖f (x - t)‖ₑ) volume := fun x =>
    hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
  have hh : ∀ w : ℝ≥0∞, (w ^ (1/2:ℝ)) ^ 2 = w := by
    intro w; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n), (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≤
      (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
    intro x
    have h2 : (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≤
        (∫⁻ t, (‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) * ∫⁻ t, (‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2 := by
      have := lintegral_mul_sq_le volume (a := fun t => ‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ))
        (b := fun t => ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) (hKm.mul ((hfsq x).pow_const _)) ((hfsq x).pow_const _)
      refine le_trans (le_of_eq ?_) this
      congr 1
      refine lintegral_congr fun t => ?_
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have h3 : (∫⁻ t, (‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) = ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
      refine lintegral_congr fun t => ?_
      rw [mul_pow, hh]
    have h4 : (∫⁻ t, (‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) = ∫⁻ t, ‖f t‖ₑ := by
      rw [← lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ) x]
      refine lintegral_congr fun t => ?_
      rw [hh]
    rw [h3, h4, mul_comm] at h2
    exact h2
  have hpm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ‖K p.2‖ₑ ^ 2 * ‖f (p.1 - p.2)‖ₑ)
      (volume.prod volume) := by
    have a1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ‖K p.2‖ₑ) (volume.prod volume) :=
      hKm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have a2 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) :=
      hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (a1.pow_const 2).mul a2
  calc ∫⁻ x, (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2
      ≤ ∫⁻ x, (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := lintegral_mono hpt
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ x, ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
        rw [lintegral_const_mul'' _ (by exact hpm.lintegral_prod_right')]
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ∫⁻ x, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
        rw [lintegral_lintegral_swap hpm]
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ∫⁻ x, ‖f x‖ₑ := by
        congr 1
        refine lintegral_congr fun t => ?_
        have hm : AEMeasurable (fun x => ‖f (x - t)‖ₑ) volume :=
          hfm.comp_quasiMeasurePreserving (measurePreserving_sub_right volume t).quasiMeasurePreserving
        rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) t]
    _ = _ := by
        rw [lintegral_mul_const'' _ (hKm.pow_const 2)]; ring

/-- For `K ∈ L²` and `f ∈ L¹`, the integral `∫ K(x-y) f(y) dy` converges absolutely for a.e. `x`. -/
theorem ae_integrable_kernel_mul_euclid {K f : EuclideanSpace ℝ (Fin n) → ℝ} (hK : AEStronglyMeasurable K volume)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) (hf : AEStronglyMeasurable f volume) (hf1 : ∫⁻ t, ‖f t‖ₑ ≠ ∞) :
    ∀ᵐ x, Integrable (fun y => K (x - y) * f y) volume := by
  have h := lintegral_conv_enorm_sq_le_euclid hK hf
  have hlt : ∫⁻ x, (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hK2 (ENNReal.pow_ne_top hf1)) h
  have hmeas : AEMeasurable (fun x => (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2) volume := by
    have : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ‖K p.2‖ₑ * ‖f (p.1 - p.2)‖ₑ)
        (volume.prod volume) := by
      refine (hK.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul ?_
      exact hf.enorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (this.lintegral_prod_right').pow_const 2
  filter_upwards [ae_lt_top' hmeas hlt] with x hx
  have hx' : ∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ < ∞ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at hx; simp at hx
  have h' : ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ < ∞ := by
    rw [← lintegral_sub_left_eq_self (fun y => ‖K (x - y)‖ₑ * ‖f y‖ₑ) x]
    simpa using hx'
  refine ⟨?_, ?_⟩
  · exact (hK.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul hf
  · simpa [HasFiniteIntegral, enorm_mul] using h'

/-- The weak `(1,1)` constant of `weak_one_one_euclid`. -/
noncomputable def weakConst (n : ℕ) (A B : ℝ) : ℝ :=
  4 * A ^ 2 * 10 ^ n + (2 * Real.sqrt n) ^ n * 4 ^ n +
    4 * (B * 2 ^ n * n * (volume : Measure (Fin n → ℝ)).real (ball (0 : Fin n → ℝ) 1))

theorem weakConst_nonneg (n : ℕ) {A B : ℝ} (hB : 0 ≤ B) : 0 ≤ weakConst n A B := by
  unfold weakConst; positivity

/-- **Strong `(p,p)` for `1 < p < 2`** on the class `L¹ ∩ L²` (measurable representatives). -/
theorem strong_p_lt_two_euclid (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℝ} (hKm : Measurable K)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL2 : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g volume → MemLp g 2 volume →
      eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume ≤ ENNReal.ofReal A * eLpNorm g 2 volume)
    (hdiff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X)
    (hgrad : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable f)
    (hf1 : MemLp f 1 volume) (hf2 : MemLp f 2 volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((p * (2 * weakConst n A B / (p - 1) + (2 * A) ^ (2:ℝ) / (2 - p))) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hint : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemLp g 1 volume → Integrable g volume :=
    fun g hg => memLp_one_iff_integrable.1 hg
  refine marcinkiewicz_interpolation_class
    (fun g : EuclideanSpace ℝ (Fin n) → ℝ => Measurable g ∧ MemLp g 1 volume ∧ MemLp g 2 volume)
    ?_ volume volume (fun g => K ⋆[mul ℝ ℝ] g) (weakConst n A B) A p 2 (weakConst_nonneg n hB) hA hp1 hp2
    ?_ ?_ ?_ f ⟨hfm, hf1, hf2⟩ hfm hfp ?_
  · intro g ⟨hgm, hg1, hg2⟩ t ht
    have hm1 : Measurable fun x => if t < |g x| then g x else 0 :=
      Measurable.ite (measurableSet_lt measurable_const hgm.abs) hgm measurable_const
    have hm2 : Measurable fun x => if t < |g x| then 0 else g x :=
      Measurable.ite (measurableSet_lt measurable_const hgm.abs) measurable_const hgm
    have hle1 : ∀ x, ‖(if t < |g x| then g x else 0)‖ ≤ ‖g x‖ := fun x => by
      split_ifs <;> simp
    have hle2 : ∀ x, ‖(if t < |g x| then 0 else g x)‖ ≤ ‖g x‖ := fun x => by
      split_ifs <;> simp
    exact ⟨⟨hm1, hg1.of_le hm1.aestronglyMeasurable (Filter.Eventually.of_forall hle1),
        hg2.of_le hm1.aestronglyMeasurable (Filter.Eventually.of_forall hle1)⟩,
      ⟨hm2, hg1.of_le hm2.aestronglyMeasurable (Filter.Eventually.of_forall hle2),
        hg2.of_le hm2.aestronglyMeasurable (Filter.Eventually.of_forall hle2)⟩⟩
  · intro g g₁ g₂ ⟨hgm, hg1, hg2⟩ ⟨hm1, h11, h12⟩ ⟨hm2, h21, h22⟩ hsum _ _
    have i1 := hint g₁ h11
    have i2 := hint g₂ h21
    filter_upwards [ae_integrable_kernel_mul_euclid hKm.aestronglyMeasurable hK2 i1.1 i1.2.ne,
      ae_integrable_kernel_mul_euclid hKm.aestronglyMeasurable hK2 i2.1 i2.2.ne] with x hx1 hx2
    simp only [conv_eq_integral_euclid]
    have : ∫ y, K (x - y) * g y = (∫ y, K (x - y) * g₁ y) + ∫ y, K (x - y) * g₂ y := by
      rw [← integral_add hx1 hx2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hsum y]; ring
    rw [this]; exact abs_add_le _ _
  · intro g ⟨hgm, hg1, hg2⟩ _ α hα
    exact weak_one_one_euclid hn hKm hK2 hA hB hL2 hdiff hgrad (hint g hg1) hα
  · intro g ⟨hgm, hg1, hg2⟩ hgr α hα
    have hg2' : MemLp g 2 volume := by simpa using hgr
    have hKg : AEStronglyMeasurable (K ⋆[mul ℝ ℝ] g) volume :=
      hKm.aestronglyMeasurable.convolution (mul ℝ ℝ) hgm.aestronglyMeasurable
    refine (meas_gt_abs_le_sq volume hKg hα).trans ?_
    rw [lintegral_sq_eq_eLpNorm_sq hKg]
    have h2 := hL2 g (hint g hg1) hg2
    have e : ∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by simp [ENNReal.rpow_two]
    rw [e, lintegral_sq_eq_eLpNorm_sq hgm.aestronglyMeasurable, Real.rpow_two,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hα]
    calc ((ENNReal.ofReal α)⁻¹) ^ 2 * eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume ^ 2
        ≤ ((ENNReal.ofReal α)⁻¹) ^ 2 * (ENNReal.ofReal A * eLpNorm g 2 volume) ^ 2 := by gcongr
      _ = _ := by
        rw [ENNReal.div_eq_inv_mul]; ring
  · exact (hKm.aestronglyMeasurable.convolution (mul ℝ ℝ) hfm.aestronglyMeasurable).aemeasurable
end TerminalFieldCoulomb.Banuelos
