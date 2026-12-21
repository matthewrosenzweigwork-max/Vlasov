module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# th:failure, sub-chain (v), node Fv2a: the eq:count potential sum (layer cake)

Source l.6180-6187 (eq:count: `#{l ≠ i : |C_l - C_i| ≤ R} ≤ C₀(N R^d + log N)` for `B ≤ R ≤ R₀`),
l.6206-6212 and l.6389-6396 ("summing eq:count on dyadic annuli"). We sum by the layer-cake formula
`r^{-s} = R₀^{-s} + ∫_r^{R₀} s t^{-s-1} dt` instead of dyadic annuli (same bound up to constants):
if every distance `r_l` lies in `[B, R₀]` and `#{l : r_l ≤ R} ≤ A R^d + b` on `[B, R₀]`, then
`Σ_l r_l^{-s} ≤ d/(d-s) · A · R₀^{d-s} + b · B^{-s}` for `0 < s < d`.
With `A = C₀ N`, `b = C₀ log N` this gives `N⁻¹ Σ_{l ≠ i} |C_i - C_l|^{-s} ≤ C (R₀^{d-s} + log N/(N B^s))`,
which is the source's bound (with `R₀ = 2ε` for the truncated sums of l.6389-6396).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set MeasureTheory

/-- One term of the layer cake: `r^{-s} - R^{-s} = ∫_r^R s t^{-s-1} dt`. -/
theorem rpow_neg_sub_eq_integral {s r R : ℝ} (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R) :
    r ^ (-s) - R ^ (-s) = ∫ t in r..R, s * t ^ (-s - 1) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
  · rw [show -s - 1 + 1 = -s by ring]
    field_simp
    ring
  · rw [Set.uIcc_of_le hrR]
    intro h
    exact absurd h.1 (not_le.mpr hr)

/-- The weight `t ↦ s t^{-s-1}` is continuous on `[B, R]` for `B > 0`. -/
theorem continuousOn_layerWeight {s B R : ℝ} (hB : 0 < B) :
    ContinuousOn (fun t : ℝ => s * t ^ (-s - 1)) (Icc B R) :=
  continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (by
    have : B ≤ x := hx.1
    simp only [id]
    linarith))

/-- The integral of the count majorant against the layer-cake weight. -/
theorem integral_count_weight {d : ℕ} {s A b B R₀ : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    (hBR : B ≤ R₀) :
    ∫ t in B..R₀, (A * t ^ d + b) * (s * t ^ (-s - 1)) =
      A * (s / (d - s)) * (R₀ ^ ((d : ℝ) - s) - B ^ ((d : ℝ) - s)) +
        b * (B ^ (-s) - R₀ ^ (-s)) := by
  have hpos : ∀ t ∈ uIcc B R₀, 0 < t := fun t ht => by
    rw [uIcc_of_le hBR] at ht
    linarith [ht.1]
  have hcongr : EqOn (fun t : ℝ => (A * t ^ d + b) * (s * t ^ (-s - 1)))
      (fun t => A * s * t ^ ((d : ℝ) - s - 1) + b * (s * t ^ (-s - 1))) (uIcc B R₀) := by
    intro t ht
    have ht0 := hpos t ht
    have : t ^ d * t ^ (-s - 1) = t ^ ((d : ℝ) - s - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
      ring_nf
    simp only
    rw [← this]
    ring
  have hc1 : ContinuousOn (fun t : ℝ => t ^ ((d : ℝ) - s - 1)) (uIcc B R₀) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hc2 : ContinuousOn (fun t : ℝ => s * t ^ (-s - 1)) (uIcc B R₀) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne')
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add ((hc1.intervalIntegrable).const_mul _)
      ((hc2.intervalIntegrable).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← rpow_neg_sub_eq_integral hs hB hBR,
    integral_rpow (Or.inr ⟨by linarith, fun h => by
      rw [uIcc_of_le hBR] at h
      linarith [h.1]⟩)]
  have hds : (d : ℝ) - s ≠ 0 := by linarith
  rw [show (d : ℝ) - s - 1 + 1 = (d : ℝ) - s by ring]
  field_simp

/-- **eq:count potential sum (Fv2a).** If all distances `r_l` (`l ∈ T`) lie in `[B, R₀]` and the
counting bound `#{l : r_l ≤ R} ≤ A R^d + b` holds on `[B, R₀]`, then for `0 < s < d`
`Σ_l r_l^{-s} ≤ d/(d-s) · A · R₀^{d-s} + b · B^{-s}`. -/
theorem sum_rpow_neg_le_of_count {ι : Type*} (T : Finset ι) (r : ι → ℝ) {d : ℕ}
    {s A b B R₀ : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B) (hBR : B ≤ R₀) (hA : 0 ≤ A)
    (hr : ∀ l ∈ T, B ≤ r l ∧ r l ≤ R₀)
    (hcount : ∀ R ∈ Icc B R₀, ((T.filter fun l => r l ≤ R).card : ℝ) ≤ A * R ^ d + b) :
    ∑ l ∈ T, r l ^ (-s) ≤ d / (d - s) * A * R₀ ^ ((d : ℝ) - s) + b * B ^ (-s) := by
  set f : ℝ → ℝ := fun t => s * t ^ (-s - 1) with hf_def
  have hfi : IntegrableOn f (Ioc B R₀) :=
    (continuousOn_layerWeight hB).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf0 : ∀ t ∈ Ioc B R₀, 0 ≤ f t := fun t ht =>
    mul_nonneg hs.le (Real.rpow_nonneg (by linarith [ht.1]) _)
  -- layer cake, term by term
  have hterm : ∀ l ∈ T, r l ^ (-s) =
      R₀ ^ (-s) + ∫ t in Ioc B R₀, (Ioc (r l) R₀).indicator f t := by
    intro l hl
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left (hr l hl).1),
      ← intervalIntegral.integral_of_le (hr l hl).2,
      ← rpow_neg_sub_eq_integral hs (by linarith [(hr l hl).1]) (hr l hl).2]
    ring
  have hint : ∀ l ∈ T, Integrable ((Ioc (r l) R₀).indicator f) (volume.restrict (Ioc B R₀)) :=
    fun l _ => hfi.indicator measurableSet_Ioc
  have hsum : ∑ l ∈ T, r l ^ (-s) =
      T.card * R₀ ^ (-s) + ∫ t in Ioc B R₀, ∑ l ∈ T, (Ioc (r l) R₀).indicator f t := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      integral_finsetSum T hint]
  -- pointwise: the integrand is the count times the weight
  have hpt : ∀ t ∈ Ioc B R₀,
      ∑ l ∈ T, (Ioc (r l) R₀).indicator f t ≤ (A * t ^ d + b) * f t := by
    intro t ht
    have hind : ∀ l ∈ T, (Ioc (r l) R₀).indicator f t = if r l < t then f t else 0 := by
      intro l _
      by_cases hlt : r l < t
      · rw [indicator_of_mem (show t ∈ Ioc (r l) R₀ from ⟨hlt, ht.2⟩)]
        simp [hlt]
      · rw [indicator_of_notMem fun h => hlt h.1]
        simp [hlt]
    rw [Finset.sum_congr rfl hind, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    have hcard : ((T.filter fun l => r l < t).card : ℝ) ≤ (T.filter fun l => r l ≤ t).card := by
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right T fun l _ => le_of_lt)
    have := hcount t ⟨ht.1.le, ht.2⟩
    exact mul_le_mul_of_nonneg_right (hcard.trans this) (hf0 t ht)
  have hrhs : IntegrableOn (fun t => (A * t ^ d + b) * f t) (Ioc B R₀) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact ((continuousOn_const.mul (continuousOn_pow d)).add continuousOn_const).mul
      (continuousOn_layerWeight hB)
  have hle : ∫ t in Ioc B R₀, ∑ l ∈ T, (Ioc (r l) R₀).indicator f t ≤
      ∫ t in Ioc B R₀, (A * t ^ d + b) * f t :=
    setIntegral_mono_on (integrable_finsetSum T hint) hrhs measurableSet_Ioc hpt
  have hval : ∫ t in Ioc B R₀, (A * t ^ d + b) * f t =
      A * (s / (d - s)) * (R₀ ^ ((d : ℝ) - s) - B ^ ((d : ℝ) - s)) +
        b * (B ^ (-s) - R₀ ^ (-s)) := by
    rw [← intervalIntegral.integral_of_le hBR, hf_def]
    exact integral_count_weight hs hsd hB hBR
  rw [hval] at hle
  -- total count
  have hcardT : (T.card : ℝ) ≤ A * R₀ ^ d + b := by
    have := hcount R₀ ⟨hBR, le_rfl⟩
    rwa [Finset.filter_true_of_mem fun l hl => (hr l hl).2] at this
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hB hBR
  have hRs : 0 ≤ R₀ ^ (-s) := Real.rpow_nonneg hR₀.le _
  have hpow : R₀ ^ d * R₀ ^ (-s) = R₀ ^ ((d : ℝ) - s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR₀, sub_eq_add_neg]
  have hBds : 0 ≤ A * (s / (d - s)) * B ^ ((d : ℝ) - s) :=
    mul_nonneg (mul_nonneg hA (div_nonneg hs.le (by linarith))) (Real.rpow_nonneg hB.le _)
  have hdiv : (d : ℝ) / (d - s) = 1 + s / (d - s) := by
    field_simp [show (d : ℝ) - s ≠ 0 by linarith]
    ring
  have hc : (T.card : ℝ) * R₀ ^ (-s) ≤ (A * R₀ ^ d + b) * R₀ ^ (-s) :=
    mul_le_mul_of_nonneg_right hcardT hRs
  rw [hsum]
  have e1 : (A * R₀ ^ d + b) * R₀ ^ (-s) = A * R₀ ^ ((d : ℝ) - s) + b * R₀ ^ (-s) := by
    rw [← hpow]; ring
  have e2 : (d : ℝ) / (d - s) * A * R₀ ^ ((d : ℝ) - s) =
      A * R₀ ^ ((d : ℝ) - s) + A * (s / (d - s)) * R₀ ^ ((d : ℝ) - s) := by
    rw [hdiv]; ring
  rw [e2]
  nlinarith [hc, hle, e1, hBds]

end KineticRiesz.Impl.LaneG.Failure
