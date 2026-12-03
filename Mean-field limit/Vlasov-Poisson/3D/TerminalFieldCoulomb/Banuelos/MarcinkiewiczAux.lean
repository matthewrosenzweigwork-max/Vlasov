import Mathlib

/-!
# Auxiliary layer-cake integrals for Marcinkiewicz interpolation (`b_marcinkiewicz_interp`)

Pure real-variable lemmas used by `Banuelos.Marcinkiewicz`: for measurable `g ≥ 0`,
`∫_0^∞ t^{a-1} ∫ g·1_{t<g} = (1/a) ∫ g^{a+1}` (`lowTail`) and
`∫_0^∞ t^{-b-1} ∫ g^{p+b}·1_{g≤t} = (1/b) ∫ g^p` (`highTail`).
-/

namespace TerminalFieldCoulomb.Banuelos

open MeasureTheory Set Filter
open scoped ENNReal

theorem calcA (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    ∫⁻ t in Ioo 0 s, ENNReal.ofReal (t ^ (a - 1)) = ENNReal.ofReal (s ^ a / a) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [ha.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hs.le, integral_rpow]
    · simp [Real.zero_rpow ha.ne']
    · left; linarith
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.mono_set Ioo_subset_Ioc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => Real.rpow_nonneg ht.1.le _)

theorem calcB (b s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ (-b - 1)) = ENNReal.ofReal (s ^ (-b) / b) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Ioi_rpow_of_lt (by linarith) hs]
    have : -b - 1 + 1 = -b := by ring
    rw [this]; field_simp
  · exact integrableOn_Ioi_rpow_of_lt (by linarith) hs
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => Real.rpow_nonneg (hs.trans ht).le _)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem lowTail (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (a : ℝ) (ha : 0 < a) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (a - 1)) *
        ∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ
      = ENNReal.ofReal (1 / a) * ∫⁻ x, ENNReal.ofReal (g x ^ (a + 1)) ∂μ := by
  have hind : ∀ q : ℝ × X, (Iio (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2)) q.1
      = if q.1 < g q.2 then ENNReal.ofReal (g q.2) else 0 := by
    intro q; simp [indicator]
  have hmx : ∀ t : ℝ, Measurable (fun x => (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t) := by
    intro t
    have : (fun x => (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t)
        = fun x => if t < g x then ENNReal.ofReal (g x) else 0 := by funext x; simp [indicator]
    rw [this]
    exact Measurable.ite (measurableSet_lt measurable_const hg) hg.ennreal_ofReal measurable_const
  have hm : Measurable (fun q : ℝ × X => ENNReal.ofReal (q.1 ^ (a - 1)) *
      (Iio (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2)) q.1) := by
    simp_rw [hind]
    exact (((measurable_fst.pow_const _ : Measurable fun q : ℝ × X => q.1 ^ (a - 1))).ennreal_ofReal).mul
      (Measurable.ite (measurableSet_lt measurable_fst (hg.comp measurable_snd))
        (hg.comp measurable_snd).ennreal_ofReal measurable_const)
  calc ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (a - 1)) *
        ∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ
      = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal (t ^ (a - 1)) *
          (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul _ (hmx t)]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (a - 1)) *
          (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t) ∂μ := by
        exact lintegral_lintegral_swap (μ := volume.restrict (Ioi (0:ℝ))) (ν := μ)
          (f := fun t x => ENNReal.ofReal (t ^ (a - 1)) *
          (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t) (by exact hm.aemeasurable)
    _ = ∫⁻ x, ENNReal.ofReal (1 / a) * ENNReal.ofReal (g x ^ (a + 1)) ∂μ := by
        refine lintegral_congr fun x => ?_
        have : ∀ t : ℝ, ENNReal.ofReal (t ^ (a - 1)) * (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t
            = (Iio (g x)).indicator (fun t => ENNReal.ofReal (g x) * ENNReal.ofReal (t ^ (a - 1))) t := by
          intro t; by_cases h : t < g x <;> simp [indicator, h, mul_comm]
        simp_rw [this]
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          Iio_inter_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, calcA a _ ha (hg0 x)]
        rw [← ENNReal.ofReal_mul (hg0 x), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_add' (hg0 x) (by linarith), Real.rpow_one]
        field_simp
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem highTail (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-b - 1)) *
        ∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t ∂μ
      = ENNReal.ofReal (1 / b) * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ := by
  have hind : ∀ q : ℝ × X, (Ici (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2 ^ (p + b))) q.1
      = if g q.2 ≤ q.1 then ENNReal.ofReal (g q.2 ^ (p + b)) else 0 := by
    intro q; simp [indicator]
  have hmx : ∀ t : ℝ, Measurable (fun x => (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t) := by
    intro t
    have : (fun x => (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t)
        = fun x => if g x ≤ t then ENNReal.ofReal (g x ^ (p + b)) else 0 := by funext x; simp [indicator]
    rw [this]
    exact Measurable.ite (measurableSet_le hg measurable_const) (hg.pow_const _).ennreal_ofReal measurable_const
  have hm : Measurable (fun q : ℝ × X => ENNReal.ofReal (q.1 ^ (-b - 1)) *
      (Ici (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2 ^ (p + b))) q.1) := by
    simp_rw [hind]
    exact (((measurable_fst.pow_const _ : Measurable fun q : ℝ × X => q.1 ^ (-b - 1))).ennreal_ofReal).mul
      (Measurable.ite (measurableSet_le (hg.comp measurable_snd) measurable_fst)
        ((hg.comp measurable_snd).pow_const _).ennreal_ofReal measurable_const)
  calc ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-b - 1)) *
        ∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t ∂μ
      = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal (t ^ (-b - 1)) *
          (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul _ (hmx t)]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-b - 1)) *
          (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t) ∂μ := by
        exact lintegral_lintegral_swap (μ := volume.restrict (Ioi (0:ℝ))) (ν := μ)
          (f := fun t x => ENNReal.ofReal (t ^ (-b - 1)) *
          (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t) (by exact hm.aemeasurable)
    _ = ∫⁻ x, ENNReal.ofReal (1 / b) * ENNReal.ofReal (g x ^ p) ∂μ := by
        refine lintegral_congr fun x => ?_
        rcases (hg0 x).eq_or_lt with h0 | hpos
        · rw [← h0]
          simp [indicator, Real.zero_rpow (by linarith : p + b ≠ 0), Real.zero_rpow hp.ne']
        have : ∀ t : ℝ, ENNReal.ofReal (t ^ (-b - 1)) * (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ (p + b))) t
            = (Ici (g x)).indicator (fun t => ENNReal.ofReal (g x ^ (p + b)) * ENNReal.ofReal (t ^ (-b - 1))) t := by
          intro t; by_cases h : g x ≤ t <;> simp [indicator, h, mul_comm]
        simp_rw [this]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have e : Ici (g x) ∩ Ioi (0:ℝ) = Ici (g x) :=
          Set.inter_eq_left.2 (fun t (ht : g x ≤ t) => (lt_of_lt_of_le hpos ht : (0:ℝ) < t))
        rw [e, setLIntegral_congr Ioi_ae_eq_Ici.symm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          calcB b (g x) hb hpos, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_add hpos, Real.rpow_neg hpos.le]
        field_simp
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end TerminalFieldCoulomb.Banuelos
