module

public import KineticRiesz.LaneG.FailureUStatExch
public import KineticRiesz.LaneG.FailureScaleEnergy

/-!
# th:failure, sub-chain (v), node Fv5e, step E5a: the kinetic part of I5-E

Source l.6403-6418 (energy convergence in the proof of th:failure): the kinetic energy is the
one-label mean of `|v|²`, bounded on the common compact support, so the exchangeable law-of-large
numbers bound (Fv3, `integral_abs_mean_exch_le_of_klDiv`) applies once the relative entropies of the
two- and four-particle marginals are small.

The bound on `|v|²` is obtained without any flow estimate: a finite relative entropy
`klDiv (margLE 2 P) (prodLaw f 2)` forces `margLE 2 P ≪ prodLaw f 2`, so the first label lies a.s.
in the velocity support of `f`, and exchangeability moves this to every label.

* `ac_of_klDiv_le`: finite relative entropy gives absolute continuity.
* `ae_norm_vel_le_of_margLE_ac`: every label has `‖v‖ ≤ V` almost surely.
* `kinetic_mean_le_of_klDiv`: the kinetic conjunct of I5-E with an explicit rate in `η` and `N`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory ProbabilityTheory Filter Topology Set KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ}

/-- A finite relative entropy forces absolute continuity. -/
theorem ac_of_klDiv_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {η : ℝ}
    (h : InformationTheory.klDiv μ ν ≤ ENNReal.ofReal η) : μ ≪ ν :=
  (InformationTheory.klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).1

/-- `densMeas f` does not charge the velocity region where `f` vanishes. -/
theorem densMeas_vel_gt_eq_zero (f : Phase d → ℝ) {V : ℝ}
    (hV : ∀ z : Phase d, V < ‖z.2‖ → f z = 0) :
    densMeas f {z : Phase d | V < ‖z.2‖} = 0 := by
  have hS : MeasurableSet {z : Phase d | V < ‖z.2‖} :=
    measurableSet_lt measurable_const continuous_snd.norm.measurable
  rw [densMeas, withDensity_apply _ hS,
    setLIntegral_congr_fun hS (g := fun _ => (0 : ℝ≥0∞)) (fun z hz => by
      simp only [hV z hz, ENNReal.ofReal_zero]), lintegral_zero]

/-- Under a symmetric law whose two-particle marginal is absolutely continuous with respect to
`prodLaw f 2`, every label has velocity at most `V`, where `f` vanishes beyond `V`. -/
theorem ae_norm_vel_le_of_margLE_ac {N : ℕ} (h2 : 2 ≤ N) {P : Measure (Config d N)}
    (hP : IsSymmetric P) (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)] {V : ℝ}
    (hV : ∀ z : Phase d, V < ‖z.2‖ → f z = 0) (hac : margLE 2 h2 P ≪ prodLaw f 2) :
    ∀ᵐ Z ∂P, ∀ i, ‖(Z i).2‖ ≤ V := by
  have hS : MeasurableSet {z : Phase d | V < ‖z.2‖} :=
    measurableSet_lt measurable_const continuous_snd.norm.measurable
  have hS2 : MeasurableSet {W : Config d 2 | V < ‖(W 0).2‖} :=
    hS.preimage (measurable_pi_apply 0)
  have hprod : prodLaw f 2 {W : Config d 2 | V < ‖(W 0).2‖} = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 => densMeas f) (0 : Fin 2)
    rw [prodLaw, show {W : Config d 2 | V < ‖(W 0).2‖} =
        Function.eval (0 : Fin 2) ⁻¹' {z : Phase d | V < ‖z.2‖} from rfl,
      hmp.measure_preimage hS.nullMeasurableSet]
    exact densMeas_vel_gt_eq_zero f hV
  have hmarg := hac hprod
  have hgm : Measurable fun (Z : Config d N) (i : Fin 2) => Z (Fin.castLE h2 i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [margLE, Measure.map_apply hgm hS2] at hmarg
  set i₀ : Fin N := Fin.castLE h2 0 with hi₀
  have h0 : P {Z : Config d N | V < ‖(Z i₀).2‖} = 0 := hmarg
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  simp only [not_le]
  have hσm : Measurable fun Z : Config d N => Z ∘ Equiv.swap i₀ i := by fun_prop
  have hSi : MeasurableSet {Z : Config d N | V < ‖(Z i).2‖} := hS.preimage (measurable_pi_apply i)
  rw [← hP (Equiv.swap i₀ i), Measure.map_apply hσm hSi]
  convert h0 using 2
  ext Z
  simp [Equiv.swap_apply_right]

/-- E5a (kinetic part of I5-E): for a symmetric probability law whose two- and four-particle
marginals are within relative entropy `η` of `f^{⊗k}`, with `f` vanishing for `‖v‖ > V`, the
kinetic mean is `L¹`-close to `kineticPart f / 2`. -/
theorem kinetic_mean_le_of_klDiv {N : ℕ} (hN : 4 ≤ N) {P : Measure (Config d N)}
    [IsProbabilityMeasure P] (hP : IsSymmetric P) (f : Phase d → ℝ) (hfm : Measurable f)
    [IsProbabilityMeasure (densMeas f)] {V : ℝ} (hV : ∀ z : Phase d, V < ‖z.2‖ → f z = 0)
    {η : ℝ} (hη : 0 ≤ η)
    (h2KL : InformationTheory.klDiv (margLE 2 (le_trans (by norm_num) hN) P) (prodLaw f 2) ≤
      ENNReal.ofReal η)
    (h4KL : InformationTheory.klDiv (margLE 4 hN P) (prodLaw f 4) ≤ ENNReal.ofReal η) :
    ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart f).toReal / 2| ∂P ≤
      ENNReal.ofReal (Real.sqrt (6 * (V ^ 2) ^ 2 * Real.sqrt (2 * η) +
        9 * (2 * V ^ 2 + 1) ^ 2 / N) + V ^ 2 / (2 * N)) := by
  set φ : Phase d → ℝ := fun z => min (‖z.2‖ ^ 2) (V ^ 2) with hφdef
  have hφm : Measurable φ := ((continuous_snd.norm.pow 2).min continuous_const).measurable
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => le_min (sq_nonneg _) (sq_nonneg _)
  have hφM : ∀ z, |φ z| ≤ V ^ 2 := fun z => by
    rw [abs_of_nonneg (hφ0 z)]; exact min_le_right _ _
  have hmain := integral_abs_mean_exch_le_of_klDiv hN hP f hφm hφM hη h2KL h4KL
  -- the velocity bound, `densMeas f`-a.e. and `P`-a.e.
  have hsq : ∀ z : Phase d, ‖z.2‖ ≤ V → φ z = ‖z.2‖ ^ 2 := fun z hz =>
    min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have hfae : ∀ᵐ z ∂(densMeas f), ‖z.2‖ ≤ V := by
    rw [ae_iff]
    simp only [not_le]
    exact densMeas_vel_gt_eq_zero f hV
  have hPae := ae_norm_vel_le_of_margLE_ac (le_trans (by norm_num) hN) hP f hV (ac_of_klDiv_le h2KL)
  -- the kinetic constant
  have hkin : (kineticPart f).toReal = ∫ z, φ z ∂(densMeas f) := by
    rw [kineticPart_eq_lintegral hfm, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hφ0) hφm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hfae] with z hz
    rw [hsq z hz]
  -- integrability of the truncated integrand
  set c : ℝ := (∫ z, φ z ∂(densMeas f)) / 2 with hc
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB : ∀ Z : Config d N, |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c| ≤ V ^ 2 + |c| := by
    intro Z
    have h1 : |∑ i, φ (Z i)| ≤ N * V ^ 2 := by
      calc |∑ i, φ (Z i)| ≤ ∑ i, |φ (Z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, V ^ 2 := Finset.sum_le_sum fun i _ => hφM _
        _ = N * V ^ 2 := by simp
    have h2 : |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i)| ≤ V ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h3 : (2 * (N : ℝ))⁻¹ * (N * V ^ 2) = V ^ 2 / 2 := by
        field_simp
      calc (2 * (N : ℝ))⁻¹ * |∑ i, φ (Z i)| ≤ (2 * (N : ℝ))⁻¹ * (N * V ^ 2) := by gcongr
        _ = V ^ 2 / 2 := h3
        _ ≤ V ^ 2 := by nlinarith [sq_nonneg V]
    calc _ ≤ |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - 0| + |0 - c| := abs_sub_le _ 0 _
      _ ≤ V ^ 2 + |c| := by simp only [sub_zero, zero_sub, abs_neg]; linarith
  have hYm : Measurable fun Z : Config d N => |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c| := by
    have hs : Measurable fun Z : Config d N => ∑ i, φ (Z i) :=
      Finset.measurable_sum _ fun i _ => hφm.comp (measurable_pi_apply i)
    exact continuous_abs.measurable.comp ((hs.const_mul _).sub_const _)
  have hint : Integrable (fun Z : Config d N => |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c|) P :=
    Integrable.of_bound hYm.aestronglyMeasurable (V ^ 2 + |c|)
      (Eventually.of_forall fun Z => by rw [Real.norm_eq_abs, abs_abs]; exact hB Z)
  calc ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart f).toReal / 2| ∂P
      = ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c| ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hPae] with Z hZ
        rw [hkin, Finset.sum_congr rfl fun i _ => (hsq (Z i) (hZ i)).symm]
    _ = ENNReal.ofReal (∫ Z, |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c| ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => abs_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmain

end KineticRiesz.Impl.LaneG.Failure
