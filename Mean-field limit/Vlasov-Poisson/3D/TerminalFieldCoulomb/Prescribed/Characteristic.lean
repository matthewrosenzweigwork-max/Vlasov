import Mathlib
import TerminalFieldCoulomb.Frozen.CharacteristicPath
import TerminalFieldCoulomb.Frozen.DensityLaw
import TerminalFieldCoulomb.Wellposed.CharacteristicFlow
import TerminalFieldCoulomb.Prescribed.FieldRegularity

/-!
# The deterministic characteristic `Φ⁰` (graph nodes `rec_char_lipschitz`, `rec_marginal_identity`)

Standing setting (manuscript the corresponding source passage, the corresponding source passage, the corresponding source passage): `f` is a `C¹` VP solution (`c = 1`) with locally
bounded support and `Φ` is a characteristic flow of `f` on `[0, T]` (frozen
`IsCharacteristicFlow`). On `[0, T]`, `Φ` coincides with the global flow of the time-clamped
characteristic field (reviewed `Wellposed.eq_flow_of_isCharacteristicFlow`).

* `rec_char_lipschitz` (the corresponding source passage): `z ↦ Φ⁰(z) ∈ C([0, T]; ℝ⁶)` is Lipschitz for the supremum metric,
  with constant `exp(K T)` (Grönwall, reviewed `IsLipField.dist_flow_le`).
* `rec_marginal_identity` (the corresponding source passage, SOURCE_GAP): for `t ∈ [0, T]`, `(e_t ∘ Φ⁰)_# (f₀ dz) = f_t dz`.
  Proof: `Φ⁰_t` preserves Lebesgue measure (Liouville, reviewed
  `IsC1Bounded.measurePreserving_flow_of_fieldC1` with the unconditional field-`C¹` fact
  `IsC1Bounded.fieldC1`), and `f` is constant along characteristics
  (reviewed `transport_const`), so `f₀ = f_t ∘ Φ⁰_t`; change variables.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

variable {T : ℝ} {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} {Φ : Phase → ℝ → Phase}

@[simp] theorem characteristicPath_apply (hΦ : IsCharacteristicFlow T f Φ) (z : Phase)
    (s : Icc (0 : ℝ) T) : characteristicPath T f Φ hΦ z s = Φ z s := rfl

/-- On `[0, T]`, every characteristic flow is the flow of the clamped characteristic field. -/
theorem exists_flow_eq (hT : 0 ≤ T) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ R, IsC1Bounded f T R ∧ ∃ hb : IsLipField (charField (clampField 1 f T)),
      ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Φ z s = hb.flow 0 z s := by
  obtain ⟨R, -, hB⟩ := exists_isC1Bounded hf hfs T
  exact ⟨R, hB, Wellposed.isLipField_charField_clampField hB hT,
    fun z => Wellposed.eq_flow_of_isCharacteristicFlow hB hT hΦ z⟩

/-! ### `rec_char_lipschitz` -/

/-- **`Φ⁰` is Lipschitz into path space** (supporting estimate `rec_char_lipschitz`, the corresponding source passage): there is
`K ≥ 0` with `sup_{s ∈ [0, T]} |Φ⁰(z)(s) - Φ⁰(z')(s)| ≤ K |z - z'|`. -/
theorem rec_char_lipschitz (hT : 0 ≤ T) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ K : ℝ≥0, LipschitzWith K (characteristicPath T f Φ hΦ) := by
  obtain ⟨R, -, hb, hΦb⟩ := exists_flow_eq hT hf hfs hΦ
  obtain ⟨K, hK⟩ := hb.lipschitz T
  refine ⟨Real.toNNReal (Real.exp (K * T)), LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  have h0 : 0 ≤ dist z z' * Real.exp (K * T) := mul_nonneg dist_nonneg (Real.exp_pos _).le
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  refine (ContinuousMap.dist_le h0).2 fun s => ?_
  rw [characteristicPath_apply, characteristicPath_apply, hΦb z s s.2, hΦb z' s s.2]
  have hsub : ∀ r ∈ uIcc (0 : ℝ) s, LipschitzWith K (charField (clampField 1 f T) r) := by
    intro r hr
    rw [uIcc_of_le s.2.1] at hr
    exact hK r ⟨by linarith [hr.1, s.2.1], hr.2.trans s.2.2⟩
  refine (hb.dist_flow_le hsub z z').trans ?_
  gcongr
  rw [sub_zero, abs_of_nonneg s.2.1]
  exact s.2.2

/-- Continuity (hence Borel measurability) of `Φ⁰` into path space. -/
theorem continuous_characteristicPath (hT : 0 ≤ T) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (hΦ : IsCharacteristicFlow T f Φ) :
    Continuous (characteristicPath T f Φ hΦ) := by
  obtain ⟨K, hK⟩ := rec_char_lipschitz hT hf hfs hΦ
  exact hK.continuous

/-! ### `rec_marginal_identity` -/

/-- `f` is constant along the characteristics: `f_t(Φ⁰_t z) = f₀ z` for `t ∈ [0, T]`. -/
theorem transport_eq_initial (hT : 0 ≤ T) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    {R : ℝ} (hB : IsC1Bounded f T R) (hb : IsLipField (charField (clampField 1 f T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) : f t (hb.flow 0 z t) = f₀ z := by
  have heq : ∀ r ∈ Icc 0 T, ∀ z, fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ)
      (r, z) (1, charField (clampField 1 f T) r z) = 0 := by
    intro r hr z
    have := hf.2.2.2.2 r hr.1 z.pos z.vel
    simp only [charField, clampField_of_mem hr]
    exact this
  rw [transport_const hB.contDiffOn hb heq ⟨le_rfl, hT⟩ z t ht, hf.2.1]

/-- **Time marginals of `Φ⁰_# f₀`** (supporting estimate `rec_marginal_identity`, the corresponding source passage): for every
`t ∈ [0, T]`, the push-forward of `f₀ dz` by `z ↦ Φ⁰(z)(t)` is `f_t dz`. -/
theorem rec_marginal_identity (hT : 0 ≤ T)
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hΦ : IsCharacteristicFlow T f Φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (densityLaw f₀).map (fun z => Φ z t) = densityLaw (f t) := by
  obtain ⟨R, hB, hb, hΦb⟩ := exists_flow_eq hT hf hfs hΦ
  obtain ⟨DE, hDE, hDEc⟩ := hB.fieldC1 hT
  have hmp := hB.measurePreserving_flow_of_fieldC1 hT 1 hDE hDEc 0 t
  -- the measure-preserving map is the flow `hb.flow 0 · t` (proof irrelevance)
  have hφ : (fun z => Φ z t) = fun z => hb.flow 0 z t := funext fun z => hΦb z t ht
  rw [hφ]
  change MeasurePreserving (fun z => hb.flow 0 z t) volume volume at hmp
  have hφm : Measurable fun z => hb.flow 0 z t := hmp.measurable
  have hft : Continuous (f t) := hB.continuous_slice ht.1
  ext A hA
  rw [Measure.map_apply hφm hA, densityLaw, densityLaw, withDensity_apply _ (hφm hA),
    withDensity_apply _ hA, ← lintegral_indicator (hφm hA), ← lintegral_indicator hA]
  have hG : Measurable (A.indicator fun y => ENNReal.ofReal (f t y)) :=
    (ENNReal.measurable_ofReal.comp hft.measurable).indicator hA
  rw [← hmp.lintegral_comp hG]
  refine lintegral_congr fun z => ?_
  by_cases hz : hb.flow 0 z t ∈ A
  · rw [indicator_of_mem (show z ∈ (fun z => hb.flow 0 z t) ⁻¹' A from hz),
      indicator_of_mem hz, transport_eq_initial hT hf hB hb ht z]
  · rw [indicator_of_notMem (show z ∉ (fun z => hb.flow 0 z t) ⁻¹' A from hz),
      indicator_of_notMem hz]

/-- The same identity through path space: `(e_t)_# Φ⁰_# (f₀ dz) = f_t dz`, `e_t γ = γ(t)`. -/
theorem rec_marginal_identity_path (hT : 0 ≤ T)
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hΦ : IsCharacteristicFlow T f Φ) (t : Icc (0 : ℝ) T) :
    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)).map (fun γ : PathSpace T => γ t) =
      densityLaw (f t) := by
  rw [Measure.map_map (continuous_eval_const t).measurable
    (continuous_characteristicPath hT hf hfs hΦ).measurable]
  exact rec_marginal_identity hT hf hfs hΦ t.2

end TerminalFieldCoulomb.Prescribed
