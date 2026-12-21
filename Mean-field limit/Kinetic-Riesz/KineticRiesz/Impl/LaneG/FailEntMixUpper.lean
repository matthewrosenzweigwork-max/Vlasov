module

public import KineticRiesz.Impl.LaneG.FailEntUpper
public import KineticRiesz.Impl.LaneG.FailEntJensen

/-!
# th:failure (iv), node Fiv4-B4: upper bound for the unpermuted law `failMix`

Source l.6452-6463 (the Jensen upper bound "`≤ log M + N log(1/b_N)`") and l.6474-6497 (the repeated-group part of the
fixed marginals uses the full-law entropy of the unpermuted groups). Without the label average no `log N!` gain is
available, and none is needed: `KL(μ | f^{⊗N}) ≤ log (K / b^N)` when `μ ≤ K · Leb` on its carrier `T` and `f ≥ b` at every
member `μ`-a.s.

* `klDiv_le_of_carrier_ae` — UNCONDITIONAL;
* `klDiv_failMix_le_of_Fiii4pos` — CONDITIONAL helper (never a provider, not counted): hypothesis `hpos` is the
  (iii)↔(iv) interface Fiii4-pos (Workers/F/shared/Fiii4_positivity_iface.lean.txt, LANES 29), body verbatim as in the
  staged `klDiv_failLaw_le_of_Fiii4pos`. The positivity is stated under `failLaw = symmLaw failMix`; it transfers to
  `failMix` by `measure_eq_zero_of_symmLaw`.

Author F. Consumers: Fiv4-B5.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d N : ℕ}

/-- **Fiv4-B4a.** Upper bound for an unpermuted law with a Lebesgue bound on its carrier. -/
theorem klDiv_le_of_carrier_ae {f : Phase d → ℝ} (hf : IsProbDensity f)
    {μ : Measure (Config d N)} [IsProbabilityMeasure μ] {T : Set (Config d N)} (hT : MeasurableSet T)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume (A ∩ T)) (hμT : μ Tᶜ = 0)
    (hTb : ∀ᵐ Z ∂μ, ∀ i, b ≤ f (Z i)) :
    klDiv μ (prodLaw f N) ≤ ENNReal.ofReal (log (K / b ^ N)) := by
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf N
  set S : Set (Config d N) := {Z | ∀ i, b ≤ f (Z i)} with hS
  set U := toMeasurable μ Sᶜ with hUdef
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hU0 : μ U = 0 := by rw [hUdef, measure_toMeasurable]; exact ae_iff.1 hTb
  have hSU : Sᶜ ⊆ U := subset_toMeasurable _ _
  have hT' : MeasurableSet (T ∩ Uᶜ) := hT.inter hUm.compl
  have hμ' : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume (A ∩ (T ∩ Uᶜ)) := fun A hA => by
    calc μ A = μ (A ∩ Uᶜ) := by rw [← sdiff_eq, measure_sdiff_null hU0]
      _ ≤ ENNReal.ofReal K * volume (A ∩ Uᶜ ∩ T) := hμ _ (hA.inter hUm.compl)
      _ = ENNReal.ofReal K * volume (A ∩ (T ∩ Uᶜ)) := by rw [inter_assoc, inter_comm Uᶜ T]
  have hμT' : μ (T ∩ Uᶜ)ᶜ = 0 := by
    rw [compl_inter, compl_compl]
    exact measure_union_null hμT hU0
  have hTb' : ∀ Z ∈ T ∩ Uᶜ, ∀ i, b ≤ f (Z i) := fun Z hZ => by
    by_contra hn
    exact hZ.2 (hSU hn)
  have hβ : 0 < b ^ N := pow_pos hb N
  obtain ⟨h, hm, h0, hle, -, heq⟩ := exists_relDens_of_le (ν := prodLaw f N) hT' hK hβ hμ' hμT'
    (le_prodLaw_of_le hf hb.le hT' hTb')
  have h1 : ∫ x, h x ∂(prodLaw f N) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
    have hu := measure_univ (μ := μ)
    rw [heq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    rw [hu, ENNReal.toReal_one]
  rw [heq]
  exact klDiv_withDensity_le_log hm h0 hle h1

open Classical in
/-- **Fiv4-B4b.** CONDITIONAL on Fiii4-pos (`hpos`, verbatim interface body). Never a provider; not counted. -/
theorem klDiv_failMix_le_of_Fiii4pos (δ : FailData d) (s : ℝ)
    (hpos :
  (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → IsFailData d s δ →
  ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ Z ∂(failLaw δ s j lam n), ∀ i, b ≤ failF δ s (Z i))
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hδ : IsFailData d s δ)
    (hf : IsProbDensity (failF δ s)) (j : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (T : Set (Config d (grpSize d * n))) (K : ℝ), MeasurableSet T → 0 ≤ K →
        IsProbabilityMeasure (failMix δ s j lam n) →
        (∀ A, MeasurableSet A → failMix δ s j lam n A ≤ ENNReal.ofReal K * volume (A ∩ T)) →
        failMix δ s j lam n Tᶜ = 0 →
        klDiv (failMix δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) ≤
          ENNReal.ofReal (log (K / b ^ (grpSize d * n))) := by
  obtain ⟨b, hb, hev⟩ := hpos hs hδ j lam hlam
  refine ⟨b, hb, hev.mono fun n hn T K hT hK hP hμ hμT => ?_⟩
  rw [failLaw_eq_symmLaw_failMix] at hn
  have hn' : ∀ᵐ Z ∂(failMix δ s j lam n), ∀ i, b ≤ failF δ s (Z i) := by
    rw [ae_iff] at hn ⊢
    set V := toMeasurable (symmLaw (failMix δ s j lam n)) {Z | ¬ ∀ i, b ≤ failF δ s (Z i)}
    have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
    have hV0 : failMix δ s j lam n V = 0 :=
      measure_eq_zero_of_symmLaw hVm (by rw [measure_toMeasurable]; exact hn)
    exact measure_mono_null (subset_toMeasurable _ _) hV0
  exact klDiv_le_of_carrier_ae hf hT hK hb hμ hμT hn'

end KineticRiesz.Impl.LaneG.FailEnt
