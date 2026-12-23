module

public import KineticRiesz.Impl.LaneH.SlowUltra.MixProduct
public import KineticRiesz.LaneG.FailureProduct
public import KineticRiesz.Impl.LaneH.GavgMix

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw)
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneH
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A conditional endpoint density envelope gives the exact product-law envelope,
with cost exponential in the particle number. -/
theorem prodLaw_le_of_dom {f g : Phase d → ℝ}
    (hfn : ∀ z, 0 ≤ f z) (hgn : ∀ z, 0 ≤ g z)
    (hfm : Measurable f) (hgm : Measurable g) {C : ℝ≥0} (hC : ∀ z, g z ≤ C * f z) (N : ℕ) :
    prodLaw g N ≤ (C ^ N : ℝ≥0) • prodLaw f N := by
  rw [← densLaw_prodDens hfn hfm, ← densLaw_prodDens hgn hgm]
  have hm : Measurable (fun Z : Config d N => ENNReal.ofReal (prodDens f N Z)) :=
    (Finset.measurable_prod _ (fun i _ => hfm.comp (measurable_pi_apply i))).ennreal_ofReal
  unfold densLaw
  change (volume.withDensity fun z => ENNReal.ofReal (prodDens g N z)) ≤
    (↑(C ^ N) : ℝ≥0∞) • (volume.withDensity fun z => ENNReal.ofReal (prodDens f N z))
  rw [← withDensity_smul _ hm]
  refine withDensity_mono (ae_of_all _ fun Z => ?_)
  have h : (∏ i : Fin N, g (Z i)) ≤ ∏ i : Fin N, (C : ℝ) * f (Z i) :=
    Finset.prod_le_prod₀ (fun i _ => hgn (Z i)) (fun i _ => hC (Z i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  have e : (ENNReal.ofReal (↑C ^ N) : ℝ≥0∞) = (↑(C ^ N) : ℝ≥0∞) := by
    rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal (prodDens g N Z) ≤ (↑(C ^ N) : ℝ≥0∞) * ENNReal.ofReal (prodDens f N Z)
  rw [← e, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- The same bound survives averaging over the original parameter law. -/
theorem mixtureProduct_le_of_dom (π : Measure Ω) [IsProbabilityMeasure π]
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {g : Ω → Phase d → ℝ} {C : ℝ≥0} (N : ℕ)
    (hm : Measurable (Function.uncurry g))
    (hgm : Measurable (fun ω => prodLaw (g ω) N))
    (hg : ∀ᵐ ω ∂π, IsProbDensity (g ω) ∧ ∀ z, g ω z ≤ C * f z) :
    mixtureProduct π g N ≤ (C ^ N : ℝ≥0) • prodLaw f N := by
  refine Measure.le_iff.2 (fun A hA => ?_)
  rw [mixtureProduct, Measure.bind_apply hA hgm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Ω, ((C ^ N : ℝ≥0) • prodLaw f N) A ∂π := by
      apply lintegral_mono_ae
      filter_upwards [hg] with ω hω
      exact prodLaw_le_of_dom hf.1 hω.1.1 hfm (hm.comp (measurable_const.prodMk measurable_id)) hω.2 N A
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- The same-law compact branch has the required fixed-stage linear entropy
budget. No product convergence or block-entropy claim is assumed here. -/
theorem mixtureProduct_entropy_of_dom (π : Measure Ω) [IsProbabilityMeasure π]
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {g : Ω → Phase d → ℝ} {C : ℝ≥0} (hC : 1 ≤ C) (N : ℕ)
    (hm : Measurable (Function.uncurry g))
    (hgm : Measurable (fun ω => prodLaw (g ω) N))
    (hg : ∀ᵐ ω ∂π, IsProbDensity (g ω) ∧ ∀ z, g ω z ≤ C * f z) :
    klDiv (mixtureProduct π g N) (prodLaw f N) ≤ ENNReal.ofReal (N * Real.log C) := by
  have := mixtureProduct_probability π (hg.mono (fun _ h => h.1)) N hgm
  have := LaneE.prodLaw_isProbabilityMeasure hf N
  have h := gavg_klDiv_mix_le (one_le_pow₀ hC)
    (show (1 : ℝ≥0) ≤ 1 from le_rfl) (mixtureProduct_le_of_dom π hf hfm N hm hgm hg)
    (show prodLaw f N ≤ (1 : ℝ≥0) • prodLaw f N by simp) (q := 0) (by simp)
  simpa [Real.log_pow] using h

end KineticRiesz.Impl.LaneH.SlowUltra
