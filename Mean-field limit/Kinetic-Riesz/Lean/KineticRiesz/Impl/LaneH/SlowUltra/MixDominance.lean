module

public import KineticRiesz.Impl.LaneH.SlowUltra.MixProduct

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Measurability of the actual conditional density law as a function of its parameters. -/
theorem measurable_densMeas_family {g : Ω → Phase d → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω => densMeas (g ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [densMeas, withDensity_apply _ hA]
  exact hg.ennreal_ofReal.lintegral_prod_right'

theorem bind_densMeas_eq_withDensity (π : Measure Ω) [SigmaFinite π]
    {g : Ω → Phase d → ℝ} (hg : Measurable (Function.uncurry g)) :
    (π.bind fun ω => densMeas (g ω)) =
      (volume : Measure (Phase d)).withDensity
        (fun z => ∫⁻ ω, ENNReal.ofReal (g ω z) ∂π) := by
  ext1 A hA
  rw [Measure.bind_apply hA (measurable_densMeas_family hg).aemeasurable, withDensity_apply _ hA]
  simp only [densMeas, withDensity_apply _ hA]
  exact lintegral_lintegral_swap hg.ennreal_ofReal.aemeasurable

/-- The pointwise mean bound is for the same product mixture. In particular it
can be used for exact first-marginal restoration without changing parameters. -/
theorem mixtureProduct_eval_le (π : Measure Ω) [IsProbabilityMeasure π]
    {g : Ω → Phase d → ℝ} (hp : ∀ᵐ ω ∂π, IsProbDensity (g ω)) (k : ℕ) (i : Fin k)
    (hg : Measurable (Function.uncurry g))
    (hgk : Measurable (fun ω => prodLaw (g ω) k)) {f : Phase d → ℝ}
    (hfm : Measurable f) {A : ℝ} (hA : 0 ≤ A)
    (hmean : ∀ z, (∫⁻ ω, ENNReal.ofReal (g ω z) ∂π) ≤ ENNReal.ofReal (A * f z)) :
    (mixtureProduct π g k).map (fun Z => Z i) ≤ ENNReal.ofReal A • densMeas f := by
  rw [mixtureProduct_eval π hp k i hgk (measurable_densMeas_family hg),
    bind_densMeas_eq_withDensity π hg]
  unfold densMeas
  rw [← withDensity_smul _ hfm.ennreal_ofReal]
  exact withDensity_mono (ae_of_all _ (fun z => (hmean z).trans_eq (ENNReal.ofReal_mul hA)))

end KineticRiesz.Impl.LaneH.SlowUltra
