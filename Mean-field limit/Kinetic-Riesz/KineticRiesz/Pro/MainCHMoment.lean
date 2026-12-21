module
public import KineticRiesz.Pro.MainCHRemove
public import KineticRiesz.Pro.MainCVelocity

/-! Estimate of the unprojected three-label integral by the
conditional force moment and the velocity derivative of the pair primitive. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

variable {t p : ℝ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]

theorem H_moment (hp : 1 ≤ p) (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    (hU : Continuous fun q => U (t,q)) (hd : ∀ᵐ q ∂μ.prod μ, DifferentiableAt ℝ U (t,q))
    {C : ℝ} (hM : ∀ x : Pos d, ∫⁻ z, ‖K (x-z.1) - vlasovForce K (f t) x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal C) :
    threeLp μ p (H K f U t) ≤
      (2 * eLpNorm (fun q => ‖velocity U t q‖) (ENNReal.ofReal p) (μ.prod μ)) *
        (ENNReal.ofReal C) ^ (1/p) := by
  let D := fun q => ‖velocity U t q‖
  let A := fun q : Phase d × Phase d => D q + D q.swap
  have hD : Measurable D := (velocity_meas hU).norm
  have hA : Measurable A := hD.add (hD.comp measurable_swap)
  have hH := H_meas hK hf U
  have hp0 : 0 < p := by linarith
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have he : eLpNorm A (ENNReal.ofReal p) (μ.prod μ) ≤
      2 * eLpNorm D (ENNReal.ofReal p) (μ.prod μ) := by
    change eLpNorm (D + D ∘ Prod.swap) _ _ ≤ _
    refine (eLpNorm_add_le h1).trans ?_
    rw [eLpNorm_comp_measurePreserving hD.aestronglyMeasurable Measure.measurePreserving_swap,two_mul]
  refine le_trans ?_ (mul_le_mul_left he ((ENNReal.ofReal C) ^ (1/p)))
  have hne := (ENNReal.ofReal_pos.mpr hp0).ne'
  unfold threeLp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hA.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have ha := measurePreserving_prodAssoc μ μ μ
  have hHm := hH.enorm.pow_const p
  have hHm' : Measurable (fun a : (Phase d × Phase d) × Phase d =>
      ‖H K f U t a.1.1 a.1.2 a.2‖ₑ ^ p) := by
    have hcomp := hHm.comp ha.measurable
    exact hcomp
  rw [← ha.lintegral_comp hHm]
  change (∫⁻ a : (Phase d × Phase d) × Phase d,
    ‖H K f U t a.1.1 a.1.2 a.2‖ₑ ^ p ∂(μ.prod μ).prod μ) ≤ _
  rw [lintegral_prod _ hHm'.aemeasurable,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hd,ae_swap_of_ae hd] with q hq hq'
  have hpt (z : Phase d) :
      ‖H K f U t q.1 q.2 z‖ₑ ^ p ≤
        ‖A q‖ₑ ^ p * ‖K (q.1.1-z.1)-vlasovForce K (f t) q.1.1‖ₑ ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    have hAn : 0 ≤ A q := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      Real.norm_eq_abs,Real.norm_of_nonneg hAn]
    exact ENNReal.ofReal_le_ofReal (H_velocity_bound q.1 q.2 z hq hq' K f)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul_right (hM q.1.1) _

#print axioms H_moment
end KineticRiesz.Pro.MainC
