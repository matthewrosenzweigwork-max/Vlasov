module

public import KineticRiesz.Pro.ClassExitScore
public import KineticRiesz.Frozen.Shared.prodLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- The density denoted by G in the comparison argument. -/
def repDensity (f₀ : Phase d → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ)
    (z : Fin n → Phase d) := ∏ i, compDens f₀ Ψ i t (z i)

def repLaw (f₀ : Phase d → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) :=
  Measure.pi fun i => densMeas (compDens f₀ Ψ i t)

theorem repDensity_meas (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) : Measurable (repDensity f₀ Ψ t) := by
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  exact Finset.measurable_prod _ fun i _ =>
    (hreg i t ht).1.continuous.measurable.comp (measurable_pi_apply i)

theorem repLaw_zero (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hTst : 0 ≤ Tst) :
    repLaw f₀ Ψ 0 = prodLaw f₀ n := by
  have he : ∀ i, compDens f₀ Ψ i 0 = f₀ := fun i => by
    funext z; rw [compDens, hΨ.flow_id i _ ⟨le_rfl, hTst⟩]; rfl
  simp only [repLaw, he, prodLaw]

/-- Tensorize the nonidentical one-particle densities. Adapted from the
identical-factor calculation in LaneE.Criterion.prodLaw_eq_withDensity. -/
theorem repLaw_density (hb : BumpWith q hq c h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hprob : ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t))) :
    weightLaw volume (repDensity f₀ Ψ t) = repLaw f₀ Ψ t := by
  let g := fun i => compDens f₀ Ψ i t
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hnn : ∀ i z, 0 ≤ g i z := fun _ _ => bump_nonneg hb _
  have hi : ∀ i, Integrable (g i) := by
    intro i
    refine ⟨(hreg i t ht).1.continuous.aestronglyMeasurable, ?_⟩
    have h : (densMeas (g i)) univ < ⊤ := measure_lt_top _ _
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    change (∫⁻ z, ‖g i z‖ₑ) < ⊤
    simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hnn i _)] using h
  unfold weightLaw repLaw
  symm
  refine Measure.pi_eq (μ := fun i => densMeas (g i)) fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), volume_pi, Measure.restrict_pi_pi]
  unfold repDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := g) fun i => (hi i).restrict)
    (ae_of_all _ fun Z => Finset.prod_nonneg fun i _ => hnn i _),
    integral_fintype_prod_eq_prod (f := g), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun z => hnn i z)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [densMeas, withDensity_apply _ (hS i), ofReal_integral_eq_lintegral_ofReal (hi i).restrict
    (ae_of_all _ fun z => hnn i z)]

end KineticRiesz.Pro.Class
