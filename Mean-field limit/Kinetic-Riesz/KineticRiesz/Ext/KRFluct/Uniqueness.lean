module
public import KineticRiesz.Ext.KRFluct.Paths

/-! Uniqueness of both path and configuration representatives from the frozen test identities. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

theorem zeta_unique {q : ℝ} (hq : (d:ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {X : (N : ℕ) → Config d N → C(Icc (0:ℝ) T, Hq d q)}
    (h : ∀ N Z t φ, ((X N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ) :
    X = zeta hq hf hsol := by
  obtain ⟨ψ,hψ⟩ := exists_dense_schwartz d
  funext N Z
  refine ContinuousMap.ext fun t => hq_eq_of_pairing ψ hψ _ _ fun n => ?_
  rw [KineticRiesz.Fluct.pairing, KineticRiesz.Fluct.pairing, h, zeta_distr]

theorem eta_unique {q : ℝ} (hq : (d:ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {X : (N : ℕ) → Icc (0:ℝ) T → Config d N → Hq d q}
    (h : ∀ N t Z φ, ((X N t Z : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = configFluct f N t Z φ) :
    X = eta hq f := by
  obtain ⟨ψ,hψ⟩ := exists_dense_schwartz d
  funext N t Z
  refine hq_eq_of_pairing ψ hψ _ _ fun n => ?_
  rw [KineticRiesz.Fluct.pairing, KineticRiesz.Fluct.pairing, h, eta_distr hq hf hsol]

#print axioms zeta_unique
#print axioms eta_unique
end KineticRiesz.Pro.Fluct
