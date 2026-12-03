import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Hierarchy.AuxDynamics

/-!
# Local well-posedness of `eq:aux` off the diagonals (part of supporting estimate `wellposed_full`,
auxiliary variant; manuscript the corresponding source passage "Local pathwise uniqueness holds off diagonals")

Direct instances of the reviewed general HRS layer (`HRS.exists_sde_solution_maximal`,
`HRS.sde_pathwise_unique`) with the locally Lipschitz auxiliary drift
(`isLocLipschitzDrift_auxDrift`). Global existence (non-explosion/non-collision via the energy
identity) is NOT proved here.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **Maximal collision-free strong solution of `eq:aux`** (exit alternative and maximality
included), for any collision-free `ℱ₀`-measurable initial datum. -/
theorem aux_exists_maximal (hW : HRS.IsBrownianFiltration P ℱ W) (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    (hE : IsLipSpaceField E) (ν : ℝ) (Y₀ : Ω → PS N) (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    (hY₀U : ∀ ω, Y₀ ω ∈ noColl N) :
    ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N), IsStoppingTime ℱ τ ∧ (∀ ω, 0 < τ ω) ∧
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) ∧
      (∀ ω, τ ω < ⊤ → ∀ K : Set (PS N), IsCompact K → K ⊆ noColl N →
        ∀ t₀ : ℝ, (t₀ : WithTop ℝ) < τ ω → ∃ t : ℝ, t₀ < t ∧ (t : WithTop ℝ) < τ ω ∧ Y t ω ∉ K) ∧
      (∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, τ' ω ≤ τ ω) :=
  HRS.exists_sde_solution_maximal hW (noColl N) (isOpen_noColl N) _
    (isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N) _ Y₀ hY₀ hY₀U

/-- **Pathwise uniqueness of `eq:aux` off the diagonals.** -/
theorem aux_pathwise_unique (hW : HRS.IsBrownianFiltration P ℱ W) (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    (hE : IsLipSpaceField E) (ν : ℝ) (Y₀ : Ω → PS N) {τ τ' : Ω → WithTop ℝ}
    {Y Y' : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hY' : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y')
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hY'U : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < min (τ ω) (τ' ω) → Y t ω = Y' t ω :=
  HRS.sde_pathwise_unique hW (noColl N) (isOpen_noColl N) _
    (isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N) _ Y₀ hY hY' hYU hY'U

end TerminalFieldCoulomb.Hierarchy
