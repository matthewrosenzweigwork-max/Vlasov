import Mathlib
import TerminalFieldCoulomb.Recovery.TransferPrep
import TerminalFieldCoulomb.Hierarchy.EnergyCond
import TerminalFieldCoulomb.Existence.FrozenSDEBridge

/-!
# `rec_transfer_generic`: `eq:energycond` for a frozen solution

`frozen_energycond` restates `energycond` for the frozen encoding (A21): for a standard launch,
any global collision-free solution `(X, V)` of `eq:system` with `0 ≤ ν ≤ 1`, and every event `A` of
the launch filtration at time `0`,
`∫_A sup_{[0,T]} H ≤ ∫_A C_T (1 + H(0))`, and the same for `H²`.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Existence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- **`eq:energycond` for frozen solutions** (the corresponding source passage, via the A21 bridge). -/
theorem frozen_energycond (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hN : 1 ≤ N) {ν : ℝ}
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {T : ℝ} (hT : 0 ≤ T) {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    {A : Set Ω} (hA : MeasurableSet[launchFiltration P X₀ V₀ W 0] A) :
    ∫⁻ ω in A, (⨆ t ∈ Icc (0 : ℝ) T,
        ENNReal.ofReal (pairEnergy coulombPotential N (X t.toNNReal ω, V t.toNNReal ω))) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal
        (energyCondConst T * (1 + pairEnergy coulombPotential N (X₀ ω, V₀ ω))) ∂P ∧
    ∫⁻ ω in A, (⨆ t ∈ Icc (0 : ℝ) T,
        ENNReal.ofReal (pairEnergy coulombPotential N (X t.toNNReal ω, V t.toNNReal ω) ^ 2)) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal
        (energyCondConst T * (1 + pairEnergy coulombPotential N (X₀ ω, V₀ ω) ^ 2)) ∂P := by
  obtain ⟨W', hW'm, Y₀, Y, hae, hBF, hℱ, hY₀m, hY₀U, hY₀ae, hY, hYU, hYeq⟩ :=
    isAdditiveSDESolution_of_frozen hL hS
  set ℱ' := HRS.generatedFiltration P (fun ω => ((X₀ ω, V₀ ω) : PS N)) hL.1 W' hW'm with hℱ'def
  have e0 : ℱ' 0 = launchFiltration P X₀ V₀ W 0 := by simpa using hℱ 0
  have hA' : MeasurableSet[ℱ' 0] A := by rw [e0]; exact hA
  have hAm : MeasurableSet A := ℱ'.le 0 _ hA'
  have hN' : N ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := energycond hBF hN' hν hν1 hT hY₀m hY (hYU.mono fun ω h t ht _ => h t ht)
    (hτ := Eventually.of_forall fun _ => rfl) hA'
  have hYt : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → Y t ω = (X t.toNNReal ω, V t.toNNReal ω) := by
    filter_upwards [hYeq] with ω h t ht
    have := h t.toNNReal
    rwa [Real.coe_toNNReal t ht] at this
  have hsup : ∀ F : PS N → ℝ, ∀ᵐ ω ∂P, (⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal (F (Y t ω))) =
      ⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal (F (X t.toNNReal ω, V t.toNNReal ω)) := by
    intro F
    filter_upwards [hYt] with ω h
    refine iSup_congr fun t => iSup_congr fun ht => ?_
    rw [h t ht.1]
  have h0 : ∀ F : PS N → ℝ, ∀ᵐ ω ∂P, F (Y₀ ω) = F (X₀ ω, V₀ ω) := by
    intro F
    filter_upwards [hY₀ae] with ω h
    rw [h]
  refine ⟨?_, ?_⟩
  · calc _ = ∫⁻ ω in A, ⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω)) ∂P :=
          (lintegral_congr_ae (ae_restrict_of_ae (hsup _))).symm
      _ ≤ _ := h1
      _ = _ := lintegral_congr_ae (ae_restrict_of_ae (by
          filter_upwards [h0 (fun y => energyCondConst T * (1 + pairEnergy coulombPotential N y))]
            with ω h using by rw [h]))
  · calc _ = ∫⁻ ω in A, ⨆ t ∈ Icc (0 : ℝ) T,
          ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω) ^ 2) ∂P :=
          (lintegral_congr_ae (ae_restrict_of_ae (hsup (fun y => pairEnergy coulombPotential N y ^ 2)))).symm
      _ ≤ _ := h2
      _ = _ := lintegral_congr_ae (ae_restrict_of_ae (by
          filter_upwards [h0 (fun y => energyCondConst T * (1 + pairEnergy coulombPotential N y ^ 2))]
            with ω h using by rw [h]))

end TerminalFieldCoulomb.Recovery
