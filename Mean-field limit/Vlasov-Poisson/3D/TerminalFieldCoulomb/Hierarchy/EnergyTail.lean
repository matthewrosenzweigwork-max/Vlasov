import Mathlib
import TerminalFieldCoulomb.Hierarchy.EnergyCond

/-!
# The energy tail bound for the full system (manuscript the corresponding source passage, `eq:system` case)

Source (the corresponding source passage). "Uniform boundedness of `Fᵢ`, optional stopping, and Gronwall give
`P(sup_{s≤T} H > U) ≤ C_T (1 + E H(0))/U`."

Formal content (full system `eq:system`, `Fᵢ = 0`, `0 ≤ ν ≤ 1`, `N ≥ 1`).
* `aemeasurable_iSup_pairEnergy`: `ω ↦ sup_{[0,T]} H(Y_t)` is a.e. measurable (a.e. continuous
  paths; supremum over a countable dense set).
* `energy_tail_system`: `P(U ≤ sup_{[0,T]} H) ≤ C_T (1 + E H(0))/U` for every `U > 0`, with the
  explicit constant `C_T = energyCondConst T` (depending on `T` only; independent of `N`, `ν`,
  the probability space and the solution). The right side is written as
  `(∫⁻ C_T (1 + H(0)) dP)/U = C_T (1 + E H(0))/U` in `ℝ≥0∞` (no integrability presupposed).
  The event `{U ≤ sup H}` contains the source's `{sup H > U}`.
This is the `eq:system` instance of the corresponding source passage. It is not `measure_pairEnergy_event_le` (whose constant
depends on `N`). The `eq:aux` instance (bounded `Fᵢ ≠ 0`, Gronwall) is not given here.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

variable {N : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

omit [IsProbabilityMeasure P] in
theorem aemeasurable_iSup_pairEnergy {ν T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) :
    AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T,
      ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω))) P := by
  obtain ⟨D, hDc, hDs, hDd⟩ := TopologicalSpace.exists_countable_dense_subset (Icc (0 : ℝ) T)
  have hHm := measurable_pairEnergy measurable_coulombPotential N
  refine ⟨fun ω => ⨆ d ∈ D, ENNReal.ofReal (pairEnergy coulombPotential N (Y d ω)),
    Measurable.biSup D hDc fun d _ =>
      (hHm.comp ((hY.adapted d).mono (ℱ.le d) le_rfl)).ennreal_ofReal, ?_⟩
  filter_upwards [hYU, hτ] with ω hU h2
  have hlt : ∀ s : ℝ, (s : WithTop ℝ) < τ ω := fun s => by rw [h2]; exact WithTop.coe_lt_top _
  have hc : ContinuousOn (fun s => Y s ω) (Icc 0 T) := hY.cont ω T hT (hlt T)
  have hφ : ContinuousOn (fun s => ENNReal.ofReal (pairEnergy coulombPotential N (Y s ω)))
      (Icc 0 T) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_pairEnergy isPairPotential_full).comp hc fun s hs => hU s hs.1 (hlt s))
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun d hd =>
    le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) =>
      ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω))) d (hDs hd))
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (hDd ht)
  have h1 : Tendsto (fun n => ENNReal.ofReal (pairEnergy coulombPotential N (Y (u n) ω))) atTop
      (𝓝 (ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω)))) :=
    (hφ t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n => hDs (hu n)⟩)
  exact le_of_tendsto' h1 fun n => le_iSup₂ (f := fun d (_ : d ∈ D) =>
    ENNReal.ofReal (pairEnergy coulombPotential N (Y d ω))) (u n) (hu n)

/-- **the corresponding source passage for `eq:system`**: `P(U ≤ sup_{[0,T]} H) ≤ C_T (1 + E H(0))/U`. -/
theorem energy_tail_system (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {U : ℝ} (hU : 0 < U) :
    P {ω | ENNReal.ofReal U ≤ ⨆ t ∈ Icc 0 T,
        ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω))} ≤
      (∫⁻ ω, ENNReal.ofReal (energyCondConst T * (1 + pairEnergy coulombPotential N (Y₀ ω))) ∂P) /
        ENNReal.ofReal U := by
  refine (meas_ge_le_lintegral_div (aemeasurable_iSup_pairEnergy hT hY hYU hτ)
    (ENNReal.ofReal_pos.2 hU).ne' ENNReal.ofReal_ne_top).trans ?_
  have h := (energycond hW hN hν hν1 hT hY₀ hY hYU hτ (A := univ) MeasurableSet.univ).1
  simp only [Measure.restrict_univ] at h
  exact ENNReal.div_le_div_right h _

end TerminalFieldCoulomb.Hierarchy
