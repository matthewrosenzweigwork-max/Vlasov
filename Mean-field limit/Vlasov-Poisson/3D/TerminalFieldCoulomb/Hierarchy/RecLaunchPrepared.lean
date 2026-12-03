import Mathlib
import TerminalFieldCoulomb.Hierarchy.WellposedFull
import TerminalFieldCoulomb.Hierarchy.AuxGlobal
import TerminalFieldCoulomb.Hierarchy.PreparedSymm

/-!
# The prepared launch is collision-free only almost surely (nodes `rec_exp_moment`,
`rec_point_tail`; A80 consumer note; the corresponding source passage, the corresponding source passage, the corresponding source passage)

The prepared launch law has a density vanishing on the diagonals (its acceptance factor is `0`
there), so the launch is collision-free only almost surely, while `aux_wellposed` and
`hier_zeta_limit` use collision-freeness for every `ω`. No hypothesis is added:

* `recLaunch_lifetime_everywhere`: a solution that is collision-free before its lifetime almost
  surely is, after setting the lifetime to `0` on the exceptional null set, a solution (same
  `Y`, same `Y₀`) that is collision-free before its lifetime for every `ω`; the lifetime is still
  `⊤` a.s. and changes only on a null set.
* `preparedDensityPS_eq_zero_of_not_noColl`, `ae_noColl_of_prepared_law`: the prepared launch is
  a.s. collision-free.
* `exists_aux_solution_prepared`: a global strong solution of the exact uncut auxiliary system for
  the prescribed field `clampField 1 f T` from the prepared launch `Y₀` itself (the launch is
  modified to a fixed collision-free point off `noColl`, solved by `aux_wellposed_vp`, and patched
  back with lifetime `0` on the null set).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- Collision-freeness before the lifetime for every `ω`, from almost every `ω`. -/
theorem recLaunch_lifetime_everywhere {drift : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N}
    {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W drift σ Y₀ τ Y) (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) :
    ∃ τ' : Ω → WithTop ℝ, HRS.IsAdditiveSDESolution P ℱ W drift σ Y₀ τ' Y ∧
      (∀ᵐ ω ∂P, τ' ω = ⊤) ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y t ω ∈ noColl N) ∧
      ∀ᵐ ω ∂P, τ' ω = τ ω := by
  classical
  set G : Ω → Prop := fun ω => ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N
  refine ⟨fun ω => if G ω then τ ω else ((0 : ℝ) : WithTop ℝ), ⟨hY.adapted, hY.init, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro ω t ht htτ
    by_cases hg : G ω
    · simp only [hg, ↓reduceIte] at htτ; exact hY.cont ω t ht htτ
    · simp only [hg, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith
  · filter_upwards [hY.eq, hYU] with ω hω hg t ht htτ
    simp only [hg, ↓reduceIte] at htτ
    exact hω t ht htτ
  · filter_upwards [hτ, hYU] with ω h1 hg
    simp [hg, h1]
  · intro ω t ht htτ
    by_cases hg : G ω
    · simp only [hg, ↓reduceIte] at htτ; exact hg t ht htτ
    · simp only [hg, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith
  · filter_upwards [hYU] with ω hg
    simp [hg]

/-- The prepared launch density vanishes off the collision-free set. -/
theorem preparedDensityPS_eq_zero_of_not_noColl {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ}
    {y : PS N} (hy : y ∉ noColl N) : preparedDensityPS χ η R p f₀ y = 0 := by
  have h : ¬ OffDiag y.1 := fun h => hy h
  unfold preparedDensityPS acceptFactor
  simp [h]

/-- A launch with the prepared law is almost surely collision-free. -/
theorem ae_noColl_of_prepared_law {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ} {Y₀ : Ω → PS N}
    (hY₀ : Measurable Y₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) :
    ∀ᵐ ω ∂P, Y₀ ω ∈ noColl N := by
  have hm : MeasurableSet (noColl N)ᶜ := (isOpen_noColl N).measurableSet.compl
  have h0 : P.map Y₀ (noColl N)ᶜ = 0 := by
    rw [hlaw, withDensity_apply _ hm]
    rw [setLIntegral_congr_fun hm (g := fun _ => 0) fun y hy => by
      simp [preparedDensityPS_eq_zero_of_not_noColl hy]]
    simp
  rw [Measure.map_apply hY₀ hm] at h0
  rw [ae_iff]
  exact h0

/-- **Exact auxiliary solution from a prepared launch** (the corresponding source passage, the corresponding source passage; A80 consumer note): the
prepared launch is collision-free only almost surely; a global strong solution of the exact uncut
auxiliary system from `Y₀` itself still exists, with lifetime `⊤` a.s. and collision-free before
its lifetime for every `ω` (on the null launch set off `noColl` the lifetime is `0`). -/
theorem exists_aux_solution_prepared [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) {ν : ℝ} (hν : 0 ≤ ν) {χ η : ℝ → ℝ} {R p : ℝ}
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) :
    ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b (clampField 1 f T) N) (noiseVec N ν)
        Y₀ τ Y ∧ (∀ᵐ ω ∂P, τ ω = ⊤) ∧
      ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N := by
  classical
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hae := ae_noColl_of_prepared_law hY₀m hlaw
  set Y₀' : Ω → PS N := fun ω => if Y₀ ω ∈ noColl N then Y₀ ω else refPoint N with hY₀'
  have hY₀'m : ∀ t : ℝ, Measurable[ℱ t] Y₀' := fun t =>
    Measurable.ite (hY₀ t (isOpen_noColl N).measurableSet) (hY₀ t) measurable_const
  have hY₀'U : ∀ ω, Y₀' ω ∈ noColl N := fun ω => by
    by_cases h : Y₀ ω ∈ noColl N
    · simp only [hY₀', h, ↓reduceIte]
    · simp only [hY₀', h, ↓reduceIte]; exact refPoint_mem N
  obtain ⟨τ₁, Y₁, -, hτ₁, hY₁, hU₁, -⟩ := aux_wellposed_vp hW hT hf hfs (Or.inl rfl) hψ hξ ha hb
    hbpos hν Y₀' hY₀'m hY₀'U
  refine ⟨fun ω => if Y₀ ω ∈ noColl N then τ₁ ω else ((0 : ℝ) : WithTop ℝ),
    fun t ω => if Y₀ ω ∈ noColl N then Y₁ t ω else Y₀ ω, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    exact Measurable.ite (hY₀ t (isOpen_noColl N).measurableSet) (hY₁.adapted t) (hY₀ t)
  · intro ω
    by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte]; rw [hY₁.init ω]; simp [hY₀', h]
    · simp only [h, ↓reduceIte]
  · intro ω t ht htτ
    by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte] at htτ ⊢; exact hY₁.cont ω t ht htτ
    · simp only [h, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith
  · filter_upwards [hY₁.eq] with ω hω t ht htτ
    by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte] at htτ ⊢
      have e : Y₀' ω = Y₀ ω := by simp [hY₀', h]
      rw [← e]; exact hω t ht htτ
    · simp only [h, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith
  · filter_upwards [hτ₁, hae] with ω h1 h
    simp [h, h1]
  · intro ω t ht htτ
    by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte] at htτ ⊢; exact hU₁ ω t ht htτ
    · simp only [h, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith

end TerminalFieldCoulomb.Hierarchy
