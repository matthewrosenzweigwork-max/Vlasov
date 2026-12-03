import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxEnergyTail

/-!
# `aux_energy_tail` with constants uniform in the auxiliary parameters (A17, the corresponding source passage)

The reviewed `aux_energy_tail` binds `ψ, ξ, a, b` before `∃ C_Y`. In the source, `a` and the
threshold `b(s)` depend on `N` and `ν` (eq:pars, the corresponding source passage), so the constant must be chosen before
them. Here `C_Y = 3/2 + C_E + 2 B̄` is explicit: `C_E ≥ 0` depends only on `T` and
`sup_{[0,T]} |E|` (it is chosen before everything else except the field and `T`), and `B̄` is any
bound `b ≤ B̄` on `[0, T]` (the consumer takes `B̄ = 1` for large `N`). The proof reuses the
reviewed `pairEnergy_tail`, whose constants are already explicit.

* `aux_energy_tail_uniform`: general prescribed field, `∃ C_E, ∀ B̄ ≥ 0, ∀ ψ ξ a b, …`;
* `aux_energy_tail_uniform_vpField`: the instance `E = clampField 1 f T₀` (advisory A4);
* `potentialSmooth_nonneg`: `g * ψ_a ≥ 0` (A17 (iii), used for `H^a ≤ H`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

universe u

/-- `g * ψ_a ≥ 0` for a nonnegative mollifier and `a > 0` (so `g_L = g - g * ψ_a ≤ g`). -/
theorem potentialSmooth_nonneg {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a)
    (x : Space) : 0 ≤ potentialSmooth ψ a x := by
  unfold potentialSmooth mollScale
  refine integral_nonneg fun y => ?_
  have := hψ.nonneg (a⁻¹ • y)
  positivity

/-- `g_L ≤ g` (consequence of `potentialSmooth_nonneg`). -/
theorem potentialLocal_le_coulombPotential {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) (x : Space) : potentialLocal ψ a x ≤ coulombPotential x := by
  unfold potentialLocal
  linarith [potentialSmooth_nonneg hψ ha x]

/-- **`aux_energy_tail`, uniform form** (the corresponding source passage). For a prescribed field `E` (Lipschitz space
field, bounded on `[0, T]`) and `T > 0` there is `C_E ≥ 0` (depending only on `T` and
`sup_{[0,T]} |E|`) such that for every `B̄ ≥ 0`, with `C_Y = 3/2 + C_E + 2 B̄`, for every
mollifier `ψ`, clip profile `ξ`, `a > 0`, continuous positive threshold `b` with `b ≤ B̄` on
`[0, T]`, every `M₀ ≥ 0`, every Brownian filtration, `N ≥ 1`, `0 < ν ≤ 1`, every adapted
collision-free initial datum with `H^a(0) ≤ M₀` a.s. and the maximal collision-free solution
`(τ, Y)` of `eq:aux`:
`P(τ ≤ T or sup_{t ≤ T, t < τ} H^a(Y_t) ≥ tailLevel M₀ C_Y T) ≤ exp(-N/(2νT))`. -/
theorem aux_energy_tail_uniform {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {T : ℝ}
    (hT : 0 < T) (hEb : ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ Bbar : ℝ, 0 ≤ Bbar →
      ∀ (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ), IsRadialMollifier ψ →
      IsClipProfile ξ → 0 < a → Continuous b → (∀ s, 0 < b s) → (∀ s ∈ Icc 0 T, b s ≤ Bbar) →
      ∀ (M₀ : ℝ), 0 ≤ M₀ → ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (N : ℕ)
      (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ), HRS.IsBrownianFiltration P ℱ W → N ≠ 0 →
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ Y₀ : Ω → PS N, (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      (∀ ω, Y₀ ω ∈ noColl N) → (∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀ ω) ≤ M₀) →
      ∀ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) →
      (∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, τ' ω ≤ τ ω) →
      P {ω | τ ω ≤ (T : WithTop ℝ) ∨ ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧
          tailLevel M₀ (3 / 2 + CE + 2 * Bbar) T ≤ pairEnergy (potentialLocal ψ a) N (Y t ω)} ≤
        ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν * T)))) := by
  obtain ⟨C, hC⟩ := hEb
  refine ⟨max C 0, le_max_right _ _, fun Bbar hBbar ψ ξ a b hψ hξ ha hb hbpos hbB M₀ hM₀ Ω mΩ P _
    ℱ N W hW hN ν hν hν1 Y₀ hY₀ hY₀U hH₀ τ Y hsol hYU hmax => ?_⟩
  set CF : ℝ := max C 0 + 2 * Bbar with hCFdef
  have hCF : 0 ≤ CF := by positivity
  have hFb : ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N),
      ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖ ≤ CF := by
    intro s hs y i
    have h1 := hC s hs (y.1 i)
    have h2 := norm_clipTerm_le (ψ := ψ) hξ (hbpos s) E a N y.1 i
    have h3 : b s ≤ Bbar := hbB s hs
    calc ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖
        ≤ ‖E s (y.1 i)‖ + ‖clipTerm ψ ξ a b E N s y.1 i‖ := norm_add_le _ _
      _ ≤ CF := by rw [hCFdef]; linarith [le_max_left C 0]
  have hL := isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N
  rw [auxDrift_eq_forceDrift] at hL hsol hmax
  have e : (3 / 2 + max C 0 + 2 * Bbar) = 3 / 2 + CF := by rw [hCFdef]; ring
  rw [e]
  exact pairEnergy_tail hW hN hν (isPairPotential_local hψ ha) (measurable_potentialLocal hψ ha)
    (fun x hx => hψ.potentialLocal_nonneg ha hx) (hψ.tendsto_potentialLocal_atTop ha) hL hT hCF
    (by linarith) hFb hY₀ hY₀U hsol hYU hmax hM₀ hH₀

/-- **Instance: the prescribed VP field** `E = clampField 1 f T₀` (advisory A4): `C_E` depends
only on `f` (through `sup |E|`) and is chosen before `B̄, ψ, ξ, a, b, M₀, N, ν` and the
probability space. -/
theorem aux_energy_tail_uniform_vpField {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {f₀ : Phase → ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {T : ℝ} (hT : 0 < T) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ Bbar : ℝ, 0 ≤ Bbar →
      ∀ (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ), IsRadialMollifier ψ →
      IsClipProfile ξ → 0 < a → Continuous b → (∀ s, 0 < b s) → (∀ s ∈ Icc 0 T, b s ≤ Bbar) →
      ∀ (M₀ : ℝ), 0 ≤ M₀ → ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (N : ℕ)
      (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ), HRS.IsBrownianFiltration P ℱ W → N ≠ 0 →
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ Y₀ : Ω → PS N, (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      (∀ ω, Y₀ ω ∈ noColl N) → (∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀ ω) ≤ M₀) →
      ∀ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b (clampField 1 f T₀) N) (noiseVec N ν)
        Y₀ τ Y →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) →
      (∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b (clampField 1 f T₀) N)
          (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, τ' ω ≤ τ ω) →
      P {ω | τ ω ≤ (T : WithTop ℝ) ∨ ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧
          tailLevel M₀ (3 / 2 + CE + 2 * Bbar) T ≤ pairEnergy (potentialLocal ψ a) N (Y t ω)} ≤
        ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν * T)))) := by
  obtain ⟨DE, hDE, -, ⟨M, -, hM⟩, -⟩ := Prescribed.vpField_isC1SpaceField hT₀ hf hfs
  exact aux_energy_tail_uniform.{u} hDE.toIsLipSpaceField hT ⟨M, fun s _ x => hM s x⟩

end TerminalFieldCoulomb.Hierarchy
