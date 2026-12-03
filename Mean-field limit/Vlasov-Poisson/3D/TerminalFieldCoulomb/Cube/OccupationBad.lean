import Mathlib
import TerminalFieldCoulomb.Cube.OccupationMeas
import TerminalFieldCoulomb.Existence.Basic
import TerminalFieldCoulomb.Hierarchy.MarkedMarginal

/-!
# Occupation after propagation: the exceptional-time set for the auxiliary solution (the corresponding source passage--the corresponding source passage)

For the auxiliary strong solution `Y` (adapted, continuous paths before `τ`, `τ = ⊤` a.s.), and a finite
net `F`, define (W3 of the review)

`bad s ω := ∃ y ∈ F, C₁ < (1/N) Σ_i Ut y s (Z_i(s))  ∨  C₁ < (1/N) Σ_i Us y s (Z_i(s))`,

with `Z_i(s) = ((Y s ω).1 i, (Y s ω).2 i)`, for jointly measurable `(s, z) ↦ Ut y s z`
(`A_{s,t}`) and `(s, z) ↦ Us y s z` (`A_{s,s}`).  `occ_exceptional_Y` is the Fubini/Markov bound
`η P(|{s ∈ [0,t] : bad_s}| > η) ≤ t ε` from the pointwise bounds `P(bad_s) ≤ ε`, with no measurability
assumption on `Y` beyond the SDE structure (a measurable modification is used internally).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence

/-- The net-union bad predicate. -/
def occBad {N : ℕ} (F : Finset Space) (C1 : ℝ) (Ut Us : Space → ℝ → Phase1 → ℝ)
    (Z : ℝ → Fin N → Phase1) (s : ℝ) : Prop :=
  ∃ y ∈ F, C1 < (1 / (N : ℝ)) * ∑ i, Ut y s (Z s i) ∨ C1 < (1 / (N : ℝ)) * ∑ i, Us y s (Z s i)

theorem occBad_measurable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (F : Finset Space) (C1 : ℝ)
    (Ut Us : Space → ℝ → Phase1 → ℝ) (hUt : ∀ y, Measurable fun p : ℝ × Phase1 => Ut y p.1 p.2)
    (hUs : ∀ y, Measurable fun p : ℝ × Phase1 => Us y p.1 p.2)
    (Zt : ℝ → Ω → Fin N → Phase1) (hZ : ∀ i, Measurable fun p : ℝ × Ω => Zt p.1 p.2 i) :
    MeasurableSet {p : ℝ × Ω | occBad F C1 Ut Us (fun s => Zt s p.2) p.1} := by
  have hsum : ∀ (U : Space → ℝ → Phase1 → ℝ), (∀ y, Measurable fun p : ℝ × Phase1 => U y p.1 p.2) →
      ∀ y, Measurable fun p : ℝ × Ω => (1 / (N : ℝ)) * ∑ i, U y p.1 (Zt p.1 p.2 i) := by
    intro U hU y
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
    exact (hU y).comp (measurable_fst.prodMk (hZ i))
  have : {p : ℝ × Ω | occBad F C1 Ut Us (fun s => Zt s p.2) p.1} =
      ⋃ y ∈ F, ({p : ℝ × Ω | C1 < (1 / (N : ℝ)) * ∑ i, Ut y p.1 (Zt p.1 p.2 i)} ∪
        {p : ℝ × Ω | C1 < (1 / (N : ℝ)) * ∑ i, Us y p.1 (Zt p.1 p.2 i)}) := by
    ext p
    simp [occBad]
  rw [this]
  refine MeasurableSet.biUnion F.countable_toSet fun y _ => MeasurableSet.union ?_ ?_
  · exact measurableSet_lt measurable_const (hsum Ut hUt y)
  · exact measurableSet_lt measurable_const (hsum Us hUs y)

/-- A strong solution with `τ = ⊤` a.s. has a.s. continuous paths on `[0,T]`. -/
theorem occ_sde_ae_continuousOn {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : MeasureTheory.Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {b : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ}
    {Y : ℝ → Ω → PS N} (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Icc 0 T) := by
  filter_upwards [hτ] with ω hω
  exact hY.cont ω T hT (by rw [hω]; exact WithTop.coe_lt_top T)

/-- **Exceptional times for the auxiliary solution** (the corresponding source passage--the corresponding source passage): from the pointwise bounds
`P(bad_s) ≤ ε`, `s ∈ [0,t]`, the set of exceptional times has measure `≤ η` except with
`η P(…) ≤ t ε`. -/
theorem occ_exceptional_Y {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {ℱ : MeasureTheory.Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {b : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ}
    {Y : ℝ → Ω → PS N} (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {t : ℝ} (ht : 0 ≤ t) (F : Finset Space) (C1 : ℝ)
    (Ut Us : Space → ℝ → Phase1 → ℝ) (hUt : ∀ y, Measurable fun p : ℝ × Phase1 => Ut y p.1 p.2)
    (hUs : ∀ y, Measurable fun p : ℝ × Phase1 => Us y p.1 p.2) {ε : ℝ≥0∞}
    (hP : ∀ s ∈ Icc (0 : ℝ) t,
      P {ω | occBad F C1 Ut Us (fun s => fun i => ((Y s ω).1 i, (Y s ω).2 i)) s} ≤ ε)
    (η : ℝ≥0∞) :
    η * P {ω | η < volume {s ∈ Icc (0 : ℝ) t |
        occBad F C1 Ut Us (fun s => fun i => ((Y s ω).1 i, (Y s ω).2 i)) s}} ≤
      ENNReal.ofReal t * ε := by
  have hYm : ∀ s, Measurable (Y s) := fun s => (hY.adapted s).mono (ℱ.le s) le_rfl
  obtain ⟨Yt, hYt, hae⟩ := occ_exists_measurable_mod P hYm
    (occ_sde_ae_continuousOn hY hτ ht) ht
  have hZ : ∀ i, Measurable fun p : ℝ × Ω =>
      (fun i => (((Yt p.1 p.2).1 i, (Yt p.1 p.2).2 i) : Phase1)) i := fun i =>
    ((measurable_pi_apply i).comp (measurable_fst.comp hYt)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp hYt))
  have hmeas := occBad_measurable (Ω := Ω) (N := N) F C1 Ut Us hUt hUs
    (fun s ω i => ((Yt s ω).1 i, (Yt s ω).2 i)) hZ
  refine occ_exceptional_measure_le_ae P (bad' := fun s ω =>
    occBad F C1 Ut Us (fun s => fun i => ((Yt s ω).1 i, (Yt s ω).2 i)) s) hmeas ht ?_ hP η
  filter_upwards [hae] with ω hω s hs
  simp only [occBad, hω s hs]

end TerminalFieldCoulomb.Cube
