import Mathlib
import TerminalFieldCoulomb.Hierarchy.PresMark
import TerminalFieldCoulomb.Prescribed.TestC2

/-!
# The prescribed test `w` as a hierarchy mark (`cmp_marked_eq`, A35(i); the corresponding source passage, the corresponding source passage)

For the normalized prescribed test `w(s, y, v) = P_{s,t} e^{d h}(y, v) / Z` (`testW`, the corresponding source passage)
transported to `Phase1` by `toPhaseL`, `testW_mark_backward` gives the hypotheses of
`cmp_marked_eq` with horizon `T = t`: `HRS.IsC12On t univ w`, `IsBackwardSol t ν E w`, and a
uniform bound on `|w|` and `‖∇w‖` over `[0, t]`, from `pres_backward_equation` for
`φ = e^{d h}` (`expTestH_C2`).  The quantitative bounds and positivity of `w` (the corresponding source passage) are those of
`pres_w_estimates` / `prop_prescribed`, unchanged by the carrier map.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Potential

universe u

/-- **The prescribed test as a mark on `Phase1`** (A35(i)). -/
theorem testW_mark_backward {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {B B₂ M : ℝ}
    (hB : 0 ≤ B) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) (d : ℝ) {t : ℝ} (ht : 0 < t)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hE : IsC1SpaceField E DE)
    (hD2 : ∀ r x, HasFDerivAt (DE r) (D2E r x) x) (hD2c : Continuous (uncurry D2E))
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hD2E : ∀ r x, ‖D2E r x‖ ≤ B₂)
    (f₀ : Phase → ℝ) :
    HRS.IsC12On t univ (fun s z => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z)) ∧
      IsBackwardSol t ν E (fun s z => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z)) ∧
      ∃ K : ℝ, ∀ s ∈ Icc 0 t, ∀ z : Phase1,
        |testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z)| ≤ K ∧
        ‖fderiv ℝ (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) z‖ ≤ K := by
  obtain ⟨C, -, hC⟩ := expTestH_C2 hψ
  obtain ⟨hφ, hφ0, hφ1, hφ2⟩ := hC a ha x ℓ d
  obtain ⟨C₁, C₂, hpb⟩ := pres_backward_equation.{u} (B := B) (B₂ := B₂) (T := t) (M := M) hB
  obtain ⟨Du, D2u, hu, hDu, hD2u, hprops, hb⟩ := hpb P Bm hBm ν hν hE hD2 hD2c hM hDE hD2E
    _ hφ hφ0 hφ1 hφ2 t le_rfl
  rw [sub_self] at hDu hD2u hprops
  set c := (testZ P Bm ν E f₀ ψ a x ℓ d t)⁻¹
  set u : ℝ → Phase → ℝ := fun s z => presTransition P Bm ν E s t
    (fun z => Real.exp (d * testH ψ a x ℓ z)) z
  have hw : (fun s z => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z)) = phaseMark c u :=
    funext fun s => funext fun z => div_eq_inv_mul _ _
  have hw' : ∀ s, (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) = phaseMark c u s :=
    fun s => congrFun hw s
  obtain ⟨h12, hbw, hfd⟩ := phaseMark_isC12On_backward ht hE.continuous hu hDu hD2u
    (fun s hs z => ⟨(hprops s hs z).1, (hprops s hs z).2.1⟩) hb c
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hprops 0 ⟨le_rfl, ht.le⟩ 0).2.2.2.1
  refine ⟨hw ▸ h12, hw ▸ hbw, |c| * Real.exp (|d| * (C * (a ^ 2)⁻¹)) + ‖pullL c‖ * C₁,
    fun s hs z => ⟨?_, ?_⟩⟩
  · have h0 : |testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z)| ≤
        |c| * Real.exp (|d| * (C * (a ^ 2)⁻¹)) := by
      rw [show testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z) = c * u s (toPhaseL z) from
        div_eq_inv_mul _ _, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hprops s hs _).2.2.1) (abs_nonneg _)
    have : 0 ≤ ‖pullL c‖ * C₁ := mul_nonneg (pullL c).opNorm_nonneg hC₁
    linarith
  · rw [hw', (hfd s hs z).1]
    have h1 : ‖pullL c (Du s (toPhaseL z))‖ ≤ ‖pullL c‖ * C₁ :=
      ((pullL c).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hprops s hs _).2.2.2.1 (pullL c).opNorm_nonneg)
    have : 0 ≤ |c| * Real.exp (|d| * (C * (a ^ 2)⁻¹)) := by positivity
    linarith

end TerminalFieldCoulomb.Hierarchy
