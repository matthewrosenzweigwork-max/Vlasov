import Mathlib
import TerminalFieldCoulomb.Cube.CubeExpMarkedEq
import TerminalFieldCoulomb.Cube.PathPotentialPres
import TerminalFieldCoulomb.Hierarchy.PresMark

/-!
# The prescribed transition of the cube test as a `C^{1,2}` backward solution on `Phase1`

For `E_j = spaceMollify ρ E` and the cube test `h = testH ψ a x ℓ`, the function
`g(s, z) = P_{s,t} h (toPhaseL z)` (the `u` of the corresponding source passage, exactly the transition used inside
`presPathPotential`) is `HRS.IsC12On t univ`, solves `IsBackwardSol t ν E_j` (from the registered
`pres_backward_equation`) and has bounded value and phase gradient on `[0, t]`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxHeartbeats 1600000 in
theorem cube_presTransition_mark {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ρ : Space → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B)
    {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) {t : ℝ} (ht : 0 < t)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν) :
    HRS.IsC12On t univ (fun s z => presTransition P Bm ν (spaceMollify ρ E) s t
        (testH ψ a x ℓ) (toPhaseL z)) ∧
      IsBackwardSol t ν (spaceMollify ρ E) (fun s z => presTransition P Bm ν (spaceMollify ρ E) s t
        (testH ψ a x ℓ) (toPhaseL z)) ∧
      ∃ Bg : ℝ, (∀ s ∈ Icc 0 t, ∀ z, |presTransition P Bm ν (spaceMollify ρ E) s t
          (testH ψ a x ℓ) (toPhaseL z)| ≤ Bg) ∧
        ∀ s ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (fun z => presTransition P Bm ν (spaceMollify ρ E) s t
          (testH ψ a x ℓ) (toPhaseL z)) z‖ ≤ Bg := by
  obtain ⟨m1, m2, m3, -, m5, -, m7, -, m9, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨C, -, hC⟩ := testH_C3 hψ
  obtain ⟨hφ, hφ0, hφ1, hφ2, -⟩ := hC a ha x ℓ
  obtain ⟨C₁, C₂, hpb⟩ := pres_backward_equation.{u} (B := B) (B₂ := B * ∫ y, ‖fderiv ℝ ρ y‖)
    (T := t) (M := M) hB0
  obtain ⟨Du, D2u, hu, hDu, hD2u, hprops, hb⟩ := hpb P Bm hBm ν hν m1 m5 m7 m2 m3 m9
    (testH ψ a x ℓ) (hφ.of_le (by norm_num)) hφ0 hφ1 hφ2 t le_rfl
  rw [sub_self] at hDu hD2u hprops
  set u : ℝ → Phase → ℝ := fun s z => presTransition P Bm ν (spaceMollify ρ E) s t
    (testH ψ a x ℓ) z with hudef
  obtain ⟨h12, hbw, hfd⟩ := phaseMark_isC12On_backward ht m1.continuous hu hDu hD2u
    (fun s hs z => ⟨(hprops s hs z).1, (hprops s hs z).2.1⟩) hb 1
  have hw : (fun s z => presTransition P Bm ν (spaceMollify ρ E) s t (testH ψ a x ℓ)
      (toPhaseL z)) = phaseMark 1 u := funext fun s => funext fun z => (one_mul _).symm
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hprops 0 ⟨le_rfl, ht.le⟩ 0).2.2.2.1
  refine ⟨hw ▸ h12, hw ▸ hbw, max (C * (a ^ 2)⁻¹) 0 + ‖pullL 1‖ * C₁, ?_, ?_⟩
  · intro s hs z
    exact ((hprops s hs (toPhaseL z)).2.2.1).trans (by
      have : (0 : ℝ) ≤ ‖pullL 1‖ * C₁ := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hC₁
      linarith [le_max_left (C * (a ^ 2)⁻¹) 0, hφ0 (toPhaseL z)])
  · intro s hs z
    have e : (fun z => presTransition P Bm ν (spaceMollify ρ E) s t (testH ψ a x ℓ) (toPhaseL z))
        = phaseMark 1 u s := congrFun hw s
    rw [e, (hfd s hs z).1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 := (hprops s hs (toPhaseL z)).2.2.2.1
    have : ‖pullL 1‖ * ‖Du s (toPhaseL z)‖ ≤ ‖pullL 1‖ * C₁ :=
      mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg _)
    linarith [le_max_right (C * (a ^ 2)⁻¹) 0]

end TerminalFieldCoulomb.Cube
