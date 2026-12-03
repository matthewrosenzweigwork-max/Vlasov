import Mathlib
import TerminalFieldCoulomb.Cube.Dec.LimitsMoving
import TerminalFieldCoulomb.Cube.PathPotentialBridge
import TerminalFieldCoulomb.Prescribed.PresFlowJoint
import TerminalFieldCoulomb.Hierarchy.JLimitTestW

/-!
# `cube_limits` (the corresponding source passage), part 6: the path potential for a `C¹` field

Source the corresponding source passage: "The compensator is bounded independently of `ζ` for fixed `N`."  For the limit
passage the bound must also be uniform along the approximations `E_j`: for every `C¹` field `E`
with `‖D_xE‖ ≤ B`, the compensator potential `V = ∑ᵢ cᵢ·∇_v u(σ, zᵢ)`, `u = P_{σ,t} φ`, satisfies
`|V| ≤ N · A₁ e^{(1+B)t} ‖toPhaseL‖ · 2β` on `[0, t]` (`|cᵢ| ≤ 2b ≤ 2β`), a constant depending on
`E` only through `B`.  No second derivative of `E` is used, so this applies to the exact field.

* `continuous_presTransition_clamp`: `(σ, z) ↦ P_{clamp σ, t} φ (toPhaseL z)` is continuous.
* `measurable_presPathPotential`: `uncurry V` is measurable (`measurable_fderiv_with_param`).
* `abs_presPathPotential_le`: the uniform bound.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space} {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- Joint continuity of the clamped transition function `(σ, z) ↦ P_{clamp σ, t} φ (toPhaseL z)`
for a Lipschitz field and a bounded continuous test. -/
theorem continuous_presTransition_clamp (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsLipSpaceField E) {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ}
    (hφb : ∀ z, |φ z| ≤ A) (t : ℝ) :
    Continuous fun p : ℝ × Phase1 =>
      presTransition P Bm ν E (clampTime t p.1) t φ (toPhaseL p.2) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  simp only [presTransition_eq_gp hgpe]
  refine continuous_of_dominated (bound := fun _ => A) (fun p => ?_)
    (fun p => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _)
    (integrable_const _) (Eventually.of_forall fun ω => ?_)
  · exact ((hφ.comp (continuous_presFlow_path hE _ t _)).measurable.comp
      hgp).aestronglyMeasurable
  · exact hφ.comp ((continuous_presFlow_joint hE (gp ω).continuous t).comp
      (((continuous_clampTime t).comp continuous_fst).prodMk
        (toPhaseL.continuous.comp continuous_snd)))

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Measurability of the compensator potential** for a Lipschitz field (the exact field
included): `uncurry (presPathPotential …)` is measurable. -/
theorem measurable_presPathPotential (hBm : IsBrownian3 P Bm) (ν : ℝ)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    (hE : IsLipSpaceField E) {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ}
    (hφb : ∀ z, |φ z| ≤ A) (N : ℕ) (t : ℝ) :
    Measurable (uncurry (presPathPotential ψ ξ a b E N P Bm ν φ t)) := by
  have hc := continuous_presTransition_clamp hBm ν hE hφ hφb t
  have hD := measurable_fderiv_with_param ℝ
    (f := uClamp t fun σ z => presTransition P Bm ν E σ t φ (toPhaseL z)) hc
  unfold presPathPotential pathPotential uncurry
  refine Finset.measurable_sum _ fun j _ => ?_
  have hL : Measurable fun q : ℝ × PS N =>
      fderiv ℝ ((uClamp t fun σ z => presTransition P Bm ν E σ t φ (toPhaseL z)) q.1)
        (q.2.1 j, q.2.2 j) :=
    hD.comp (measurable_fst.prodMk (((measurable_pi_apply j).comp
      (measurable_fst.comp measurable_snd)).prodMk ((measurable_pi_apply j).comp
        (measurable_snd.comp measurable_snd))))
  have hv : Measurable fun q : ℝ × PS N => ((0 : Space), clipTerm ψ ξ a b E N q.1 q.2.1 j) :=
    measurable_const.prodMk (measurable_clipTerm_joint (sc := id) hξ hψ ha hb hbpos
      hE.continuous continuous_id j)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Phase1) (F := ℝ)).continuous.measurable.comp
    (hL.prodMk hv)

/-- **The compensator bound, uniform in the field** (the corresponding source passage): for a `C¹` field with `‖D_xE‖ ≤ B`,
a `C¹` test with `|φ| ≤ A₀`, `‖Dφ‖ ≤ A₁`, and `b ≤ β` on `[0, t]`,
`|V(σ, y)| ≤ N · (A₁ e^{(1+B)t} ‖toPhaseL‖ · 2β)` for `σ ∈ [0, t]`. -/
theorem abs_presPathPotential_le (hBm : IsBrownian3 P Bm) (ν : ℝ)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) {a : ℝ} {b : ℝ → ℝ}
    (hbpos : ∀ s, 0 < b s) (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ}
    (hφ0 : ∀ z, |φ z| ≤ A₀) (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {t β : ℝ}
    (hβ : ∀ σ ∈ Icc 0 t, b σ ≤ β) (N : ℕ) :
    ∀ σ ∈ Icc 0 t, ∀ y : PS N, |presPathPotential ψ ξ a b E N P Bm ν φ t σ y| ≤
      N * (A₁ * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β)) := by
  intro σ hσ y
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hφ1 0)
  rw [presPathPotential_eq_of_mem hσ]
  unfold pathPotential
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : Fin N, ‖fderiv ℝ (fun z => presTransition P Bm ν E σ t φ (toPhaseL z))
      (y.1 j, y.2 j) ((0 : Space), clipTerm ψ ξ a b E N σ y.1 j)‖ ≤
      A₁ * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β) := by
    intro j
    rw [fderiv_presTransition_toPhaseL hBm ν hE hB hDE hφ hφ0 hφ1 hσ.2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 : ‖(fderiv ℝ (presTransition P Bm ν E σ t φ) (toPhaseL (y.1 j, y.2 j))).comp
        toPhaseL‖ ≤ A₁ * Real.exp ((1 + B) * t) * ‖toPhaseL‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_fderiv_presTransition_le hBm ν hE hB hDE hφ hφ0 hφ1 hσ.2 _).2.trans ?_
      gcongr
      linarith [hσ.1]
    have h2 : ‖((0 : Space), clipTerm ψ ξ a b E N σ y.1 j)‖ ≤ 2 * β := by
      rw [Prod.norm_def, norm_zero]
      refine max_le (by linarith [hbpos σ, hβ σ hσ]) ?_
      exact (norm_clipTerm_le hξ (hbpos σ) E a N y.1 j).trans (by linarith [hβ σ hσ])
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  calc ∑ j : Fin N, _ ≤ ∑ _j : Fin N, A₁ * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by simp

end TerminalFieldCoulomb.Cube
