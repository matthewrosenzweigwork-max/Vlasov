import Mathlib
import TerminalFieldCoulomb.Hierarchy.ParamDeriv
import TerminalFieldCoulomb.Hierarchy.ZetaFlowC2
import TerminalFieldCoulomb.Hierarchy.MarkedBounded

/-!
# Phase derivatives of `G_N = E_W[G₀ ∘ Ψ_ω]`, orders one and two (`hier_smooth_regularity`)

Source (the corresponding source passage): "Its derivatives and inverse derivatives of orders one and two are bounded …
The density given the noise history is the transported initial density. It and its phase
derivatives are bounded".

* `contDiff_two_comp_bounds`: `‖D(G₀∘Ψ)‖ ≤ a₁A`, `‖D²(G₀∘Ψ)‖ ≤ a₂A² + a₁L` (the second bound
  through the Lipschitz constant of `z ↦ DG₀(Ψ z)∘DΨ(z)`);
* `zetaAux_density_C2`: with `ZetaFlowC2.exists_zetaAux_Psi_C2` and `ParamDeriv.expect_contDiff_two`,
  `z ↦ ∫ G₀(Ψ_η z) dP` is `C²` with bounded first and second derivatives (bounds independent of
  `z`), the first derivative being the expectation of the chain-rule derivative.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Compose

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Chain rule bounds for `G₀ ∘ Ψ`**: `‖D(G₀∘Ψ)‖ ≤ a₁ A`, `‖D²(G₀∘Ψ)‖ ≤ a₂ A² + a₁ L`. -/
theorem contDiff_two_comp_bounds {Ψ : X → X} {G₀ : X → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hG : ContDiff ℝ 2 G₀) {A L a₁ a₂ : ℝ} (hA : ∀ z, ‖fderiv ℝ Ψ z‖ ≤ A)
    (hL : ∀ z, ‖fderiv ℝ (fderiv ℝ Ψ) z‖ ≤ L) (ha₁ : ∀ z, ‖fderiv ℝ G₀ z‖ ≤ a₁)
    (ha₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ G₀) z‖ ≤ a₂) :
    ContDiff ℝ 2 (fun z => G₀ (Ψ z)) ∧ (∀ z, ‖fderiv ℝ (fun z => G₀ (Ψ z)) z‖ ≤ a₁ * A) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => G₀ (Ψ z))) z‖ ≤ a₂ * A * A + a₁ * L := by
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hGd : Differentiable ℝ G₀ := hG.differentiable (by norm_num)
  have hΨ1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (m := 1) (by norm_num)
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G₀) := hG.fderiv_right (m := 1) (by norm_num)
  have hΨ1d : Differentiable ℝ (fderiv ℝ Ψ) := hΨ1.differentiable (by norm_num)
  have hG1d : Differentiable ℝ (fderiv ℝ G₀) := hG1.differentiable (by norm_num)
  have hA0 : 0 ≤ A := (norm_nonneg (fderiv ℝ Ψ 0)).trans (hA 0)
  have hL0 : 0 ≤ L := (norm_nonneg (fderiv ℝ (fderiv ℝ Ψ) 0)).trans (hL 0)
  have ha₁0 : 0 ≤ a₁ := (norm_nonneg (fderiv ℝ G₀ 0)).trans (ha₁ 0)
  have ha₂0 : 0 ≤ a₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ G₀) 0)).trans (ha₂ 0)
  have hd : fderiv ℝ (fun z => G₀ (Ψ z)) =
      fun z => (fderiv ℝ G₀ (Ψ z)).comp (fderiv ℝ Ψ z) :=
    funext fun z => fderiv_comp z (hGd (Ψ z)) (hΨd z)
  refine ⟨hG.comp hΨ, fun z => ?_, fun z => ?_⟩
  · rw [hd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (ha₁ _) (hA z) (norm_nonneg _) ha₁0)
  · have hΨL : LipschitzWith (Real.toNNReal A) Ψ :=
      lipschitzWith_of_hasFDerivAt_bound (fun z => (hΨd z).hasFDerivAt) hA
    have hGL : LipschitzWith (Real.toNNReal a₂) (fderiv ℝ G₀) :=
      lipschitzWith_of_hasFDerivAt_bound (fun z => (hG1d z).hasFDerivAt) ha₂
    have hΨ'L : LipschitzWith (Real.toNNReal L) (fderiv ℝ Ψ) :=
      lipschitzWith_of_hasFDerivAt_bound (fun z => (hΨ1d z).hasFDerivAt) hL
    have hK : 0 ≤ a₂ * A * A + a₁ * L := by positivity
    have hHL : LipschitzWith (Real.toNNReal (a₂ * A * A + a₁ * L))
        (fun z => (fderiv ℝ G₀ (Ψ z)).comp (fderiv ℝ Ψ z)) := by
      refine LipschitzWith.of_dist_le_mul fun z z' => ?_
      rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
      have e : (fderiv ℝ G₀ (Ψ z)).comp (fderiv ℝ Ψ z) -
          (fderiv ℝ G₀ (Ψ z')).comp (fderiv ℝ Ψ z') =
          (fderiv ℝ G₀ (Ψ z) - fderiv ℝ G₀ (Ψ z')).comp (fderiv ℝ Ψ z) +
          (fderiv ℝ G₀ (Ψ z')).comp (fderiv ℝ Ψ z - fderiv ℝ Ψ z') := by
        ext v; simp
      rw [e]
      have k1 : ‖(fderiv ℝ G₀ (Ψ z) - fderiv ℝ G₀ (Ψ z')).comp (fderiv ℝ Ψ z)‖ ≤
          a₂ * A * A * ‖z - z'‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 := hGL.dist_le_mul (Ψ z) (Ψ z')
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ ha₂0] at h1
        have h2 := hΨL.dist_le_mul z z'
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hA0] at h2
        have h3 : ‖fderiv ℝ G₀ (Ψ z) - fderiv ℝ G₀ (Ψ z')‖ ≤ a₂ * (A * ‖z - z'‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 ha₂0)
        calc ‖fderiv ℝ G₀ (Ψ z) - fderiv ℝ G₀ (Ψ z')‖ * ‖fderiv ℝ Ψ z‖
            ≤ (a₂ * (A * ‖z - z'‖)) * A := mul_le_mul h3 (hA z) (norm_nonneg _) (by positivity)
          _ = a₂ * A * A * ‖z - z'‖ := by ring
      have k2 : ‖(fderiv ℝ G₀ (Ψ z')).comp (fderiv ℝ Ψ z - fderiv ℝ Ψ z')‖ ≤
          a₁ * L * ‖z - z'‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 := hΨ'L.dist_le_mul z z'
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0] at h1
        calc ‖fderiv ℝ G₀ (Ψ z')‖ * ‖fderiv ℝ Ψ z - fderiv ℝ Ψ z'‖
            ≤ a₁ * (L * ‖z - z'‖) := mul_le_mul (ha₁ _) h1 (norm_nonneg _) ha₁0
          _ = a₁ * L * ‖z - z'‖ := by ring
      refine (norm_add_le _ _).trans ?_
      nlinarith
    rw [hd]
    have := norm_fderiv_le_of_lipschitz ℝ hHL (x₀ := z)
    rwa [Real.coe_toNNReal _ hK] at this

theorem exists_bound_contDiff_two_compactSupport {G₀ : X → ℝ} (hG : ContDiff ℝ 2 G₀)
    (hs : HasCompactSupport G₀) :
    ∃ a₀ a₁ a₂ : ℝ, (∀ z, ‖G₀ z‖ ≤ a₀) ∧ (∀ z, ‖fderiv ℝ G₀ z‖ ≤ a₁) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ G₀) z‖ ≤ a₂ := by
  obtain ⟨a₀, h₀⟩ := hG.continuous.bounded_above_of_compact_support hs
  obtain ⟨a₁, h₁⟩ := (hG.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hs.fderiv ℝ)
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G₀) := hG.fderiv_right (m := 1) (by norm_num)
  obtain ⟨a₂, h₂⟩ := (hG1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    ((hs.fderiv ℝ).fderiv ℝ)
  exact ⟨a₀, a₁, a₂, h₀, h₁, h₂⟩

end Compose


section Density

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ℱ : Filtration ℝ mΩ}

set_option maxHeartbeats 1000000 in
/-- **Phase derivatives of `G_N = E_W[G₀ ∘ Ψ_η]`, orders one and two** (the corresponding source passage; A37 item 3).
For a `C²` compactly supported initial density `G₀` (the smooth mollified launch `f_{0,j}`, the corresponding source passage),
the `C²` field `E` (e.g. `E_j`) and the regularized auxiliary system at fixed `N, ζ`, the expected
transported density `z ↦ ∫ G₀(Ψ_η z) dP` is `C²`; its first and second phase derivatives are the
expectations of the chain-rule derivatives, and are bounded uniformly in `z`. -/
theorem zetaAux_density_C2 [IsProbabilityMeasure P] {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) (ν : ℝ) {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀)
    (hG₀s : HasCompactSupport G₀) {T t : ℝ} (ht : t ∈ Icc 0 T) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ η y, Ψ η (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s η) y t) = y)
    (hjm : Measurable fun p : Ω × PS N => Ψ p.1 p.2) :
    ∃ M₁ M₂ : ℝ, ContDiff ℝ 2 (fun z => ∫ η, G₀ (Ψ η z) ∂P) ∧
      (∀ z, ‖fderiv ℝ (fun z => ∫ η, G₀ (Ψ η z) ∂P) z‖ ≤ M₁) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => ∫ η, G₀ (Ψ η z) ∂P)) z‖ ≤ M₂) ∧
      (∀ z, fderiv ℝ (fun z => ∫ η, G₀ (Ψ η z) ∂P) z =
        ∫ η, (fderiv ℝ G₀ (Ψ η z)).comp (fderiv ℝ (fun z => Ψ η z) z) ∂P) := by
  obtain ⟨B₁, B₂, hB⟩ := exists_zetaAux_Psi_C2 hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ N T
  obtain ⟨a₀, a₁, a₂, h₀, h₁, h₂⟩ := exists_bound_contDiff_two_compactSupport hG₀ hG₀s
  have hper : ∀ η, ContDiff ℝ 2 (fun z => Ψ η z) ∧
      (∀ z, ‖fderiv ℝ (fun z => Ψ η z) z‖ ≤ Real.exp (B₁ * t)) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Ψ η z)) z‖ ≤ B₂ * t * Real.exp (3 * B₁ * t) := fun η =>
    hB (hW'.cont η) (hW'.zero η) ht (Ψ η) (hΨ η)
  have hcomp := fun η => contDiff_two_comp_bounds (hper η).1 hG₀ (hper η).2.1 (hper η).2.2 h₁ h₂
  have hmeas : Measurable fun p : Ω × PS N => G₀ (Ψ p.1 p.2) := hG₀.continuous.measurable.comp hjm
  obtain ⟨c1, c2, c3, c4, c5⟩ := expect_contDiff_two (P := P) hmeas (fun η => (hcomp η).1)
    (M₀ := a₀) (M₁ := a₁ * Real.exp (B₁ * t))
    (M₂ := a₂ * Real.exp (B₁ * t) * Real.exp (B₁ * t) + a₁ * (B₂ * t * Real.exp (3 * B₁ * t)))
    (fun η z => h₀ _) (fun η z => (hcomp η).2.1 z) (fun η z => (hcomp η).2.2 z)
  refine ⟨_, _, c1, c4, c5, fun z => ?_⟩
  rw [c2 z]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  exact fderiv_comp z ((hG₀.differentiable (by norm_num)) _) (((hper η).1.differentiable
    (by norm_num)) z)

end Density

end TerminalFieldCoulomb.Hierarchy
