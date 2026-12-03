import Mathlib
import TerminalFieldCoulomb.Cube.CubeMarkVel
import TerminalFieldCoulomb.Cube.CubeGpDeriv
import TerminalFieldCoulomb.Cube.CubePresFlowLq
import TerminalFieldCoulomb.Cube.CubeExpMarkRatio
import TerminalFieldCoulomb.Cube.CubeMarkConcrete

/-!
# Estimates of the cube mark at one time (5c item i7, items 1--6; the corresponding source passage--the corresponding source passage)

`cube_mark_estimates`: for fixed `f₀`, `ψ`, `T`, `M`, `B`, constants `C_G, C_P, Ch ≥ 0` chosen before
`Ω₂, P₂, Bm, ν, ρ, E, a, t, x, ℓ, d, u, q`, such that for the cube mark `w = e^{d(g-m₀)}`,
`g = cubeGp`, `S = cubeExpSrc`, at `u ∈ [0,t]`, `a ∈ (0,1)`, `|d| Ch a⁻² ≤ 1`, `q > 1`,
`p = q/(q-1)`, `τ = t - u`:

* `0 ≤ w ≤ e²` (`C_w = e²`);
* `|∂_v g| ≤ C_G τ a⁻³` componentwise, hence `|∇_u w| ≤ |d| e² C_G τ a⁻³` (`A₁`);
* `‖∇_u w‖_{L^p(σ)} ≤ |d| e² C_P τ a^{-3/q} log(2/a)` (`D`);
* `‖S‖_{L^p(σ)} ≤ ν d² e² C_P τ² a^{-3-3/q} log(2/a)` (`D_S`), `S ≥ 0` measurable.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Potential

universe u

theorem holderConjugate_div_sub_one {q : ℝ} (hq : 1 < q) : (q / (q - 1)).HolderConjugate q :=
  (Real.HolderConjugate.conjExponent hq).symm

set_option maxHeartbeats 1600000 in
set_option maxSynthPendingDepth 4 in
theorem cube_mark_estimates {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ CG CP Ch : ℝ, 0 ≤ CG ∧ 0 ≤ CP ∧ 0 ≤ Ch ∧
      ∀ {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (Bm : ℝ≥0 → Ω₂ → Space), IsBrownian3 P₂ Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ (ρ : Space → ℝ)
      (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space),
      ContDiff ℝ 2 ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 →
      IsC1SpaceField E DE → (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, 0 < t → ∀ (x : Space) (ℓ : Fin 3) (d m0 : ℝ),
      m0 = ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t (testH ψ a x ℓ) y →
      |d| * (Ch * (a ^ 2)⁻¹) ≤ 1 → ∀ u ∈ Icc 0 t, ∀ q : ℝ, 1 < q →
        HRS.IsC12On t univ (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) ∧
        Continuous (fderiv ℝ (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u)) ∧
        (∀ z, 0 ≤ cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u z ∧
          cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u z ≤ Real.exp 2) ∧
        (∀ (z : Phase1) (c : Space),
          |fderiv ℝ (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) z ((0 : Space), c)| ≤
            CG * (t - u) * (a ^ 3)⁻¹ * ‖c‖) ∧
        (∀ z, velDerivNorm (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u) z ≤
          |d| * Real.exp 2 * (CG * (t - u) * (a ^ 3)⁻¹)) ∧
        (∫⁻ z : Phase, ‖velGradVec (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u)
            (WithLp.ofLp z)‖ₑ ^ (q / (q - 1)) * ENNReal.ofReal (Comparison.sigmaW z) ≤
          ENNReal.ofReal (|d| * Real.exp 2 * (CP * (t - u) * a ^ (-3 / q) * Real.log (2 / a))) ^
            (q / (q - 1))) ∧
        Measurable (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u) ∧
        (∀ z, 0 ≤ cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u z) ∧
        (∫⁻ z : Phase, ‖cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u (WithLp.ofLp z)‖ₑ ^
            (q / (q - 1)) * ENNReal.ofReal (Comparison.sigmaW z) ≤
          ENNReal.ofReal (ν * d ^ 2 * Real.exp 2 *
            (CP * (t - u) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a))) ^ (q / (q - 1))) := by
  obtain ⟨CG, hCG0, hCG⟩ := cubeGp_fderiv_vel_le.{u} (T := T) hf₀ hψ M B hB
  obtain ⟨CP, hCP0, hCP⟩ := cube_prescribed_flow_lq_bounds.{u} (T := T) hf₀ hψ M B hB
  obtain ⟨Ch, hCh0, hCh⟩ := cubeExpMark_ratio_le.{u} hf₀ hψ
  refine ⟨CG, CP, Ch, hCG0, hCP0, hCh0, ?_⟩
  intro Ω₂ _ P₂ _ Bm hBm ν hν ρ E DE hρ hρc hρ0 hρ1 hE hM hDE a ha ha1 t ht ht0 x ℓ d m0 hm0 hd
    u hu q hq
  obtain ⟨m1, m2, m3, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hDE
  obtain ⟨hg12, -, -⟩ := cube_presTransition_mark hψ hρ hρc hρ0 hρ1 hE hM hDE hB ha x ℓ ht0 P₂ Bm
    hBm hν.1
  have hg : HRS.IsC12On t univ (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) := hg12
  have hDg : Continuous (fderiv ℝ (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u)) :=
    isC12On_continuous_fderiv_slice hg hu
  have hrat := hCh P₂ Bm hBm ν ρ E m1.toIsLipSpaceField a ha t x ℓ d m0 1 (by simpa using hd) hm0
  have hw : ∀ z, 0 ≤ cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u z ∧
      cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u z ≤ Real.exp 2 := fun z =>
    ⟨(Real.exp_pos _).le, by simpa using (hrat u z).2⟩
  have hGv := hCG P₂ Bm hBm ν hν ρ E (spaceMollifyDeriv ρ DE) m1 m2 m3 a ha ha1 t ht x ℓ u hu
  have hts : 0 ≤ t - u := by linarith [hu.2]
  have hGvc : ∀ (z : Phase1) (c : Space),
      |fderiv ℝ (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) z ((0 : Space), c)| ≤
        CG * (t - u) * (a ^ 3)⁻¹ * ‖c‖ := fun z c => hGv z c
  have hGv0 : 0 ≤ CG * (t - u) * (a ^ 3)⁻¹ := by positivity
  have hVg : ∀ z, velDerivNorm (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) z ≤ CG * (t - u) * (a ^ 3)⁻¹ :=
    fun z => velDerivNorm_le_of_vel_bound hGv0 (hGvc z)
  have hVw : ∀ z, velDerivNorm (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u) z ≤
      |d| * Real.exp 2 * velDerivNorm (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) z := fun z => by
    rw [velDerivNorm_cubeExpMark hg hu z]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw z).2 (abs_nonneg _))
      (norm_nonneg _)
  have hp0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨hL1, hL2⟩ := hCP P₂ Bm hBm ν hν (spaceMollify ρ E) (spaceMollifyDeriv ρ DE) m1 m2 m3 a ha
    ha1 t ht x ℓ u hu q hq
  have hF : ∀ z : Phase, velDerivNorm (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) (WithLp.ofLp z) ≤
      velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH ψ a x ℓ)) z := fun z =>
    velDerivNorm_comp_toPhaseL_le
      (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH ψ a x ℓ)) (WithLp.ofLp z)
  have hY0 : ∀ z : Phase, 0 ≤ velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t
      (testH ψ a x ℓ)) z := fun z => norm_nonneg _
  have hKd : 0 ≤ |d| * Real.exp 2 := by positivity
  refine ⟨hg, hDg, hw, hGvc, fun z => (hVw z).trans (mul_le_mul_of_nonneg_left (hVg z) hKd), ?_,
    ?_, fun z => ?_, ?_⟩
  · have := lintegral_rpow_mul_le_of_le hp0 hKd (A := fun z : Phase =>
      velDerivNorm (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u) (WithLp.ofLp z))
      (Y := fun z => velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH ψ a x ℓ)) z)
      hY0 (fun z => (hVw _).trans (mul_le_mul_of_nonneg_left (hF z) hKd)) hL1
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, norm_velGradVec]; rfl
    · congr 2
  · have hc : ∀ c : Fin 3, Continuous fun z => fderiv ℝ (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) z
        (velUnit1 c) := fun c => hDg.clm_apply continuous_const
    have hcont : Continuous (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u) := by
      have hgc := isC12On_continuous_slice hg hu
      unfold cubeExpSrc cubeExpMark
      exact (continuous_const.mul (continuous_finsetSum _ fun c _ => (hc c).pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hgc.sub continuous_const)))
    exact hcont.measurable
  · have := hν.1
    unfold cubeExpSrc cubeExpMark
    positivity
  · have hS0 : ∀ z, 0 ≤ cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u z := fun z => by
      have := hν.1
      unfold cubeExpSrc cubeExpMark
      positivity
    have hKS : 0 ≤ ν * d ^ 2 * Real.exp 2 := by have := hν.1; positivity
    have hpt : ∀ z : Phase, cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u (WithLp.ofLp z) ≤
        ν * d ^ 2 * Real.exp 2 * velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t
          (testH ψ a x ℓ)) z ^ 2 := fun z => by
      have hV := pow_le_pow_left₀ (norm_nonneg _) (hF z) 2
      have hs := sum_sq_fderiv_velUnit1 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) (WithLp.ofLp z)
      have hν0 := hν.1
      unfold cubeExpSrc
      rw [hs]
      have h1 := hw (WithLp.ofLp z)
      have hnd : 0 ≤ ν * d ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (mul_le_mul hV h1.2 h1.1 (sq_nonneg _)) hnd
      calc ν * d ^ 2 * velDerivNorm (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) (WithLp.ofLp z) ^ 2 *
            cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u (WithLp.ofLp z)
          = ν * d ^ 2 * (velDerivNorm (cubeGp P₂ Bm ν ρ E ψ a x ℓ t u) (WithLp.ofLp z) ^ 2 *
            cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u (WithLp.ofLp z)) := by ring
        _ ≤ _ := this.trans (le_of_eq (by ring))
    have := lintegral_rpow_mul_le_of_le hp0 hKS (A := fun z : Phase =>
      cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ t) u (WithLp.ofLp z))
      (Y := fun z => velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH ψ a x ℓ)) z ^ 2)
      (fun z => sq_nonneg _) hpt hL2
    refine le_trans (le_of_eq ?_) this
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_eq_ofReal (hS0 _)]; rfl

end TerminalFieldCoulomb.Cube
