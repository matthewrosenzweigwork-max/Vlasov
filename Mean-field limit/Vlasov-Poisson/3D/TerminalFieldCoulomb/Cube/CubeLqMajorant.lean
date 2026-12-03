import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqMajorantAbs
import TerminalFieldCoulomb.Cube.CubeExpMarkedEq

/-!
# The continuous majorant `C · H_k` of the clamped cube fluxes and sources (A75 item 3)

`cube_majorant_bounds`: for a nonnegative integrable family `G` and a `C^{1,2}` profile `g` with
`‖∇g‖ ≤ Bg` on `[0,T]` (the concrete `cubeGp` of `cube_presTransition_mark`), there is a constant
`C ≥ 0` with, for every `r ∈ [0,T]` and almost every `Z_k`,
`‖J_i‖, ‖C_i‖, |S₁|, |S₂|, |S₃| ≤ C · cubeHc k m T G (cubeExpMark d m0 g) r Z`
(the bound `hbd` of `lq_integrated_identity_lqRHS_of_weak` at `Mj = C · H_k`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {ν T d m0 : ℝ} {g : ℝ → Phase1 → ℝ}

set_option maxHeartbeats 1600000 in
/-- **The continuous majorant of the cube fluxes and sources**: see the module docstring. -/
theorem cube_majorant_bounds (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hT : 0 < T) (hν : 0 ≤ ν)
    (hgC : HRS.IsC12On T univ g) {Bg : ℝ}
    (hgB : ∀ s ∈ Icc 0 T, ∀ z, |g s z| ≤ Bg)
    (hDgB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg)
    {G : ℝ → PS (k + m) → ℝ} (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hG0 : ∀ s y, 0 ≤ G s y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖cubeJc ψ ζ a k m T G (cubeExpMark d m0 g) r Z i‖ ≤
          C * cubeHc k m T G (cubeExpMark d m0 g) r Z ∧
        ‖cubeCc ψ ξ a b E k m T G (cubeExpMark d m0 g) r Z i‖ ≤
          C * cubeHc k m T G (cubeExpMark d m0 g) r Z) ∧
      |cubeS1c ψ ζ a k m T G (cubeExpMark d m0 g) r Z| ≤
        C * cubeHc k m T G (cubeExpMark d m0 g) r Z ∧
      |cubeS2c ψ ζ a k m T G (cubeExpMark d m0 g) r Z| ≤
        C * cubeHc k m T G (cubeExpMark d m0 g) r Z ∧
      |cubeS3c ψ ξ a b E d g k m T G (cubeExpMark d m0 g) (cubeExpSrc ν d m0 g) r Z| ≤
        C * cubeHc k m T G (cubeExpMark d m0 g) r Z := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_kLoc hψ hζ ha
  obtain ⟨bB', hbB'⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := b) (s := Icc (0 : ℝ) T)
    hb.continuousOn
  set bB : ℝ := max bB' 0 with hbB
  have hbB0 : 0 ≤ bB := le_max_right _ _
  have hbs : ∀ s ∈ Icc (0 : ℝ) T, b s ≤ bB := fun s hs =>
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hbB' s hs)).trans (le_max_left _ _)
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hDgB 0 ⟨le_rfl, hT.le⟩ 0)
  obtain ⟨B, BS, hwB, hDwB, -, -⟩ := cubeExpMark_bounds hT hν hgC hgB hDgB d m0
  have hwg := isC12On_cubeExpMark (d := d) (m := m0) hT hgC
  set Λ : ℝ := |d| * Bg with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg (abs_nonneg _) hBg0
  set cS : ℝ := ν * d ^ 2 * (3 * Bg ^ 2) with hcS
  have hcS0 : 0 ≤ cS := by positivity
  set C : ℝ := K + 2 * bB + k * Λ * K + m * Λ * K + (2 * k * |d| * bB * Bg + m * cS) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun r hr => ?_⟩
  have hGm : Integrable (G r) := hGi r hr
  have hw0 : ∀ z, 0 ≤ cubeExpMark d m0 g r z := fun z => (Real.exp_pos _).le
  have hwm : Measurable (cubeExpMark d m0 g r) := (isC12On_continuous_slice hwg hr).measurable
  have hDw := isC12On_continuous_fderiv_slice hwg hr
  have hΛw : ∀ z (c : Space), |fderiv ℝ (cubeExpMark d m0 g r) z ((0 : Space), c)| ≤
      Λ * cubeExpMark d m0 g r z * ‖c‖ := fun z c => by
    rw [fderiv_cubeExpMark hgC hr, smul_apply, smul_eq_mul, abs_mul,
      abs_mul, abs_of_nonneg (hw0 z), ← Real.norm_eq_abs]
    have h1 : ‖fderiv ℝ (g r) z ((0 : Space), c)‖ ≤ Bg * ‖c‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hDgB r hr z) (norm_nonneg _)
    calc _ ≤ |d| * cubeExpMark d m0 g r z * (Bg * ‖c‖) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (hw0 z))
      _ = _ := by simp only [hΛ]; ring
  have hSw : ∀ z, |cubeExpSrc ν d m0 g r z| ≤ cS * cubeExpMark d m0 g r z := fun z => by
    unfold cubeExpSrc
    have h3 : ∑ c : Fin 3, (fderiv ℝ (g r) z (velUnit1 c)) ^ 2 ≤ 3 * Bg ^ 2 := by
      calc _ ≤ ∑ _c : Fin 3, Bg ^ 2 := Finset.sum_le_sum fun c _ => by
            have : |fderiv ℝ (g r) z (velUnit1 c)| ≤ Bg := by
              rw [← Real.norm_eq_abs]
              refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
              calc _ ≤ Bg * 1 := mul_le_mul (hDgB r hr z) (norm_velUnit1_le c) (norm_nonneg _) hBg0
                _ = Bg := mul_one _
            exact (sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2).trans le_rfl
        _ = _ := by simp
    have h4 : 0 ≤ ∑ c : Fin 3, (fderiv ℝ (g r) z (velUnit1 c)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν (sq_nonneg d)) h4) (hw0 z))]
    calc _ ≤ ν * d ^ 2 * (3 * Bg ^ 2) * cubeExpMark d m0 g r z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (mul_nonneg hν (sq_nonneg d)))
            (hw0 z)
      _ = _ := by simp only [hcS]
  have hb0 : 0 < b r := hbpos r
  have hbr : b r ≤ bB := hbs r hr
  have hJ := norm_fluxJ_le_ae_all (ψ := ψ) (ζ := ζ) (a := a) (k := k) (m := m) hGm (hG0 r) hwm hw0
    (hwB r hr) hK0 hK
  have hS1 := abs_srcS1_le_ae hψ hζ ha hGm (hG0 r) hwm hDw hw0 (hwB r hr) (hDwB r hr) hΛ0 hK hΛw
  have hS2 := abs_srcS2_le_ae hψ hζ ha hGm (hG0 r) hwm hDw hw0 (hwB r hr) (hDwB r hr) hΛ0 hK hΛw
  have hDS := abs_cubeDiffSrcSym_le_ae hGm (hG0 r) hwm hw0 (hwB r hr) hcS0 hSw
  have hCP := abs_cubeCompSrc_le_of_hDgB (ψ := ψ) (ξ := ξ) (a := a) (b := b) (E := E) hξ hGm
    (hG0 r) hwm hw0 (hwB r hr) hb0 (g := g) (hDgB r hr) d
  have hFC := fun i : Fin k => norm_fluxC_le_ae (ψ := ψ) (ξ := ξ) (a := a) (b := b) (E := E) hξ hGm
    (hG0 r) hwm hw0 (hwB r hr) hb0 i
  have hFC' : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)), ∀ i : Fin k, ‖fluxC ψ ξ a b E r (G r)
      (cubeExpMark d m0 g r) Z i‖ ≤ 2 * b r * markedMarginal k m (G r) (cubeExpMark d m0 g r) Z :=
    ae_all_iff.2 hFC
  filter_upwards [hJ, hS1, hS2, hDS, hCP, hFC'] with Z hJ' hS1' hS2' hDS' hCP' hFC''
  have hH : 0 ≤ markedMarginal k m (G r) (cubeExpMark d m0 g r) Z :=
    markedMarginal_nonneg k m (hG0 r) hw0 Z
  have hrr : tclamp T r = r := tclamp_eq hr
  simp only [cubeJc, cubeCc, cubeS1c, cubeS2c, cubeS3c, cubeS3, cubeHc, hrr]
  have hmk : ∀ c : ℝ, c ≤ C → c * markedMarginal k m (G r) (cubeExpMark d m0 g r) Z ≤
      C * markedMarginal k m (G r) (cubeExpMark d m0 g r) Z := fun c hc =>
    mul_le_mul_of_nonneg_right hc hH
  have n1 : 0 ≤ (k : ℝ) * Λ * K := by positivity
  have n2 : 0 ≤ (m : ℝ) * Λ * K := by positivity
  have n3 : 0 ≤ 2 * (k : ℝ) * |d| * bB * Bg := by positivity
  have n4 : 0 ≤ (m : ℝ) * cS := by positivity
  refine ⟨fun i => ⟨(hJ' i).trans (hmk _ ?_), (hFC'' i).trans (hmk _ ?_)⟩, ?_, ?_, ?_⟩
  · simp only [hC]; linarith
  · have : 2 * b r ≤ 2 * bB := by linarith
    simp only [hC]; linarith
  · refine hS1'.trans (hmk _ ?_)
    simp only [hC]; linarith
  · refine hS2'.trans (hmk _ ?_)
    simp only [hC]; linarith
  · refine (abs_add_le _ _).trans ?_
    have h1 : |cubeCompSrc ψ ξ a b E d g r (G r) (cubeExpMark d m0 g r) Z| ≤
        2 * k * |d| * bB * Bg * markedMarginal k m (G r) (cubeExpMark d m0 g r) Z := by
      refine hCP'.trans ?_
      have : 2 * (k : ℝ) * |d| * b r * Bg ≤ 2 * k * |d| * bB * Bg := by
        have h0 : 0 ≤ 2 * (k : ℝ) * |d| := by positivity
        have := mul_le_mul_of_nonneg_left hbr h0
        nlinarith [this, hBg0]
      exact mul_le_mul_of_nonneg_right this hH
    calc _ ≤ 2 * k * |d| * bB * Bg * markedMarginal k m (G r) (cubeExpMark d m0 g r) Z +
          m * cS * markedMarginal k m (G r) (cubeExpMark d m0 g r) Z := add_le_add h1 hDS'
      _ = (2 * k * |d| * bB * Bg + m * cS) *
          markedMarginal k m (G r) (cubeExpMark d m0 g r) Z := by ring
      _ ≤ _ := hmk _ (by simp only [hC]; linarith)

end TerminalFieldCoulomb.Cube
