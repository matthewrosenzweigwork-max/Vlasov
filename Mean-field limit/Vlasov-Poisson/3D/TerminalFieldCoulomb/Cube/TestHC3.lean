import Mathlib
import TerminalFieldCoulomb.Prescribed.TestC2
import TerminalFieldCoulomb.Cube.CLMEvalC2

/-!
# `C³` packaging of the registered cube test `h = K_a^ℓ(x - ·)` (A57 item 3; the corresponding source passage, the corresponding source passage)

`testH_C3`: the test `h` (the corresponding source passage) is `C³` with `|h| ≤ C a⁻²`, `‖Dh‖ ≤ C a⁻³`, `‖D²h‖ ≤ C a⁻⁴`,
`‖D³h‖ ≤ C a⁻⁵`, with `C` depending only on the mollifier and chosen before `a, x, ℓ`.  It reads
off `norm_iteratedFDeriv_testH_le` (all orders) and `exists_bound_iteratedFDeriv_kernelSmooth`
at orders `0, 1, 2, 3`, exactly as `testH_C2` does for orders `0, 1, 2`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function
open scoped ContDiff
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

variable {ψ : Space → ℝ}

set_option maxSynthPendingDepth 4 in
/-- **`C³` packaging of `h = K_a^ℓ(x - ·)`** with bounded `D⁰h … D³h`. -/
theorem testH_C3 (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ (x : Space) (ℓ : Fin 3),
      ContDiff ℝ 3 (testH ψ a x ℓ) ∧ (∀ z, |testH ψ a x ℓ z| ≤ C * (a ^ 2)⁻¹) ∧
      (∀ z, ‖fderiv ℝ (testH ψ a x ℓ) z‖ ≤ C * (a ^ 3)⁻¹) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (testH ψ a x ℓ)) z‖ ≤ C * (a ^ 4)⁻¹) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (testH ψ a x ℓ))) z‖ ≤ C * (a ^ 5)⁻¹ := by
  obtain ⟨C0, hC0, h0⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 0
  obtain ⟨C1, hC1, h1⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 1
  obtain ⟨C2, hC2, h2⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 2
  obtain ⟨C3, hC3, h3⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 3
  refine ⟨C0 + C1 + C2 + C3, by positivity, fun a ha x ℓ => ?_⟩
  have hbd : ∀ (j : ℕ) (Cj : ℝ), 0 ≤ Cj → (∀ y : Space,
      ‖iteratedFDeriv ℝ j (kernelSmooth ψ a) y‖ ≤ Cj * ((max ‖y‖ a) ^ (2 + j))⁻¹) →
      Cj ≤ C0 + C1 + C2 + C3 → ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (testH ψ a x ℓ) z‖ ≤ (C0 + C1 + C2 + C3) * (a ^ (2 + j))⁻¹ := by
    intro j Cj hCj hj hle z
    refine (norm_iteratedFDeriv_testH_le hψ ha x ℓ j z).trans ((hj _).trans ?_)
    have hinv : ((max ‖x - z.pos‖ a) ^ (2 + j))⁻¹ ≤ (a ^ (2 + j))⁻¹ :=
      inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le (le_max_right _ _) _)
    have : 0 ≤ ((max ‖x - z.pos‖ a) ^ (2 + j))⁻¹ := by
      have : 0 < max ‖x - z.pos‖ a := lt_max_of_lt_right ha
      positivity
    calc Cj * ((max ‖x - z.pos‖ a) ^ (2 + j))⁻¹ ≤ Cj * (a ^ (2 + j))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hCj
      _ ≤ (C0 + C1 + C2 + C3) * (a ^ (2 + j))⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hK : ContDiff ℝ ∞ (kernelSmooth ψ a) := hψ.contDiff_kernelSmooth ha
  refine ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [testH_eq]
    exact ((EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).contDiff.comp
      ((hK.comp (contDiff_id.add contDiff_const)).comp
        (-posL : Phase →L[ℝ] Space).contDiff)).of_le (WithTop.coe_le_coe.2 le_top)
  · have := hbd 0 C0 hC0 (h0 a ha) (by linarith) z
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · have := hbd 1 C1 hC1 (h1 a ha) (by linarith) z
    rwa [norm_iteratedFDeriv_one] at this
  · have := hbd 2 C2 hC2 (h2 a ha) (by linarith) z
    rwa [← norm_fderiv_fderiv_eq] at this
  · have := hbd 3 C3 hC3 (h3 a ha) (by linarith) z
    rwa [← norm_fderiv_fderiv_fderiv_eq_iter] at this

end TerminalFieldCoulomb.Cube
