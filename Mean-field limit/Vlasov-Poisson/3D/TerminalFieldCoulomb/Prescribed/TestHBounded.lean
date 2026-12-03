import Mathlib
import TerminalFieldCoulomb.Prescribed.TestC2

/-!
# Continuity and boundedness of the terminal tests at fixed `a` (advisory A27)

`h = K_a^ℓ(x - ·)` (the corresponding source passage) and `e^{d h}` (the corresponding source passage) are continuous and bounded on phase space at
every fixed `a > 0`; read off from `testH_C2`.
-/

namespace TerminalFieldCoulomb.Prescribed

open TerminalFieldCoulomb.Potential

variable {ψ : Space → ℝ}

theorem testH_continuous_bounded (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space)
    (ℓ : Fin 3) :
    Continuous (testH ψ a x ℓ) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |testH ψ a x ℓ z| ≤ M := by
  obtain ⟨C, hC, h⟩ := testH_C2 hψ
  obtain ⟨hc, hb, -, -⟩ := h a ha x ℓ
  exact ⟨hc.continuous, C * (a ^ 2)⁻¹, by positivity, hb⟩

theorem expTestH_continuous_bounded (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space)
    (ℓ : Fin 3) (d : ℝ) :
    Continuous (fun z => Real.exp (d * testH ψ a x ℓ z)) ∧
      ∃ M : ℝ, ∀ z, 0 < Real.exp (d * testH ψ a x ℓ z) ∧ Real.exp (d * testH ψ a x ℓ z) ≤ M := by
  obtain ⟨hc, M, hM, hb⟩ := testH_continuous_bounded hψ ha x ℓ
  refine ⟨Real.continuous_exp.comp (continuous_const.mul hc), Real.exp (|d| * M),
    fun z => ⟨Real.exp_pos _, Real.exp_le_exp.2 ?_⟩⟩
  calc d * testH ψ a x ℓ z ≤ |d * testH ψ a x ℓ z| := le_abs_self _
    _ = |d| * |testH ψ a x ℓ z| := abs_mul _ _
    _ ≤ |d| * M := mul_le_mul_of_nonneg_left (hb z) (abs_nonneg d)

end TerminalFieldCoulomb.Prescribed
