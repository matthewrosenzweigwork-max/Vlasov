import Mathlib
import TerminalFieldCoulomb.Comparison.PairImpulse
import TerminalFieldCoulomb.Potential.ZetaRegularized
import TerminalFieldCoulomb.Potential.Integrability

/-!
# Instantiation of the Hölder/flux bounds with the actual kernels of `prep_kernel_split`

Both `K_L = kernelLocal ψ a` and the `ζ`-regularized force `K_ζ - K_a` satisfy the hypotheses of
`eq:allflux` / `pair_impulse_direct_holder` (measurable, `‖K x‖ ≤ ‖x‖⁻² 1_{‖x‖<a}` for `x ≠ 0`),
and the `ζ`-regularized potential `G = g*ψ_ζ - g*ψ_a` is smooth and `≥ 0` everywhere, so it is a
valid `G` for `weightP`.
-/

namespace TerminalFieldCoulomb.Comparison

open MeasureTheory
open TerminalFieldCoulomb.Potential

variable {ψ : Space → ℝ}

theorem kernelLocal_hyp (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) :
    Measurable (kernelLocal ψ a) ∧
      ∀ x : Space, x ≠ 0 → ‖kernelLocal ψ a x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0 :=
  ⟨measurable_coulombForce'.sub (hψ.contDiff_kernelSmooth ha).continuous.measurable,
    fun _ hx => hψ.norm_kernelLocal_le_indicator ha hx⟩

theorem zetaKernel_hyp (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ < a) :
    Measurable (fun x => kernelSmooth ψ ζ x - kernelSmooth ψ a x) ∧
      (∀ x : Space, x ≠ 0 →
        ‖kernelSmooth ψ ζ x - kernelSmooth ψ a x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0) :=
  ⟨((hψ.contDiff_kernelSmooth hζ).continuous.sub
      (hψ.contDiff_kernelSmooth (hζ.trans hζa)).continuous).measurable,
    fun x hx => (hψ.zeta_regularized hζ hζa).2.2.1 x hx |>.2⟩

/-- The `ζ`-regularized local potential is continuous, measurable and `≥ 0` everywhere. -/
theorem zetaPotential_hyp (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ < a) :
    Measurable (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) ∧
      ∀ x : Space, 0 ≤ potentialSmooth ψ ζ x - potentialSmooth ψ a x := by
  have h := hψ.zeta_regularized hζ hζa
  have hc : Continuous fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x := h.1.continuous
  exact ⟨hc.measurable, nonneg_of_nonneg_off_zero hc fun x hx => (h.2.1 x hx).1⟩

end TerminalFieldCoulomb.Comparison
