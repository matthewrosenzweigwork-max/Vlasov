import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsSlice
import TerminalFieldCoulomb.Hierarchy.LqTheta

/-!
# Wiring the energy identity at `Θ = Θ_ε` (`hier_smooth_regularity`, the corresponding source passage; A46)

Abstract form: from the integrated identity of `energy_identity_marked'` (for `Θ = thetaEps q ε`,
`C³` and tangent) the time integrand `ellFun … r (e^φ Θ'(e^φ H_r) χ)` is replaced, for each
`r ∈ [0, T]`, by `lqEllAt` with `p₁ = Θ_ε'`, `p₂ = Θ_ε''`, `p_Φ = Φ_{Θ_ε}`, `p_G = G_{Θ_ε}`
(`integral_eq_lqEllAt`, the instantiation of `integral_decomp`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Wire

variable {k : ℕ} {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space}

/-- The slice rewriting: for every `r ∈ [0,T]` the `ℓ_r` of the concrete test function is
`lqEllAt` (for any `C³` `Θ`). -/
theorem ellFun_eq_lqEllAt_slice {T ν : ℝ} (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E))
    {Hf : ℝ → (Fin k → Phase1) → ℝ} {Jf Cf : ℝ → (Fin k → Phase1) → Fin k → Space}
    {Bf : ℝ → (Fin k → Phase1) → ℝ}
    (hH2 : ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (Hf s))
    (hJm : ∀ r ∈ Icc 0 T, ∀ i, Measurable fun Z => Jf r Z i)
    (hCm : ∀ r ∈ Icc 0 T, ∀ i, Measurable fun Z => Cf r Z i)
    (hBm : ∀ r ∈ Icc 0 T, Measurable (Bf r))
    {M : ℝ → (Fin k → Phase1) → ℝ} (hMc : ContinuousOn (uncurry M) (Icc 0 T ×ˢ univ))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jf r Z i‖ ≤ M r Z ∧ ‖Cf r Z i‖ ≤ M r Z) ∧ |Bf r Z| ≤ M r Z)
    {φ χ : (Fin k → Phase1) → ℝ} {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ) (hφ : ContDiff ℝ 2 φ)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    ellFun volume
      (fun r Z => fluxA ν (Hf r) (retField ψ ζ a N E r Z) Z (Jf r Z) (Cf r Z))
      (fun r Z => Bf r Z) r (fun z => Real.exp (φ z) * deriv Θ (Real.exp (φ z) * Hf r z) * χ z) =
    lqEllAt ν φ (Hf r) χ (retField ψ ζ a N E r) (Jf r) (Cf r) (Bf r)
      (deriv Θ) (deriv (deriv Θ)) (thPhi Θ) (thG Θ) := by
  have hMr : Continuous fun Z => |M r Z| :=
    (hMc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun Z => ⟨hr, mem_univ _⟩)).abs
  have hrf : Continuous (retField ψ ζ a N E r : (Fin k → Phase1) → Fin k → Phase1) :=
    (continuous_retField hψ hζ ha hE).comp (continuous_const.prodMk continuous_id)
  unfold ellFun
  exact integral_eq_lqEllAt (ψ' := ψ) (ζ := ζ) (a := a) (N := N) (E := E) (s := r)
    (φ := φ) (H := Hf r) (χ := χ) (Θ := Θ) hΘ hφ ((hH2 r hr).of_le (by norm_num)) hχ hχc ν hrf
    (J := Jf r) (C := Cf r) (B := Bf r) (hJm r hr) (hCm r hr) (hBm r hr) (M := fun Z => |M r Z|)
    hMr ((hbd r hr).mono fun Z hZ => ⟨fun i => ⟨(hZ.1 i).1.trans (le_abs_self _),
      (hZ.1 i).2.trans (le_abs_self _)⟩, hZ.2.trans (le_abs_self _)⟩)

/-- **Wiring at `Θ = Θ_ε`** (abstract form): the per-`ε` integrated identity in `lqEllAt` form. -/
theorem energy_identity_thetaEps_of {T ν : ℝ} (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E))
    {Hf : ℝ → (Fin k → Phase1) → ℝ} {Jf Cf : ℝ → (Fin k → Phase1) → Fin k → Space}
    {Bf : ℝ → (Fin k → Phase1) → ℝ}
    (hH2 : ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (Hf s))
    (hJm : ∀ r ∈ Icc 0 T, ∀ i, Measurable fun Z => Jf r Z i)
    (hCm : ∀ r ∈ Icc 0 T, ∀ i, Measurable fun Z => Cf r Z i)
    (hBm : ∀ r ∈ Icc 0 T, Measurable (Bf r))
    {M : ℝ → (Fin k → Phase1) → ℝ} (hMc : ContinuousOn (uncurry M) (Icc 0 T ×ˢ univ))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jf r Z i‖ ≤ M r Z ∧ ‖Cf r Z i‖ ≤ M r Z) ∧ |Bf r Z| ≤ M r Z)
    {φ χ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) {q ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hid : (∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hf t z)) -
        ∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hf 0 z) =
      ∫ r in Ioc 0 t, ellFun volume
        (fun r Z => fluxA ν (Hf r) (retField ψ ζ a N E r Z) Z (Jf r Z) (Cf r Z))
        (fun r Z => Bf r Z) r
        (fun z => Real.exp (φ z) * deriv (thetaEps q ε) (Real.exp (φ z) * Hf r z) * χ z)) :
    (∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hf t z)) -
        ∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hf 0 z) =
      ∫ r in Ioc 0 t, lqEllAt ν φ (Hf r) χ (retField ψ ζ a N E r) (Jf r) (Cf r) (Bf r)
        (deriv (thetaEps q ε)) (deriv (deriv (thetaEps q ε))) (thPhi (thetaEps q ε))
        (thG (thetaEps q ε)) := by
  rw [hid]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  exact ellFun_eq_lqEllAt_slice (T := T) hψ hζ ha hE hH2 hJm hCm hBm hMc hbd
    (contDiff_thetaEps hε 2) hφ (hχ.of_le (by norm_num)) hχc ⟨hr.1.le, hr.2.trans ht.2⟩

end Wire
end TerminalFieldCoulomb.Hierarchy
