import Mathlib
import TerminalFieldCoulomb.Prescribed.PresDuhamelMol
import TerminalFieldCoulomb.Prescribed.TestHBounded
import TerminalFieldCoulomb.Hierarchy.ApproxTransition
import TerminalFieldCoulomb.Hierarchy.ApproxField

/-!
# `pres_duhamel` (supporting estimate, manuscript the corresponding source passage)

For the prescribed process with field `E = K * ρ_{f⁰}` (time-clamped, `clampField 1 f T`, advisory
A4), `h(y) = K_a^ℓ(x - y)` with `K_a = K * χ_a` for any radial mollifier `χ` (in particular
`χ ∈ {φ, ψ}` of the source), and every Brownian motion `B` on any probability space:

`|∫ f₀ P_{0,t} h - ∫ f_t⁰ h| ≤ C_T ν log(2/a)`,

with `C` chosen before `(Ω, P, B, ν, a, t, x, ℓ)` (depending only on `T`, `f`, `χ`), uniformly for
`ν ∈ [0,1]`, `a ∈ (0,1)`, `t ∈ [0,T]`. The proof is the source's: the backward equation for the
mollified field `E_j`, the Duhamel identity `(reference:duhamel)` (`duhamel_hasDerivAt`), the first
variation bound (`norm_fderiv_velIn_le`), the majorant marginal (`pres_flow_volume_majorant_bochner`),
the kernel integrals, and the limit `E_j → E` at fixed `a` (`tendsto_integral_presTransition_approx`,
the the corresponding source passage content).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy

universe u

/-- **`pres_duhamel`** (the corresponding source passage). -/
theorem pres_duhamel {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hf₀ : IsAdmissibleDatum f₀) {χ : Space → ℝ} (hχ : IsRadialMollifier χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, 0 < a → a < 1 →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3),
        |(∫ z, f₀ z * presTransition P Bm ν (clampField 1 f T) 0 t (testH χ a x ℓ) z) -
          ∫ z, f t z * testH χ a x ℓ z| ≤ C * ν * Real.log (2 / a) := by
  obtain ⟨C, hC0, hC⟩ := duhamel_bound_mollified.{u} hT hf hfs hχ
  refine ⟨C, hC0, fun {Ω} _ P _ Bm hBm ν hν a ha ha1 t ht x ℓ => ?_⟩
  obtain ⟨ρ, hρ, -⟩ := exists_isMollifierSeq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmol⟩ := approx_field_convergence hT hf hfs
  obtain ⟨-, hunif, -⟩ := hmol ρ hρ
  obtain ⟨hhc, Mh, -, hMh⟩ := testH_continuous_bounded hχ ha x ℓ
  have hlog0 : 0 ≤ Real.log (2 / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have hint : Integrable f₀ :=
    hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  set A := ∫ z, f t z * testH χ a x ℓ z with hA
  have hlim := ((tendsto_integral_presTransition_approx hT hf hfs hρ hBm ν hhc hMh le_rfl ht.1
    ht.2 hint).sub_const A).abs
  -- the bound for each `ε > 0`
  have hε : ∀ ε : ℝ, 0 < ε → |(∫ z, f₀ z * presTransition P Bm ν (clampField 1 f T) 0 t
      (testH χ a x ℓ) z) - A| ≤ C * (ε + ν) * Real.log (2 / a) := by
    intro ε hε0
    refine le_of_tendsto hlim ?_
    have hev := (Metric.tendstoUniformly_iff.1 hunif) ε hε0
    filter_upwards [hev] with j hj
    have hbd : ∀ r y, ‖clampField 1 f T r y - spaceMollify (ρ j) (clampField 1 f T) r y‖ ≤ ε :=
      fun r y => by
        have := hj (r, y)
        rw [dist_eq_norm] at this
        exact this.le
    have hρj := hC P Bm hBm ν hν a ha ha1 t ht x ℓ (ρ j) (hρ.contDiff j) (hρ.hasCompactSupport j)
      (hρ.nonneg j) (hρ.integral_eq_one j) ε hε0.le hbd
    rw [abs_sub_comm]
    exact hρj
  -- let `ε → 0`
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hK : 0 < C * Real.log (2 / a) + 1 := by positivity
  have := hε (δ / (C * Real.log (2 / a) + 1)) (by positivity)
  refine this.trans ?_
  have e : C * (δ / (C * Real.log (2 / a) + 1) + ν) * Real.log (2 / a) =
      C * ν * Real.log (2 / a) + δ * ((C * Real.log (2 / a)) / (C * Real.log (2 / a) + 1)) := by
    field_simp
    ring
  rw [e]
  have : (C * Real.log (2 / a)) / (C * Real.log (2 / a) + 1) ≤ 1 := by
    rw [div_le_one hK]; linarith
  nlinarith [mul_le_mul_of_nonneg_left this hδ.le]

end TerminalFieldCoulomb.Prescribed
