import Mathlib
import TerminalFieldCoulomb.Cube.OperatorNonexc

/-!
# `cube_operator` (manuscript the corresponding source passage)

Source: "Combining these inequalities yields, at nonexceptional `s`,
`‖T_{s,t}c‖_p ≤ C_T p (t-s)(‖D_s‖_p + a²)` (cube:operator).  On exceptional times use the same
positive-measure estimate with `A_{s,t} ≤ C a⁻³` and `|cᵢ| ≤ 2b`.  This bounds the norm by
`C_T p a⁻³ b`, uniformly in `s, t`."

`cube_operator` is the conjunction of `cube_operator_nonexceptional` (nonexceptional in the sense of
`cube_occupation`, predicate consumed verbatim) and `cube_operator_exceptional_of_le_one` (no
occupation hypothesis at all, so it holds at every `s`, in particular the exceptional ones), with
one constant `C_T`, the same data: `E = clampField 1 f T` (`= K * ρ` on `[0,T]`) in the clip, the
prescribed flow and the occupation predicate; `ψ = selfConv φ`; `θ = φ`; `Zᵢ = (Xᵢ, Vᵢ)`;
`cᵢ = clipTerm` at time `s`; every `p ≥ 2`.

Instantiation (A118): `a = aC N (ν N)`, noise level `ν N`, `b = fun _ => bC N (ν N)`; the field
bounds `ME`, `BE₁` that `cube_occupation` needs for `E = clampField 1 f T` are the ones of
`vpField_isC1SpaceField`, fixed before `ν` and `𝓕`.

Constant scope: `C_T` depends on `(f, φ, ξ, T, C₁)`, chosen before the probability data, `ν`, `a`,
`s`, `t`, `b`, `N`, the phases and `p`.  `C₁` is universally quantified; with `cube_occupation`'s
`C₁` (scope `(f₀, φ, Lx, T, ME)`) this is the source scope `(f₀, φ, ξ, Lx, T, ME)`.  The
exceptional bound carries the extra factor `t - s ≤ T` (stronger) and needs `a ≤ 1`, `b(s) > 0`
(true for `a = aC`, `b = bC` in the regime of the section).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

universe u

/-- **`cube_operator`** (the corresponding source passage).  For the VP solution `f`, `φ` radial supported in
`B_{1/2}`, `ξ`, `T` and `C₁` fixed first, there is `C_T ≥ 0` such that for every Brownian `Bm`,
`ν`, `a > 0`, `0 ≤ s ≤ t ≤ T`, `b`, `N`, phases `(Xᵢ, Vᵢ)` at time `s` and `p ≥ 2`:
* (cube:operator) if `s` is nonexceptional in the sense of `cube_occupation`,
  `‖T_{s,t}c‖_p ≤ C_T p (t-s)(‖D_s‖_p + a²)`;
* (exceptional times) if `a ≤ 1` and `b(s) > 0`, `‖T_{s,t}c‖_p ≤ C_T p (t-s) a⁻³ b(s)`. -/
theorem cube_operator {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (T C₁ : ℝ) :
    ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ a : ℝ, 0 < a → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (b : ℝ → ℝ) (N : ℕ)
      (X V : Fin N → Space), ∀ p : ℝ, 2 ≤ p →
      ((¬ ∃ x : Space,
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s t φ a x (X i, V i) ∨
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s s φ a x (X i, V i)) →
        eLpNorm (rieszTVec P Bm ν (clampField 1 f T) φ a s t N
            (fun i => WithLp.toLp 2 (X i, V i))
            (fun i => clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s X i))
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (CT * p * (t - s)) *
            (eLpNorm (cubeSignedD φ a N X (spatialDensity f s)) (ENNReal.ofReal p) volume +
              ENNReal.ofReal (a ^ 2))) ∧
      (a ≤ 1 → 0 < b s →
        eLpNorm (rieszTVec P Bm ν (clampField 1 f T) φ a s t N
            (fun i => WithLp.toLp 2 (X i, V i))
            (fun i => clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s X i))
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (CT * p * (t - s) * (a ^ 3)⁻¹ * b s)) := by
  obtain ⟨C1, hC1, h1⟩ := cube_operator_nonexceptional.{u} hf hfs hφ hφs hξ T C₁
  obtain ⟨C2, hC2, h2⟩ := cube_operator_exceptional_of_le_one.{u} hf hfs hφ hξ T
  refine ⟨max C1 C2, le_max_of_le_left hC1, ?_⟩
  intro Ω _ P _ Bm hB ν a ha s t hs hst htT b N X V p hp
  have hp0 : 0 ≤ p := by linarith
  have hts : 0 ≤ t - s := by linarith
  refine ⟨fun hne => ?_, fun ha1 hb => ?_⟩
  · refine (h1 P Bm hB ν a ha s t hs hst htT b N X V hne p hp).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (h2 P Bm ν hB.1 hB.ae_continuous a ha ha1 s t hs hst htT b hb N
      (fun i => WithLp.toLp 2 (X i, V i)) (selfConv φ) p hp).trans ?_
    have : 0 ≤ (a ^ 3)⁻¹ := by positivity
    gcongr
    exact le_max_right _ _

end TerminalFieldCoulomb.Cube
