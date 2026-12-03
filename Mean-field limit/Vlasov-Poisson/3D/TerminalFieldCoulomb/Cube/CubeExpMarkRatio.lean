import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqFamily
import TerminalFieldCoulomb.Cube.Parameters

/-!
# The cube exponential mark is bounded above and below (A84 5c, i0c; the corresponding source passage)

`cubeExpMark_two_sided_le`: `|g| ≤ A`, `|m| ≤ A`, `|d| A ≤ δ` give `e^{-2δ} ≤ e^{d(g-m)} ≤ e^{2δ}`.
`cubeExpMark_ratio_le`: for the concrete profile `cubeGp` and `m₀ = ∫ f₀ u(0)`, with
`C_h` from `testH_C2` (before `a`): `e^{-2δ} ≤ w ≤ e^{2δ}` whenever `|d| C_h a⁻² ≤ δ`.
`cubeExpMark_ratio_le_cube`: at the cube scales `|d| a⁻² = e^{-7L/8}`, `δ = C_h e^{-7L/8}`,
the source's `w ≤ e^{2 C_h e^{-7L/8}}` (and `≥ e^{-2 C_h e^{-7L/8}}`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential
  TerminalFieldCoulomb.Prescribed

universe u

/-- Two-sided bound for `e^{d(g-m)}` from `|g| ≤ A`, `|m| ≤ A`, `|d| A ≤ δ`. -/
theorem cubeExpMark_two_sided_le {X : Type*} {g : ℝ → X → ℝ} {d m A δ : ℝ} {s : ℝ} {z : X}
    (hg : |g s z| ≤ A) (hm : |m| ≤ A) (hd : |d| * A ≤ δ) :
    Real.exp (-(2 * δ)) ≤ cubeExpMark d m g s z ∧ cubeExpMark d m g s z ≤ Real.exp (2 * δ) := by
  have h1 : |g s z - m| ≤ 2 * A := (abs_sub _ _).trans (by linarith)
  have h2 : |d * (g s z - m)| ≤ 2 * δ := by
    rw [abs_mul]
    calc |d| * |g s z - m| ≤ |d| * (2 * A) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ 2 * δ := by linarith
  rw [abs_le] at h2
  exact ⟨Real.exp_le_exp.2 h2.1, Real.exp_le_exp.2 h2.2⟩

/-- `|∫ f₀ u| ≤ A` for an admissible density `f₀` and continuous `u` with `|u| ≤ A`. -/
theorem abs_integral_f0_mul_le {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {u : Phase → ℝ}
    (hu : Continuous u) {A : ℝ} (hA : ∀ z, |u z| ≤ A) : |∫ y, f₀ y * u y| ≤ A := by
  obtain ⟨h0, h1, hc, hint⟩ := hf₀
  have hfi : Integrable f₀ := h1.continuous.integrable_of_hasCompactSupport hc
  have hui : Integrable (fun z => f₀ z * u z) := by
    refine Integrable.mono' (hfi.norm.mul_const A) (h1.continuous.mul hu).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    exact mul_le_mul_of_nonneg_left (hA z) (h0 z)
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ y, |f₀ y * u y| ≤ ∫ y, f₀ y * A := by
        refine integral_mono hui.abs (hfi.mul_const A) fun z => ?_
        rw [abs_mul, abs_of_nonneg (h0 z)]
        exact mul_le_mul_of_nonneg_left (hA z) (h0 z)
    _ = A := by rw [integral_mul_const, hint, one_mul]

/-- **i0c** `cubeExpMark_ratio_le`: the mark `w = e^{d(u-m₀)}` of the concrete cube profile
`u = cubeGp` satisfies `e^{-2δ} ≤ w ≤ e^{2δ}` uniformly in `(s, z)` whenever `|d| C_h a⁻² ≤ δ`
(the corresponding source passage, "`w` is bounded above and below uniformly"). `C_h` depends only on `χ`. -/
theorem cubeExpMark_ratio_le {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {χ : Space → ℝ}
    (hχ : IsRadialMollifier χ) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ (ν : ℝ)
      (ρ : Space → ℝ) (E : ℝ → Space → Space), IsLipSpaceField (spaceMollify ρ E) →
      ∀ a : ℝ, 0 < a → ∀ (t : ℝ) (x : Space) (ℓ : Fin 3) (d m0 δ : ℝ),
        |d| * (Ch * (a ^ 2)⁻¹) ≤ δ →
        m0 = ∫ y, f₀ y * presTransition P Bm ν (spaceMollify ρ E) 0 t (testH χ a x ℓ) y →
        ∀ (s : ℝ) (z : Phase1),
          Real.exp (-(2 * δ)) ≤ cubeExpMark d m0 (cubeGp P Bm ν ρ E χ a x ℓ t) s z ∧
          cubeExpMark d m0 (cubeGp P Bm ν ρ E χ a x ℓ t) s z ≤ Real.exp (2 * δ) := by
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hχ
  refine ⟨Ch, hCh0, ?_⟩
  intro Ω _ P _ Bm hBm ν ρ E hE a ha t x ℓ d m0 δ hd hm0 s z
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  have hub : ∀ s' (z' : Phase), |presTransition P Bm ν (spaceMollify ρ E) s' t (testH χ a x ℓ) z'| ≤
      Ch * (a ^ 2)⁻¹ := fun s' z' => by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => testH χ a x ℓ (presFlow (spaceMollify ρ E) (noisePath Bm ν ω) s' z' t))
      (C := Ch * (a ^ 2)⁻¹)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb0 _)
    simpa [presTransition] using this
  have hm : |m0| ≤ Ch * (a ^ 2)⁻¹ := by
    rw [hm0]
    exact abs_integral_f0_mul_le hf₀
      (continuous_presTransition_initial hBm ν hE hCh2.continuous hb0 0 t) (hub 0)
  exact cubeExpMark_two_sided_le (g := cubeGp P Bm ν ρ E χ a x ℓ t) (hub s _) hm hd

/-- **i0c at the cube scales** (the corresponding source passage): `a = aC N ν`, `d = ± dC N ν`, `|d| a⁻² = e^{-7L/8}`:
`e^{-2 C_h e^{-7L/8}} ≤ w ≤ e^{2 C_h e^{-7L/8}}`. -/
theorem cubeExpMark_ratio_le_cube {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {χ : Space → ℝ}
    (hχ : IsRadialMollifier χ) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ (N : ℕ) (ν : ℝ),
      1 ≤ N → ∀ (ρ : Space → ℝ) (E : ℝ → Space → Space), IsLipSpaceField (spaceMollify ρ E) →
      ∀ (t : ℝ) (x : Space) (ℓ : Fin 3) (d m0 : ℝ), (d = dC N ν ∨ d = -dC N ν) →
        m0 = ∫ y, f₀ y * presTransition P Bm ν (spaceMollify ρ E) 0 t (testH χ (aC N ν) x ℓ) y →
        ∀ (s : ℝ) (z : Phase1),
          Real.exp (-(2 * (Ch * Real.exp (-(7 * Lc N ν / 8))))) ≤
            cubeExpMark d m0 (cubeGp P Bm ν ρ E χ (aC N ν) x ℓ t) s z ∧
          cubeExpMark d m0 (cubeGp P Bm ν ρ E χ (aC N ν) x ℓ t) s z ≤
            Real.exp (2 * (Ch * Real.exp (-(7 * Lc N ν / 8)))) := by
  obtain ⟨Ch, hCh0, H⟩ := cubeExpMark_ratio_le.{u} hf₀ hχ
  refine ⟨Ch, hCh0, ?_⟩
  intro Ω _ P _ Bm hBm N ν hN ρ E hE t x ℓ d m0 hd hm0 s z
  refine H P Bm hBm ν ρ E hE (aC N ν) (aC_pos hN) t x ℓ d m0
    (Ch * Real.exp (-(7 * Lc N ν / 8))) ?_ hm0 s z
  have := abs_d_mul_inv_sq (N := N) (ν := ν) hN hd
  calc |d| * (Ch * (aC N ν ^ 2)⁻¹) = Ch * (|d| * (aC N ν ^ 2)⁻¹) := by ring
    _ ≤ Ch * Real.exp (-(7 * Lc N ν / 8)) := le_of_eq (by rw [this])

end TerminalFieldCoulomb.Cube
