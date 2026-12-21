module

public import KineticRiesz.Impl.LaneA.LemEstFieldLip

/-!
# lem:est LE-8f-2 (author A): field gap against a reference density, for an arbitrary flow family

Generic form of `LemEstFieldLip.compField_gap_lip` (LE-9b 2d). The IsCompFlow hypothesis is replaced by the
facts used from it: measurability, nonnegativity, a sup bound and a support radius of the densities
`compDens f₀ Y j t`. The flows of LE-8c satisfy these facts. Output: the sup bound and the Lipschitz bound of the
field gap `compField(Y)_t - (∑ ω) E^{f_t}` in terms of the density gap data `A` (sup), `ℓ` (Lipschitz) and `R`
(support). Workers/A/notes/LE8_ROUTE.txt, 8f-2.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicField

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- **LE-8f-2.** Sup and Lipschitz bounds of the field gap for an arbitrary flow family. -/
theorem field_gap_gen (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    (f₀ : Phase d → ℝ) (Y : Fin n → ℝ → ℝ → Phase d → Phase d) (ω : Fin n → ℝ) (t : ℝ)
    {ft : Phase d → ℝ} (hftm : Measurable ft) (hft0 : ∀ y, 0 ≤ ft y) {Bμ Rμ A ℓ R : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hmeas : ∀ j, Measurable (compDens f₀ Y j t)) (hμ0 : ∀ j y, 0 ≤ compDens f₀ Y j t y)
    (hBb : ∀ j y, |compDens f₀ Y j t y| ≤ Bμ) (hBR : ∀ j y, compDens f₀ Y j t y ≠ 0 → ‖y‖ ≤ Rμ)
    (hA : ∀ j y, |compDens f₀ Y j t y - ft y| ≤ A)
    (hR : ∀ j y, compDens f₀ Y j t y - ft y ≠ 0 → ‖y‖ ≤ R)
    (hℓ : ∀ j y y', |(compDens f₀ Y j t y - ft y) - (compDens f₀ Y j t y' - ft y')| ≤ ℓ * ‖y - y'‖) :
    (∀ x : Pos d, ‖compField s f₀ ω Y t x - (∑ j, ω j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas ft)‖ ≤
      (∑ j, |ω j|) * (A * fieldConst d s R)) ∧
    ∀ x x' : Pos d,
      ‖(compField s f₀ ω Y t x - (∑ j, ω j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas ft)) -
          (compField s f₀ ω Y t x' - (∑ j, ω j) • ∫ y, rieszForce s (x' - y.1) ∂(densMeas ft))‖ ≤
        (∑ j, |ω j|) * ((ℓ * fieldConst d s (R + 1) + 2 * A * fieldConst d s R) * ‖x - x'‖) := by
  have hone : ∀ j (z : Pos d), ∫ y, rieszForce s (z - y.1) ∂(densMeas (compDens f₀ Y j t)) -
      ∫ y, rieszForce s (z - y.1) ∂(densMeas ft) =
      ∫ y : Phase d, (compDens f₀ Y j t y - ft y) • rieszForce s (z - y.1) := by
    intro j z
    rw [LaneF.integral_densMeas_kernel (hmeas j), LaneF.integral_densMeas_kernel hftm]
    have hR' : ∀ y, ft y ≠ 0 → ‖y‖ ≤ max Rμ R := by
      intro y hy
      by_cases hμ : compDens f₀ Y j t y = 0
      · exact (hR j y (by rw [hμ, zero_sub, neg_ne_zero]; exact hy)).trans (le_max_right _ _)
      · exact (hBR j y hμ).trans (le_max_left _ _)
    have hAf : ∀ y, |ft y| ≤ |Bμ| + A := fun y => by
      have h1 := hA j y
      have h2 := (hBb j y).trans (le_abs_self Bμ)
      calc |ft y| = |compDens f₀ Y j t y - (compDens f₀ Y j t y - ft y)| := by rw [sub_sub_cancel]
        _ ≤ |compDens f₀ Y j t y| + |compDens f₀ Y j t y - ft y| := abs_sub _ _
        _ ≤ |Bμ| + A := add_le_add h2 h1
    have i1 := integrable_phase_kernel hd hs0 hsd (hmeas j) (fun y => (hBb j y).trans (le_abs_self Bμ))
      (fun y hy => (hBR j y hy).trans (le_max_left Rμ R)) z
    have i2 := integrable_phase_kernel hd hs0 hsd hftm hAf hR' z
    simp only [max_eq_left (hμ0 j _), max_eq_left (hft0 _)]
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun y => (sub_smul _ _ _).symm)
  have hgap : ∀ z : Pos d, compField s f₀ ω Y t z - (∑ j, ω j) • ∫ y, rieszForce s (z - y.1) ∂(densMeas ft) =
      ∑ j, ω j • ∫ y : Phase d, (compDens f₀ Y j t y - ft y) • rieszForce s (z - y.1) := by
    intro z
    unfold compField
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub, hone]
  refine ⟨fun x => ?_, fun x x' => ?_⟩
  · rw [hgap]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_integral_phase_kernel_le hd hs0 hsd (hA j) (hR j) x)
      (abs_nonneg _)
  · rw [hgap, hgap, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact LemEstFieldLip.kernel_integral_lip hd hs0 hsd (g := fun y => compDens f₀ Y j t y - ft y)
      ((hmeas j).sub hftm) hℓ0 (hA j) (hR j) (hℓ j) x x'

end KineticRiesz.Impl.LaneA.LemEstPicField
