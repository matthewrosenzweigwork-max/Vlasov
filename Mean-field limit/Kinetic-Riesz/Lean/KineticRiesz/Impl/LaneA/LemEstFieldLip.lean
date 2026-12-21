module

public import KineticRiesz.Impl.LaneA.LemEstFieldC2
public import KineticRiesz.Impl.LaneF.FieldUnif

/-!
# lem:est LE-9b, part 2d (author A): Lipschitz bound for the field gap

For a bounded, compactly supported, Lipschitz phase function `g` (`|g| ≤ A`, support in the ball of radius `R`,
Lipschitz constant `ℓ`), the field `x ↦ ∫ g(y) K_s(x - y.1) dy` is Lipschitz with constant
`ℓ · fieldConst d s (R + 1) + 2 A · fieldConst d s R` (translation of the kernel integral for `‖x - x'‖ ≤ 1`,
the sup bound otherwise).

Applied to `g = μ_{j,t} - f_t` (nonnegative densities): the gap `F^Ψ_t - (∑ ω) E^f_t` between the comparison field
and the reference field is Lipschitz with constant `∑ |ω_j| (ℓ fieldConst(R+1) + 2 A fieldConst R)`, where `ℓ`
bounds the Lipschitz constants and `A` the sup of the density gaps, and `R` their supports. The constant depends on
the displayed quantities only (PRD-67 P-2). Route: notes/LE9B_ROUTE.txt, UPDATE (15:00), 9b-2d.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstFieldLip

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

attribute [local instance] LemEstFieldC2.phase_isAddLeftInvariant

/-- **Kernel integral of a Lipschitz phase function is Lipschitz.** -/
theorem kernel_integral_lip (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {g : Phase d → ℝ}
    (hgm : Measurable g) {A ℓ R : ℝ} (hℓ0 : 0 ≤ ℓ) (hA : ∀ y, |g y| ≤ A) (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R)
    (hℓ : ∀ y y', |g y - g y'| ≤ ℓ * ‖y - y'‖) (x x' : Pos d) :
    ‖(∫ y : Phase d, g y • rieszForce s (x - y.1)) - ∫ y : Phase d, g y • rieszForce s (x' - y.1)‖ ≤
      (ℓ * fieldConst d s (R + 1) + 2 * A * fieldConst d s R) * ‖x - x'‖ := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hF0 := fieldConst_nonneg hsd R
  have hF1 := fieldConst_nonneg hsd (R + 1)
  have hn0 : 0 ≤ ‖x - x'‖ := norm_nonneg _
  have hI : ∀ z : Pos d, ‖∫ y : Phase d, g y • rieszForce s (z - y.1)‖ ≤ A * fieldConst d s R :=
    fun z => norm_integral_phase_kernel_le hd hs hsd hA hR z
  rcases le_or_gt ‖x - x'‖ 1 with hle | hgt
  · set h : Pos d := x' - x with hh
    set v : Phase d := (h, 0) with hv
    have hvn : ‖v‖ = ‖x - x'‖ := by
      rw [hv, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), hh, norm_sub_rev]
    have hshift : ∫ y : Phase d, g y • rieszForce s (x' - y.1) =
        ∫ y : Phase d, g (v + y) • rieszForce s (x - y.1) := by
      rw [← integral_add_left_eq_self (fun y : Phase d => g y • rieszForce s (x' - y.1)) v]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Prod.fst_add, hv, hh]
      congr 2
      abel
    have hgv : ∀ y, |g (v + y)| ≤ A := fun y => hA _
    have hRv : ∀ y, g (v + y) ≠ 0 → ‖y‖ ≤ R + 1 := fun y hy => by
      have h1 := hR _ hy
      have h2 : ‖y‖ ≤ ‖v + y‖ + ‖v‖ := by
        calc ‖y‖ = ‖(v + y) - v‖ := by rw [add_sub_cancel_left]
          _ ≤ _ := norm_sub_le _ _
      linarith
    have hR1 : ∀ y, g y ≠ 0 → ‖y‖ ≤ R + 1 := fun y hy => by linarith [hR y hy]
    have i1 := integrable_phase_kernel hd hs hsd hgm hA hR1 x
    have i2 : Integrable (fun y : Phase d => g (v + y) • rieszForce s (x - y.1)) :=
      integrable_phase_kernel hd hs hsd (g := fun y => g (v + y)) (hgm.comp (measurable_const_add v)) hgv hRv x
    rw [hshift, ← integral_sub i1 i2]
    have e : (fun y : Phase d => g y • rieszForce s (x - y.1) - g (v + y) • rieszForce s (x - y.1)) =
        fun y => (g y - g (v + y)) • rieszForce s (x - y.1) :=
      funext fun y => (sub_smul _ _ _).symm
    rw [e]
    have hb : ∀ y, |g y - g (v + y)| ≤ ℓ * ‖x - x'‖ := fun y => by
      refine (hℓ _ _).trans (le_of_eq ?_)
      rw [show y - (v + y) = -v by abel, norm_neg, hvn]
    have hs' : ∀ y, g y - g (v + y) ≠ 0 → ‖y‖ ≤ R + 1 := fun y hy => by
      by_cases h0 : g y = 0
      · exact hRv y (fun h1 => hy (by rw [h0, h1, sub_self]))
      · exact hR1 y h0
    refine (norm_integral_phase_kernel_le hd hs hsd hb hs' x).trans ?_
    have : 0 ≤ 2 * A * fieldConst d s R * ‖x - x'‖ := by positivity
    nlinarith
  · refine (norm_sub_le _ _).trans ?_
    have h1 := hI x
    have h2 := hI x'
    have : 0 ≤ ℓ * fieldConst d s (R + 1) * ‖x - x'‖ := by positivity
    have h3 : A * fieldConst d s R ≤ A * fieldConst d s R * ‖x - x'‖ :=
      le_mul_of_one_le_right (mul_nonneg hA0 hF0) hgt.le
    nlinarith

/-- **LE-9b (2d).** Lipschitz bound for the field gap of a comparison flow against a reference density
(nonnegative densities). -/
theorem compField_gap_lip (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hf₀ : ∀ z, 0 ≤ f₀ z) (ω : Fin n → ℝ)
    {ft : Phase d → ℝ} (hftm : Measurable ft) (hft0 : ∀ y, 0 ≤ ft y) {A ℓ R : ℝ} (hℓ0 : 0 ≤ ℓ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hA : ∀ j y, |compDens f₀ Ψ j t y - ft y| ≤ A)
    (hR : ∀ j y, compDens f₀ Ψ j t y - ft y ≠ 0 → ‖y‖ ≤ R)
    (hℓ : ∀ j y y', |(compDens f₀ Ψ j t y - ft y) - (compDens f₀ Ψ j t y' - ft y')| ≤ ℓ * ‖y - y'‖)
    (x x' : Pos d) :
    ‖(compField s f₀ ω Ψ t x - (∑ j, ω j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas ft)) -
        (compField s f₀ ω Ψ t x' - (∑ j, ω j) • ∫ y, rieszForce s (x' - y.1) ∂(densMeas ft))‖ ≤
      (∑ j, |ω j|) * ((ℓ * fieldConst d s (R + 1) + 2 * A * fieldConst d s R) * ‖x - x'‖) := by
  obtain ⟨B, Rμ, hB⟩ := LemEstForce.compDens_bound_lipschitz hΨ
  obtain ⟨hBb, -, hBR⟩ := hB t ht
  have hmeas : ∀ j, Measurable (compDens f₀ Ψ j t) := fun j =>
    (((hΨ.regular.choose_spec.choose_spec j t ht).1).continuous).measurable
  have hμ0 : ∀ j y, 0 ≤ compDens f₀ Ψ j t y := fun j y => hf₀ _
  -- the field of `μ_j` minus the reference field, as one kernel integral of the density gap
  have hone : ∀ j (z : Pos d), ∫ y, rieszForce s (z - y.1) ∂(densMeas (compDens f₀ Ψ j t)) -
      ∫ y, rieszForce s (z - y.1) ∂(densMeas ft) =
      ∫ y : Phase d, (compDens f₀ Ψ j t y - ft y) • rieszForce s (z - y.1) := by
    intro j z
    rw [integral_densMeas_kernel (hmeas j), integral_densMeas_kernel hftm]
    have hR' : ∀ y, ft y ≠ 0 → ‖y‖ ≤ max Rμ R := by
      intro y hy
      by_cases hμ : compDens f₀ Ψ j t y = 0
      · exact (hR j y (by rw [hμ, zero_sub, neg_ne_zero]; exact hy)).trans (le_max_right _ _)
      · exact (hBR j y hμ).trans (le_max_left _ _)
    have hAf : ∀ y, |ft y| ≤ |B| + A := fun y => by
      have h1 := hA j y
      have h2 := (hBb j y).trans (le_abs_self B)
      calc |ft y| = |compDens f₀ Ψ j t y - (compDens f₀ Ψ j t y - ft y)| := by rw [sub_sub_cancel]
        _ ≤ |compDens f₀ Ψ j t y| + |compDens f₀ Ψ j t y - ft y| := abs_sub _ _
        _ ≤ |B| + A := add_le_add h2 h1
    have i1 := integrable_phase_kernel hd hs0 hsd (hmeas j) (fun y => (hBb j y).trans (le_abs_self B))
      (fun y hy => (hBR j y hy).trans (le_max_left Rμ R)) z
    have i2 := integrable_phase_kernel hd hs0 hsd hftm hAf hR' z
    simp only [max_eq_left (hμ0 j _), max_eq_left (hft0 _)]
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun y => (sub_smul _ _ _).symm)
  have hgap : ∀ z : Pos d, compField s f₀ ω Ψ t z - (∑ j, ω j) • ∫ y, rieszForce s (z - y.1) ∂(densMeas ft) =
      ∑ j, ω j • ∫ y : Phase d, (compDens f₀ Ψ j t y - ft y) • rieszForce s (z - y.1) := by
    intro z
    unfold compField
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub, hone]
  rw [hgap, hgap, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact kernel_integral_lip hd hs0 hsd (g := fun y => compDens f₀ Ψ j t y - ft y) ((hmeas j).sub hftm) hℓ0 (hA j) (hR j) (hℓ j) x x'

end KineticRiesz.Impl.LaneA.LemEstFieldLip
