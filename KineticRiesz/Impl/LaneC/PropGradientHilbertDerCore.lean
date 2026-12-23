module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertField

/-!
# prop:gradient G2 (d), part 3: the `L²(ω_t²)` core for `H ∇_v F` (source l.2441-2453)

`der_core`: a pointwise majorant `B + Σ_m bP_m occP_m + Σ_m bB_m occB_m` with per-scale bounds
`bP_m² ∫ W occP_m² ≤ cP_m²` and `bB_m² ∫ W occB_m² ≤ cB_m²` gives
`∫ W F² ≤ 4 B² ∫W + 4 (Σ cP)² + 2 (Σ cB)²` (two applications of `field_core`).
The position family is the `∇K_L` part ("costs a factor `CH/L`"), the band family the speed-cutoff part.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

theorem der_core {W : Phase d → ℝ≥0∞} (hW : Measurable W) {S : Finset ℕ}
    {occP occB : ℕ → Phase d → ℝ≥0∞} (hoccP : ∀ m, Measurable (occP m))
    (hoccB : ∀ m, Measurable (occB m)) {B : ℝ} {bP bB : ℕ → ℝ} {cP cB : ℕ → ℝ≥0}
    (hcP : ∀ m ∈ S, 0 < cP m) (hcB : ∀ m ∈ S, 0 < cB m)
    (hbdP : ∀ m ∈ S, ENNReal.ofReal (bP m) ^ 2 * ∫⁻ p, W p * occP m p ^ 2 ≤ (cP m : ℝ≥0∞) ^ 2)
    (hbdB : ∀ m ∈ S, ENNReal.ofReal (bB m) ^ 2 * ∫⁻ p, W p * occB m p ^ 2 ≤ (cB m : ℝ≥0∞) ^ 2)
    {F : Phase d → ℝ≥0∞}
    (hF : ∀ p, F p ≤ ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (bP m) * occP m p +
      ∑ m ∈ S, ENNReal.ofReal (bB m) * occB m p) :
    ∫⁻ p, W p * F p ^ 2 ≤
      2 * (2 * ENNReal.ofReal B ^ 2 * (∫⁻ p, W p) + 2 * (∑ m ∈ S, (cP m : ℝ≥0∞)) ^ 2) +
        2 * (2 * ENNReal.ofReal 0 ^ 2 * (∫⁻ p, W p) + 2 * (∑ m ∈ S, (cB m : ℝ≥0∞)) ^ 2) := by
  set F₁ : Phase d → ℝ≥0∞ := fun p => ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (bP m) * occP m p
    with hF₁
  set F₂ : Phase d → ℝ≥0∞ := fun p => ENNReal.ofReal 0 + ∑ m ∈ S, ENNReal.ofReal (bB m) * occB m p
    with hF₂
  have hF₁m : Measurable F₁ :=
    measurable_const.add (Finset.measurable_sum _ fun m _ => (hoccP m).const_mul _)
  have hF₂m : Measurable F₂ :=
    measurable_const.add (Finset.measurable_sum _ fun m _ => (hoccB m).const_mul _)
  have h1 := field_core hW hoccP hcP hbdP (F := F₁) (fun p => le_rfl)
  have h2 := field_core hW hoccB hcB hbdB (F := F₂) (B := 0) (fun p => le_rfl)
  have hpt : ∀ p, W p * F p ^ 2 ≤ 2 * (W p * F₁ p ^ 2) + 2 * (W p * F₂ p ^ 2) := fun p => by
    have hle : F p ≤ F₁ p + F₂ p := by
      refine (hF p).trans (le_of_eq ?_)
      simp only [hF₁, hF₂, ENNReal.ofReal_zero, zero_add]
    calc W p * F p ^ 2 ≤ W p * (2 * F₁ p ^ 2 + 2 * F₂ p ^ 2) :=
          mul_le_mul' le_rfl ((pow_le_pow_left₀ zero_le hle 2).trans (enn_add_sq_le _ _))
      _ = 2 * (W p * F₁ p ^ 2) + 2 * (W p * F₂ p ^ 2) := by ring
  refine (lintegral_mono hpt).trans ?_
  have hg1 : Measurable fun p => W p * F₁ p ^ 2 := hW.mul (hF₁m.pow_const 2)
  have hg2 : Measurable fun p => W p * F₂ p ^ 2 := hW.mul (hF₂m.pow_const 2)
  have hm1 : Measurable fun p => 2 * (W p * F₁ p ^ 2) := hg1.const_mul 2
  rw [lintegral_add_left hm1, lintegral_const_mul 2 hg1, lintegral_const_mul 2 hg2]
  exact add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)

end KineticRiesz.Impl.LaneC.PropGradientAux
