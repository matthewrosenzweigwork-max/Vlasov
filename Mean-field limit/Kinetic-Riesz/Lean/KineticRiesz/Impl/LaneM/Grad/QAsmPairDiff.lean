module

public import KineticRiesz.Impl.LaneM.Grad.QAsmShiftSq
public import KineticRiesz.Impl.LaneM.Grad.QAsmPairId
public import KineticRiesz.Impl.LaneM.Grad.QAsmCS

/-!
# prop:gradient G8, node B11a: the abstract pair-difference bound (shifted minus unshifted pair integral)

Author M (Lane M). Generic (no carrier): positions `X`, shifts `Φ_i = slicePhi e_i`, `Φ_j = slicePhi e_j`, a kernel `κ`, a trilinear pairing `Θ`,
weights `α` (the `i`-side, carrying the displayed field) and `β` (the `j`-side density).

`𝒥 = ∫_a ∫_c Θ(κ(X(Φ_i a) - X(Φ_j c)))(β c)(α a)`, `𝒥₀ = ∫_a ∫_c Θ(κ(X a - X c))(β c)(α a)`. Then

`‖𝒥 - 𝒥₀‖ₑ² ≤ 2 ‖α‖²_ℋ [ Cim_i ‖Θ‖² Cim_j A² ∫ ‖D_j‖²/ω + (Lf Lx)² ∫ ω ‖e_i‖² ]`, `D_j = β - J_j β∘Φ_j`,

where `‖α‖²_ℋ = ∫ ‖α‖²/ω`, `A ≥ ‖κ‖₁`, `Cim_*` are the image-density constants of `X∘Φ_*` against `ω`, and `Lf` is a Lipschitz constant of
`y ↦ ∫ Θ(κ(y - X c))(β c) α₀ dc`. The proof is the exact decomposition `𝒥 - 𝒥₀ = (j-shift term) + (i-shift term)`:
the `j`-term is `∫_a (∫ Θ(κ(X Φ_i a - X Φ_j c))(D_j c)(α a) dc)` (B2c `shift_identity`, change of variables per slice, no Young),
bounded by B1' `shift_defect_tau` and Cauchy-Schwarz; the `i`-term is the Lipschitz variation of the unshifted `j`-integral.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff

open MeasureTheory Set KineticRiesz KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
open KineticRiesz.Impl.LaneM.Grad.QAsmShiftSq KineticRiesz.Impl.LaneM.Grad.QAsmPairId
open KineticRiesz.Impl.LaneM.Grad.QAsmCS
open scoped NNReal ENNReal

variable {d : ℕ}
  {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [SecondCountableTopology E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopology E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]

theorem norm_sub_slicePhi' (e : Pos d → Pos d → Pos d) (a : Phase d) :
    ‖a - slicePhi e a‖ = ‖e a.1 a.2‖ := by
  have : a - slicePhi e a = (0, -(e a.1 a.2)) := by
    ext <;> simp [slicePhi]
  rw [this, Prod.norm_def]
  simp only [norm_zero, norm_neg]
  exact max_eq_right (norm_nonneg _)

/-- Joint measurability of the pair integrand. -/
theorem measurable_pair2 (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ) {κ : Pos d → F} (hκ : Measurable κ)
    {Y Y' : Phase d → Pos d} (hY : Measurable Y) (hY' : Measurable Y')
    {α : Phase d → E₁} (hα : Measurable α) {β : Phase d → E₂} (hβ : Measurable β) :
    Measurable fun p : Phase d × Phase d => Θ (κ (Y p.1 - Y' p.2)) (β p.2) (α p.1) := by
  have hc : Continuous fun q : (F × E₂) × E₁ => Θ q.1.1 q.1.2 q.2 :=
    Continuous.clm_apply (Θ.continuous₂.comp continuous_fst) continuous_snd
  have h2 : Measurable fun p : Phase d × Phase d =>
      (((κ (Y p.1 - Y' p.2), β p.2) : F × E₂), α p.1) :=
    ((hκ.comp ((hY.comp measurable_fst).sub (hY'.comp measurable_snd))).prodMk
      (hβ.comp measurable_snd)).prodMk (hα.comp measurable_fst)
  exact hc.measurable.comp h2

/-- `(X + Y)² ≤ 2 (X² + Y²)` in `ℝ≥0∞`. -/
theorem add_sq_le (X Y : ℝ≥0∞) : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow X Y (p := 2) (by norm_num)
  simpa [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using h

end KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff
