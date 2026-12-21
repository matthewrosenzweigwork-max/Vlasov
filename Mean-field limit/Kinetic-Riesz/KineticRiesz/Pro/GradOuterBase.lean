module

public import KineticRiesz.Impl.LaneC.PropGradientInterQEndU
public import KineticRiesz.Impl.LaneC.PropGradientCmeanPair

/-! # Second range of the gradient bound, fixed time to the exterior integral
The measurable envelope of the exceptional set allows the good-event estimate
to be stated with its original indicator without a measurability premise.
The exterior second moment retains both powers of the time-window length. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} {χ : Pos d → ℝ}

def QFixed (s : ℝ) (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) : Prop :=
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
    ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1/2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ b ∈ Ioc (0 : ℝ) 1, ∀ keep I₂ : Finset (Fin N), ∀ p q : Fin N × Fin N,
      p.1 ≠ p.2 → p.1 ∈ keep → p.2 ∈ keep → Disjoint (pairSet p) (pairSet q) →
      Disjoint I₂ (pairSet p) → Disjoint I₂ (pairSet q) →
    ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) (1/2),
    ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
    ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
      (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool,
    ∀ u ∈ Icc (max (t - τ₀) 0) t,
      ∫⁻ Z, {Y | GoodEvent 1 e r₀ δ H M Zf t keep Y}.indicator (fun W =>
        ‖∫ a, ∫ c, let Y := Function.update (Function.update W p.1 a) p.2 c;
          qIntegrand K χ ψ r₀ M δ H (alpha d e) r b t ζ f a₀ Zf (keep \ pairSet q) ξ P
            scoreAt orient Y p.1 p.2
            (Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y p.1 p.2 t Achoice) u
          ∂densAt f t ∂densAt f t‖ₑ ^ 2) Z ∂densAtN f t N ≤
        ENNReal.ofReal ((C * r^(rho d e - 1) * ((N : ℝ)^(-(1/2 : ℝ)) * H^(-e)) *
          ((N : ℝ)^(-(1/2 : ℝ)) * H^(3/2 : ℝ) * M^(-(1 - xStar e)) + r * H^e)) ^ 2)

section Exterior
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
variable {a h C B D : ℝ}

/-- Cauchy–Schwarz on a finite measure space with a prescribed mass bound. -/
theorem qasm_sq_integral {F : Ω → ℝ} (hF : Integrable F ν)
    (hF₂ : Integrable (fun x => F x ^ 2) ν)
    (hh : 0 < h) (hν : ν.real univ ≤ h) :
    (∫ x, F x ∂ν)^2 ≤ h * ∫ x, F x ^ 2 ∂ν := by
  let y := (∫ x, F x ∂ν)
  have h' := integral_mono ((hF.const_mul (2*h*y)).sub (integrable_const (y^2)))
    (hF₂.const_mul (h^2)) (fun x => show 2*h*y*F x - y^2 ≤ h^2 * F x ^ 2 by
      nlinarith [sq_nonneg (h*F x-y)])
  simp only [Pi.sub_apply] at h'
  rw [integral_sub (hF.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const, smul_eq_mul] at h'
  apply le_of_mul_le_mul_left _ hh
  change h*y^2 ≤ _
  change 2*h*y*y - ν.real univ * y^2 ≤ _ at h'
  linarith [mul_le_mul_of_nonneg_right hν (sq_nonneg y)]
#print axioms qasm_sq_integral
end Exterior
end KineticRiesz.Impl.LaneC.PropGradientAux
