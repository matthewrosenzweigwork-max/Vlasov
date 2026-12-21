module
public import KineticRiesz.Pro.GradOuterBase

/-! Fixed-time pair estimate before Hölder in the exterior variables.
The coefficient is deterministic, independent of the exterior sample. -/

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

def QPointwise (s : ℝ) (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → Phase d → ℝ) (w a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) : Prop :=
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
    ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1/2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ b ∈ Ioc (0 : ℝ) 1, ∀ keep I₂ : Finset (Fin N), ∀ p q : Fin N × Fin N,
      p.1 ≠ p.2 → p.1 ∈ keep → p.2 ∈ keep → Disjoint (pairSet p) (pairSet q) →
      Disjoint I₂ (pairSet p) → Disjoint I₂ (pairSet q) →
    ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) (1/2),
    ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
    ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
      (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool,
    ∀ u ∈ Icc (max (t - τ₀) 0) t,
      let A := fun (z : Phase d) (Z : Config d N) =>
        Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update Z p.1 z) p.1 p.2 t Achoice
      let U := fun (i j : Fin N) (z : Phase d) (Z : Config d N) =>
        Ushift K χ r₀ M δ H (alpha d e) f Zf (keep \ pairSet q) (Function.update Z i z) i j t
      ∃ a : Phase d → Pos d, Measurable a ∧
        (∀ z, ‖a z‖ ≤ D * r^(rho d e) * shearWeight w t z) ∧
        ∀ Z, GoodEvent 1 e r₀ δ H M Zf t keep Z →
        ‖∫ a, ∫ c, let Y := Function.update (Function.update Z p.1 a) p.2 c;
          qIntegrand K χ ψ r₀ M δ H (alpha d e) r b t ζ f a₀ Zf (keep \ pairSet q) ξ P
            scoreAt orient Y p.1 p.2
            (Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y p.1 p.2 t Achoice) u
          ∂densAt f t ∂densAt f t‖ₑ ^ 2 ≤
        ENNReal.ofReal ((D * r^(rho d e - 1)) ^ 2) *
          (∫⁻ z, ‖A z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) *
          ((∫⁻ z, ‖U p.1 p.2 z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) +
            ((∫⁻ z, ‖U p.2 p.1 z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) +
             (∫⁻ z, ‖fderiv ℝ (fun v => U p.2 p.1 (z.1,v) Z) z.2‖ₑ ^ 2 *
               ENNReal.ofReal (shearWeight w t z)))) +
        ENNReal.ofReal (D^2) * ‖∫ z, inner ℝ (a z) (A z Z)‖ₑ ^ 2
end KineticRiesz.Impl.LaneC.PropGradientAux
