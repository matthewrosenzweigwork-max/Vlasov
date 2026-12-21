module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Frozen.LaneC.Sec2.PropGradient
public import KineticRiesz.Frozen.LaneC.Sec2.LemFieldderV2

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2

variable {d N : ℕ} {T : ℝ≥0}

/-- The unnormalised time integral in the second-range displacement.
    Both normalizations are unchanged by label deletion. -/
noncomputable def midW (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (keep src : Finset (Fin N)) (ξ : ℝ → ℝ) (Z : Config d N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
    ∫ u in u₀..t, ξ u *
      inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) • velScore (f u) (flowAt Zf u t (Z i)))
        (Kr K χ r (Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u -
          Xtilde K χ r₀ M δ H α f Zf src Z j i ζ t u))

noncomputable def mid (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (keep : Finset (Fin N)) (P : ℝ → Phase d × Phase d → ℝ) (t : ℝ) (Z : Config d N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i), P t (Z i, Z j) +
    (midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t 1 f a₀ Zf keep keep (fun u => 1-(t-u)/h) Z -
     midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t 0 f a₀ Zf keep keep (fun u => 1-(t-u)/h) Z)

end KineticRiesz.Pro.MainC
