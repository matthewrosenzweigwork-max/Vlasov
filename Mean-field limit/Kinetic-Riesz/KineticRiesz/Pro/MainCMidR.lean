module
public import KineticRiesz.Pro.MainCMidDiff
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

/-- The position contribution to the acceleration correction at the unshifted
    trajectories. The score is held fixed in this differentiation. -/
noncomputable def midR (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t : ℝ) (Z : Config d N) : ℝ :=
  let X := fun i u => (flowAt Zf u t (Z i)).1
  let V := fun i u => velJacAt Zf u t (Z i) (DeltaK K (f t) Z i)
  let S := fun i => midScore ψ b t f a₀ Zf (Z i)
  pairAggr Finset.univ (fun i j => ∫ u in max (t-h) 0..t,
    midIntegrand (Kr K χ r) (1-(t-u)/h) (S i u) (X i u) (X j u) (V i u) -
    midIntegrand (Kr K χ r) (1-(t-u)/h) (S i u) (X i u) (X j u) (V j u))

#print axioms midR
end KineticRiesz.Pro.MainC
