module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneC.Sec2.Kr
public import KineticRiesz.Frozen.LaneC.Sec2.Ushift
public import KineticRiesz.Frozen.LaneC.Sec2.Vshift
public import KineticRiesz.Frozen.LaneC.Sec2.Xtilde
public import KineticRiesz.Frozen.LaneC.Sec2.AAt
public import KineticRiesz.Frozen.LaneC.Sec2.FlowAt
public import KineticRiesz.Frozen.LaneC.Sec2.VelScore
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneC.Sec2.Qgrad` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.2483-2486)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
open Classical in

/-- `Q` (eq:Qgrad, l.2483-2486), second range, with pair labels and shift sources in `keep`.
`Achoice`: `A_i^{ij} = V_i^{ij}` (true) or `U_i^{ij}/H` (false); `scoreAt`: score at `z_i(u)` (true)
or `z_j(u)` (false); `orient`: force argument `Ỹ_{ij}` (true) or `Ỹ_{ji}` (false). -/
@[expose] noncomputable def Qgrad (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (Z : Config d N) : ℝ :=
  h / ((N : ℝ) - 1) * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
    ∫ u in u₀..t, ξ u *
      inner ℝ
        (ψ (aAt a₀ Zf u (flowAt Zf u t (Z (if scoreAt then i else j))) / b) •
          velScore (f u) (flowAt Zf u t (Z (if scoreAt then i else j))))
        ((fderiv ℝ (Kr K χ r)
            (if orient then
              Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
            else
              Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u))
          (P u (Z i) (if Achoice then Vshift K χ r₀ M δ H α f Zf keep Z i j t
            else H⁻¹ • Ushift K χ r₀ M δ H α f Zf keep Z i j t)))

end KineticRiesz.LaneC.Sec2
