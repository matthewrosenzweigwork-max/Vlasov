module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import KineticRiesz.Frozen.LaneG.IsSec5Symmetry
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneG.IsSec5CapData` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5841-5843)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- PRD-1 cap data, v1.1 (internal hypotheses, proved at both instantiations; never in a frozen
statement): `n₋` has density `g` w.r.t. surface measure with support in `U` (the source cap about
`e_d`, resp. the band about the great circle of `E`, l.5841-5843, l.6817-6820), invariant under the
group `Gr` (rotations fixing `e_d`, l.5843 "rotationally symmetric in the caps", resp. orthogonal maps
preserving `E`, l.6829-6830); for unit `a, b ∈ U`, `|⟪a, S b⟫| ≤ 2ε < 1`, which keeps `θ` in a compact
subinterval of `(0, π/2)`. The law of `n₊` (the image of the law of `n₋` under the involution `S`,
l.5843, l.6821) is formed by the consumer from `g` and `S`; it is not a field of this bundle. -/
@[expose] def IsSec5CapData {d : ℕ} (S : Pos d ≃ₗᵢ[ℝ] Pos d) (g : Pos d → ℝ) (ε : ℝ) (U : Set (Pos d))
    (Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)) : Prop :=
  IsSec5Symmetry S ∧ 0 < ε ∧ 2 * ε < 1 ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≠ 0 → x ∈ U) ∧
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 ∧
    (∀ R ∈ Gr, ∀ x, g (R x) = g x) ∧
    ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → a ∈ U → b ∈ U → |inner ℝ a (S b)| ≤ 2 * ε

end KineticRiesz.LaneG
