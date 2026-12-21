module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.Shared.Phase

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory

/-- R-E4: the canonical linear isometric equivalence between phase space with its Euclidean
`ℝ^{2d}` structure, `WithLp 2 (Phase d)` (the norm `(|x|² + |v|²)^{1/2}`), and
`EuclideanSpace ℝ (Fin (d + d))`, with `x ↦` the first `d` coordinates and `v ↦` the last `d`
(`Fin.append` order via `finSumFinEquiv`). It is built from Mathlib's `PiLp.sumPiLpEquivProdLpPiLp`
and `LinearIsometryEquiv.piLpCongrLeft`. The bare carrier `Phase d` keeps the max norm (R-1, R-2), so the
isometry is stated on `WithLp 2 (Phase d)`. As a linear map it is the identity on coordinates. -/
@[expose] noncomputable def phaseEuclidEquiv (d : ℕ) :
    WithLp 2 (Phase d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

end KineticRiesz
