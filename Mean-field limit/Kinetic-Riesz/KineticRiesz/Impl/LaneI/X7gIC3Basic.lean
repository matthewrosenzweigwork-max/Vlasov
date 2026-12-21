module

public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.LaneI.X7gIC2Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

set_option autoImplicit false

/-!
# X7g IC.3 basics (source l.8935-8968): the space-time pairing, the Serre stress and the full matrix field

Definitions only (QB's binding condition on the approved statement `Workers/I/shared/X7gIC3_stmt_v1.txt`,
sha 13029b93): one copy of `dirST` and `rowDivPair`, imported by IC.1, IC.3, IC.4 and IC.5, exactly as
`phaseMat`/`augVec` live in `X7gIC2Basic`. The text of each definition is byte-identical to the approved block.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3

open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2

/-- Space-time direction `j`: `0` is time, `l+1` is space coordinate `l`. -/
noncomputable def dirST {d : ℕ} : Fin (d + 1) → ℝ × Pos d :=
  Fin.cases (motive := fun _ => ℝ × Pos d) (1, 0) fun l => (0, EuclideanSpace.single l 1)

/-- Weak row-divergence pairing `∫ A : ∇Ψ` of a matrix field on `ℝ × ℝ^d` with a test field `Ψ`
(`(Div A)_i = ∑_j ∂_j A_ij`, so `⟨Div A, Ψ⟩ = - rowDivPair A Ψ`). -/
noncomputable def rowDivPair {d : ℕ} (A : ℝ × Pos d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) : ℝ :=
  ∫ p : ℝ × Pos d, ∑ i, ∑ j, A p i j * fderiv ℝ (fun q => Ψ q i) p (dirST j)

/-- A spatial `d × d` block placed in the lower-right corner of a `(1+d) × (1+d)` matrix, i.e. `diag(0, S)`. -/
noncomputable def padSpatial {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ) 0
    (fun k => Fin.cases (motive := fun _ => ℝ) 0 (fun l => S k l) j) i

/-- The repulsive stress of Serre:
`S(x) = 1/2 ∫₀¹ ∫ (y ⊗ y / |y|^(s+2)) ρ(x + (1-u) y) ρ(x - u y) dy du`. -/
noncomputable def serreStress {d : ℕ} (s : ℝ) (ρ : Pos d → ℝ) (x : Pos d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l => (1 / 2 : ℝ) * ∫ u in Set.Ioc (0 : ℝ) 1, ∫ y : Pos d,
    (y k * y l / ‖y‖ ^ (s + 2)) * (ρ (x + (1 - u) • y) * ρ (x - u • y))

/-- `A = A_{F_t} + diag(0, S_t)` on the open slab `0 < t < T`, and `0` outside it. -/
noncomputable def serreField {d : ℕ} (s : ℝ) (f : ℝ → Phase d → ℝ) (T : ℝ) :
    ℝ × Pos d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun p => if p.1 ∈ Set.Ioo 0 T then
    phaseMat (fun v => f p.1 (p.2, v)) + padSpatial (serreStress s (spatialDensity (f p.1)) p.2)
  else 0

end KineticRiesz.Impl.LaneI.X7gIC3
