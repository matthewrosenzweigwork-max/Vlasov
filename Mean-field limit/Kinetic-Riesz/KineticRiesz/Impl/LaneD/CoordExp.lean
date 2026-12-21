module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import KineticRiesz.Frozen.Shared.Pos

/-!
# lem:local, node L2 (§11(c1)): coordinate expansion of a multilinear pairing (lane D)

Source: proof of lem:local, l.9636-9672 (the derivatives `∂^β F` with multi-indices `|β| = m`). The top-order
term `⟪y, D^mF(X)[a₁, …, a_m]⟫` (with directions `a_j = DX·ẽ_j` that depend on `v`) is expanded into coordinate
multi-indices `I : Fin m → Fin d`. Each summand `⟪(∏_j ⟪b_{I j}, a_j⟫) • y, D^mF(X)[b ∘ I]⟫` has a FIXED direction
tuple `b ∘ I`, so `FieldDeriv.iteratedFDeriv_negConv_gradient_apply` and L3 apply to it.
-/

set_option autoImplicit false

public section

open KineticRiesz

namespace KineticRiesz.Impl.LaneD.CoordExp

variable {d : ℕ}

/-- The standard orthonormal basis of `Pos d`. -/
noncomputable abbrev eb (d : ℕ) : OrthonormalBasis (Fin d) ℝ (Pos d) := EuclideanSpace.basisFun (Fin d) ℝ

/-- Coordinate expansion of `⟪y, M a⟫`. -/
theorem inner_apply_eq_sum {k : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Pos d) G) (a : Fin k → Pos d) (y : G) :
    inner ℝ y (M a) = ∑ I : Fin k → Fin d,
      inner ℝ ((∏ j, inner ℝ (eb d (I j)) (a j)) • y) (M (fun j => eb d (I j))) := by
  have ha : a = fun j => ∑ i, inner ℝ (eb d i) (a j) • eb d i :=
    funext fun j => ((eb d).sum_repr' (a j)).symm
  conv_lhs => rw [ha]
  rw [M.map_sum (fun j i => inner ℝ (eb d i) (a j) • eb d i), inner_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [M.map_smul_univ (fun j => inner ℝ (eb d (I j)) (a j)) (fun j => eb d (I j)),
    real_inner_smul_right, real_inner_smul_left]

/-- The coefficients are bounded by the product of the norms. -/
theorem abs_prod_inner_le {k : ℕ} (I : Fin k → Fin d) (a : Fin k → Pos d) :
    |∏ j, inner ℝ (eb d (I j)) (a j)| ≤ ∏ j, ‖a j‖ := by
  rw [Finset.abs_prod]
  gcongr with j
  calc |inner ℝ (eb d (I j)) (a j)| ≤ ‖eb d (I j)‖ * ‖a j‖ := abs_real_inner_le_norm _ _
    _ = ‖a j‖ := by rw [(eb d).norm_eq_one (I j), one_mul]

end KineticRiesz.Impl.LaneD.CoordExp
