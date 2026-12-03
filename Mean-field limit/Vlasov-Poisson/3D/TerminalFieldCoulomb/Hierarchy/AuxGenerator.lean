import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxForwardEq

/-!
# Explicit form of the auxiliary generator (`hier_smooth_regularity`, forward equation)

For the ζ-regularized auxiliary system, the generator drift `genDrift` of `AuxForwardEq` is the
operator of the source's forward equation (the corresponding source passage, `eq:markedeq` before marking):

  `(∂_s + L_aux) f = ∂_s f + ∑ᵢ vᵢ · ∇_{xᵢ} f + ∑ᵢ Fᵢ(s, x) · ∇_{vᵢ} f + ν Δ_V f`,

with `D_x f (y)[(v, F)]` the transport part and `Δ_V f = ∑_{i,k} ∂²f/∂v_{i,k}²`
(`velUnit i k` is the unit velocity vector of particle `i`, coordinate `k`).  The noise vectors
`√(2ν) e_{(i,k)}` contribute `½ · 2ν = ν` per velocity coordinate (`ν ≥ 0`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- The unit velocity vector of particle `i`, coordinate `k`, in `PS N`. -/
noncomputable def velUnit {N : ℕ} (i : Fin N) (k : Fin 3) : PS N :=
  (0, Pi.single i (EuclideanSpace.single k (1 : ℝ)))

theorem noiseVec_eq_smul_velUnit {N : ℕ} (ν : ℝ) (ik : Fin N × Fin 3) :
    noiseVec N ν ik = Real.sqrt (2 * ν) • velUnit ik.1 ik.2 := by
  simp only [noiseVec, velUnit, Prod.smul_mk, smul_zero, Pi.single_smul']

/-- **Explicit auxiliary generator**: for `ν ≥ 0`,
`genDrift = ∂_s f + D_x f[(v, F_aux(s, x))] + ν ∑_{i,k} D_x² f[e^v_{i,k}, e^v_{i,k}]`. -/
theorem genDrift_zetaAux {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ) (f : ℝ → PS N → ℝ)
    (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space) (s : ℝ)
    (y : PS N) :
    genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) s y =
      derivWithin (fun r => f r y) (Icc 0 T) s +
        fderiv ℝ (f s) y (y.2, zetaAuxForce ψ ξ ζ a b E N s y.1) +
        ν * ∑ ik : Fin N × Fin 3,
          fderiv ℝ (fderiv ℝ (f s)) y (velUnit ik.1 ik.2) (velUnit ik.1 ik.2) := by
  unfold genDrift
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ik _ => ?_
  rw [noiseVec_eq_smul_velUnit, map_smul, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * ν by linarith)
  linear_combination (1 / 2 * fderiv ℝ (fderiv ℝ (f s)) y (velUnit ik.1 ik.2)
    (velUnit ik.1 ik.2)) * h

end TerminalFieldCoulomb.Hierarchy
