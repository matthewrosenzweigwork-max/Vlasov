import Mathlib
import TerminalFieldCoulomb.Cube.RieszIdentity
import TerminalFieldCoulomb.Cube.Dec.LimitsFinal

/-!
# Compensator glue for `cube_residual` (A113 A3)

* `fderiv_comp_toPhaseL`: the derivative of `u ∘ toPhaseL` at `w` in direction `v` is the derivative
  of `u` at `toPhaseL w` in direction `toPhaseL v` (`toPhaseL` is a continuous linear equivalence).
* `presPathPotential_eq_mul_rieszT`: on `[0, t]` the path potential `V(σ, y)` of the cube test
  (`uClamp` agrees with the transition function there) is `N` times the signed response
  `T_{σ,t}c` (`rieszT`) evaluated at the phase points `toPhaseL (xⱼ, vⱼ)` with the clipped force
  `cⱼ = clipTerm …`; the `1/N` of `rieszT` is the `1/N` of `d = ±ϑ/N`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

/-- `toPhaseL` as a continuous linear equivalence. -/
noncomputable def toPhaseEquiv : Phase1 ≃L[ℝ] Phase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm

theorem coe_toPhaseEquiv : (toPhaseEquiv : Phase1 →L[ℝ] Phase) = toPhaseL := rfl

theorem fderiv_comp_toPhaseL (g : Phase → ℝ) (w v : Phase1) :
    fderiv ℝ (fun z : Phase1 => g (toPhaseL z)) w v = fderiv ℝ g (toPhaseL w) (toPhaseL v) := by
  have h := toPhaseEquiv.comp_right_fderiv (f := g) (x := w)
  have e : (fun z : Phase1 => g (toPhaseL z)) = g ∘ toPhaseEquiv := rfl
  rw [e, h]
  rfl

theorem toPhaseL_zero_pair (c : Space) : toPhaseL ((0 : Space), c) = velIn c := rfl

theorem presPathPotential_eq_mul_rieszT {Ω : Type*} [MeasurableSpace Ω] {ψ φ : Space → ℝ}
    {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {N : ℕ} (hN : 1 ≤ N)
    (P : Measure Ω) (Bm : NNReal → Ω → Space) (ν : ℝ) (x : Space) (ℓ : Fin 3) {t σ : ℝ}
    (hσ : σ ∈ Icc 0 t) (y : PS N) :
    presPathPotential ψ ξ a b E N P Bm ν (testH φ a x ℓ) t σ y =
      (N : ℝ) * rieszT P Bm ν E φ a σ t N (fun i => toPhaseL (y.1 i, y.2 i))
        (fun i => clipTerm ψ ξ a b E N σ y.1 i) x ℓ := by
  rw [presPathPotential_eq_of_mem hσ]
  unfold pathPotential rieszT
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact fderiv_comp_toPhaseL (presTransition P Bm ν E σ t (testH φ a x ℓ)) _ _

end TerminalFieldCoulomb.Cube
