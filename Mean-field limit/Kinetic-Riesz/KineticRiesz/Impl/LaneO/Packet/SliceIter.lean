module

public import KineticRiesz.Impl.LaneO.Packet.PdListIter
public import KineticRiesz.Impl.LaneO.Packet.TopCarrier
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Lane O: lem:packet S-F1, theorem T7b (the `w`-block bridge)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Reviewer: X. Statement is the accepted S-F0 text `SliceIterStmt` (SF0_Carrier_v4.lean l.333-336, hash 54a4e59f7722b237),
expanded (rule C3). For a `C^∞` function `Y` of the phase variable `(ξ, w)`, the slice derivative `∂^L Y_a` in `w` is the `a`-th component of the phase derivative
`D^{|L|} Y (ξ, w)` in the directions `(0, e_{L_q})`. Proof: induction on `L` using `fderiv_iteratedFDeriv_cons`. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier

variable {d : ℕ}

/-- (T7b) The accepted statement `SliceIterStmt d`, expanded. -/
theorem pdList_slice_eq_iteratedFDeriv (Y : Phase d → Pos d)
    (hY : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y) (ξ w : Pos d) (a : Fin d) (L : List (Fin d)) :
    pdList L (coordFn a (fun w' => Y (ξ, w'))) w =
      inner ℝ (eV a) (iteratedFDeriv ℝ L.length Y (ξ, w) (fun q => ((0 : Pos d), eV (L.get q)))) := by
  induction L generalizing w with
  | nil =>
    simp [pdList, coordFn, iteratedFDeriv_zero_apply]
  | cons i L ih =>
    set mL : Fin L.length → Phase d := fun q => ((0 : Pos d), eV (L.get q)) with hmL
    set F : Phase d → Pos d := fun p => iteratedFDeriv ℝ L.length Y p mL with hF
    have hfun : pdList L (coordFn a (fun w' => Y (ξ, w'))) =
        fun w' => inner ℝ (eV a) (F (ξ, w')) := funext ih
    have hdiffF : DifferentiableAt ℝ F (ξ, w) :=
      ((hY.differentiable_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_coe.2 (ENat.natCast_lt_top L.length))) (ξ, w)).continuousMultilinear_apply_const mL
    have hι : HasFDerivAt (fun w' : Pos d => ((ξ, w') : Phase d))
        ((0 : Pos d →L[ℝ] Pos d).prod (ContinuousLinearMap.id ℝ (Pos d))) w :=
      (hasFDerivAt_const ξ w).prodMk (hasFDerivAt_id w)
    have hI : HasFDerivAt (fun y : Pos d => (innerSL ℝ (eV a)) y) (innerSL ℝ (eV a)) (F (ξ, w)) :=
      (innerSL ℝ (eV a)).hasFDerivAt
    have hfd : HasFDerivAt (fun w' : Pos d => inner ℝ (eV a) (F (ξ, w')))
        ((innerSL ℝ (eV a)).comp ((fderiv ℝ F (ξ, w)).comp
          ((0 : Pos d →L[ℝ] Pos d).prod (ContinuousLinearMap.id ℝ (Pos d))))) w :=
      hI.comp w (hdiffF.hasFDerivAt.comp w hι)
    show fderiv ℝ (pdList L (coordFn a (fun w' => Y (ξ, w')))) w (eV i) = _
    rw [hfun, hfd.fderiv]
    have hcons := fderiv_iteratedFDeriv_cons hY L.length (ξ, w) ((0 : Pos d), eV i) mL
    have hm : (Fin.cons ((0 : Pos d), eV i) mL : Fin (L.length + 1) → Phase d) =
        fun q : Fin (L.length + 1) => ((0 : Pos d), eV ((i :: L).get q)) := by
      funext q
      refine Fin.cases ?_ (fun q => ?_) q
      · rfl
      · simp [hmL]
    rw [hm] at hcons
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rw [show (fderiv ℝ F (ξ, w)) ((0 : Pos d), eV i) =
      iteratedFDeriv ℝ (L.length + 1) Y (ξ, w) (fun q : Fin (L.length + 1) => ((0 : Pos d), eV ((i :: L).get q))) from hcons]
    rfl

end KineticRiesz.Impl.LaneO.Packet
end
