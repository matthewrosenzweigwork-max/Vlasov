module

public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Lane O: lem:packet S-F1, theorems T7 (`pdList` is the iterated Fréchet derivative on the unit directions) and T7b (the `w`-slice bridge)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Reviewer: X. Statements are the accepted S-F0 texts `PdListIterStmt` (SF0_Carrier_v4.lean l.183-185, hash 0fb6524d0f949baf) and
`SliceIterStmt` (l.333-336, hash 54a4e59f7722b237), stated here with the expanded bodies (rule C3). The shared step is
`fderiv_iteratedFDeriv_cons`: `D(x ↦ D^k f x m) v = D^{k+1} f (v, m)`. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz KineticRiesz.Impl.LaneN.Packet

variable {d : ℕ}

/-- The derivative of `x ↦ D^k f x m` in the direction `v` is `D^{k+1} f x (v, m)`. -/
theorem fderiv_iteratedFDeriv_cons {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (k : ℕ) (x v : E) (m : Fin k → E) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ k f y m) x v = iteratedFDeriv ℝ (k + 1) f x (Fin.cons v m) := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    (hf.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))) x
  rw [fderiv_continuousMultilinear_apply_const hdiff, iteratedFDeriv_succ_apply_left]
  rfl

/-- (T7) `∂_{i_1}⋯∂_{i_n} f = D^n f (e_{i_1}, …, e_{i_n})`: the accepted statement `PdListIterStmt d`, expanded. -/
theorem pdList_eq_iteratedFDeriv (f : Pos d → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (L : List (Fin d)) (w : Pos d) :
    pdList L f w = iteratedFDeriv ℝ L.length f w (fun q => eV (L.get q)) := by
  induction L generalizing w with
  | nil =>
    simp [pdList, iteratedFDeriv_zero_apply]
  | cons i L ih =>
    have hfun : pdList L f = fun w' => iteratedFDeriv ℝ L.length f w' (fun q => eV (L.get q)) :=
      funext ih
    show fderiv ℝ (pdList L f) w (eV i) = _
    rw [hfun, fderiv_iteratedFDeriv_cons hf]
    have hm : (Fin.cons (eV i) (fun q : Fin L.length => eV (L.get q)) : Fin (L.length + 1) → Pos d) =
        fun q : Fin (L.length + 1) => eV ((i :: L).get q) := by
      funext q
      refine Fin.cases ?_ (fun q => ?_) q
      · rfl
      · simp
    rw [hm]
    rfl

end KineticRiesz.Impl.LaneO.Packet
end
