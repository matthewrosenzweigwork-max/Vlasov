module

public import KineticRiesz.Impl.LaneO.Packet.CarrierSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Lane O: lem:packet S-F1, theorem T2 (chain rule for the inverse)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Reviewer: X. Statement is the accepted S-F0 text `ChainRuleStmt` (SF0_Carrier_v4.lean l.133-139, hash 6b014854f1346bd2), expanded (rule C3).
`W` is only assumed differentiable: from `Φ ∘ W = id` the derivative is `fderiv W y = (D_wΦ (W y))⁻¹` (`fderiv_inverse_eq`), and the induction over `il` needs only the
smoothness of `DfunList Φ L F` (from `Φ`, `F` smooth and `det D_wΦ ≠ 0`). -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier

variable {d : ℕ}

theorem eq_sum_inner_smul (x : Pos d) : x = ∑ l : Fin d, inner ℝ (eV l) x • eV l := by
  have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x
  simpa using this.symm

theorem contDiff_Dfun {Φ : Pos d → Pos d} {F : Pos d → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (i : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Dfun Φ i F) :=
  ContDiff.sum fun l _ => (contDiff_bent (contDiff_jinv hΦ hdet) l i).mul (contDiff_pd hF l)

theorem contDiff_DfunList {Φ : Pos d → Pos d} {F : Pos d → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (il : List (Fin d)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (DfunList Φ il F) := by
  induction il with
  | nil => exact hF
  | cons i L ih => exact contDiff_Dfun hΦ hdet ih i

/-- `D_wΦ (W y) ∘ ∂_y W = id` forces `∂_y W = (D_wΦ (W y))⁻¹`. -/
theorem fderiv_inverse_eq {Φ W : Pos d → Pos d} (hΦ : Differentiable ℝ Φ) (hW : Differentiable ℝ W)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (hr : ∀ y, Φ (W y) = y) (y : Pos d) :
    fderiv ℝ W y = Jinv Φ (W y) := by
  have hc : HasFDerivAt (Φ ∘ W) ((fderiv ℝ Φ (W y)).comp (fderiv ℝ W y)) y :=
    (hΦ (W y)).hasFDerivAt.comp y (hW y).hasFDerivAt
  have hid : HasFDerivAt (Φ ∘ W) (ContinuousLinearMap.id ℝ (Pos d)) y := by
    rw [show Φ ∘ W = id from funext hr]
    exact hasFDerivAt_id y
  have hmul : fderiv ℝ Φ (W y) * fderiv ℝ W y = 1 := hc.unique hid
  obtain ⟨u, hu⟩ := isUnit_of_det_ne_zero _ (hdet (W y))
  have hB : Jinv Φ (W y) = (↑u⁻¹ : Pos d →L[ℝ] Pos d) := by
    show Ring.inverse (fderiv ℝ Φ (W y)) = _
    rw [← hu, Ring.inverse_unit]
  rw [hB]
  calc fderiv ℝ W y = ((↑u⁻¹ : Pos d →L[ℝ] Pos d) * ↑u) * fderiv ℝ W y := by rw [Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : Pos d →L[ℝ] Pos d) * ((fderiv ℝ Φ (W y)) * fderiv ℝ W y) := by rw [mul_assoc, hu]
    _ = ↑u⁻¹ := by rw [hmul, mul_one]

/-- (T2) The accepted statement `ChainRuleStmt d`, expanded. -/
theorem pdList_comp_inverse (Φ W : Pos d → Pos d) (F : Pos d → ℝ)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hW : Differentiable ℝ W)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (hr : ∀ y, Φ (W y) = y)
    (il : List (Fin d)) (y : Pos d) :
    pdList il (fun y' => F (W y')) y = DfunList Φ il F (W y) := by
  induction il generalizing y with
  | nil => rfl
  | cons i L ih =>
    have hfun : pdList L (fun y' => F (W y')) = fun y' => DfunList Φ L F (W y') := funext ih
    have hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (DfunList Φ L F) := contDiff_DfunList hΦ hdet hF L
    have hc : HasFDerivAt (fun y' => DfunList Φ L F (W y'))
        ((fderiv ℝ (DfunList Φ L F) (W y)).comp (fderiv ℝ W y)) y :=
      ((hH.differentiable (by simp)) (W y)).hasFDerivAt.comp y (hW y).hasFDerivAt
    show fderiv ℝ (pdList L (fun y' => F (W y'))) y (eV i) = _
    rw [hfun, hc.fderiv]
    show (fderiv ℝ (DfunList Φ L F) (W y)) ((fderiv ℝ W y) (eV i)) =
      ∑ l : Fin d, Bent (Jinv Φ) l i (W y) * pd l (DfunList Φ L F) (W y)
    rw [fderiv_inverse_eq (hΦ.differentiable (by simp)) hW hdet hr y]
    conv_lhs => rw [eq_sum_inner_smul (Jinv Φ (W y) (eV i)), map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl

end KineticRiesz.Impl.LaneO.Packet
end
