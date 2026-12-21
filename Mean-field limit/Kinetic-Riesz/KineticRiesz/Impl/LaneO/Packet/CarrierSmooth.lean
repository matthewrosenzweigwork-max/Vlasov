module

public import KineticRiesz.Impl.LaneO.Packet.TopCarrier
public import KineticRiesz.Impl.LaneO.Packet.DetSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Lane O: lem:packet S-F1 (carrier smoothness; support for T1/T1b/T2)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Reviewer: X. Every generator of the S-F0 carrier, evaluated on a `C^∞` slice `Φ`, `G` with `det D_wΦ ≠ 0`, is a `C^∞` function of `w`;
hence so is `evalAt Φ G · p` (T1b). Uses the staged carrier definitions (TopCarrier), Section0/0b and DetSmooth. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier MvPolynomial

variable {d : ℕ}

theorem isUnit_of_det_ne_zero (f : Pos d →L[ℝ] Pos d) (h : f.det ≠ 0) : IsUnit f :=
  ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.2
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))

theorem contDiff_pd {f : Pos d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (l : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd l f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem contDiff_pdList {f : Pos d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (L : List (Fin d)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pdList L f) := by
  induction L with
  | nil => exact hf
  | cons i L ih => exact contDiff_pd ih i

theorem contDiff_coordFn {Φ : Pos d → Pos d} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (a : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coordFn a Φ) :=
  contDiff_const.inner ℝ hΦ

theorem contDiff_jinv {Φ : Pos d → Pos d} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Jinv Φ) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  obtain ⟨u, hu⟩ := isUnit_of_det_ne_zero _ (hdet w)
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ring.inverse (fderiv ℝ Φ w) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact h1.comp w (hΦ.fderiv_right le_rfl).contDiffAt

theorem contDiff_bent {B : Pos d → (Pos d →L[ℝ] Pos d)} (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (l i : Fin d) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Bent B l i) :=
  contDiff_const.inner ℝ (hB.clm_apply contDiff_const)

theorem contDiff_inv_det {Φ : Pos d → Pos d} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => ((fderiv ℝ Φ w).det)⁻¹) :=
  ((contDiff_det_euclid d).comp (hΦ.fderiv_right le_rfl)).inv hdet

theorem contDiff_genVal {Φ : Pos d → Pos d} {G : Pos d → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (v : TVar d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => genVal Φ G w v) := by
  cases v with
  | bv l i => exact contDiff_bent (contDiff_jinv hΦ hdet) l i
  | dv => exact contDiff_inv_det hΦ hdet
  | gv L => exact contDiff_pdList hG L
  | pv a L h => exact contDiff_pdList (contDiff_coordFn hΦ a) L

/-- (T1b content) The evaluated carrier polynomials are `C^∞`. -/
theorem contDiff_evalAt {Φ : Pos d → Pos d} {G : Pos d → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (p : TPoly d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => evalAt Φ G w p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [evalAt] using contDiff_const
  | add p q hp hq => simpa [evalAt] using hp.add hq
  | mul_X p v hp => simpa [evalAt] using hp.mul (contDiff_genVal hΦ hG hdet v)

end KineticRiesz.Impl.LaneO.Packet
end
