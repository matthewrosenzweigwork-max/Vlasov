module

public import KineticRiesz.Impl.LaneO.Packet.CarrierGen
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Lane O: lem:packet S-F1, theorems T1 (derivative intertwining), T1b (smoothness, explicit-binder form) and T1c (`D`-iterates of evaluated polynomials)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Reviewer: X. Statements are the accepted S-F0 texts `EvalSmoothStmt` (T1b, l.315-319, hash 039f0348b1c81dd0), `DerivEvalStmt` (SF0_Carrier_v4.lean l.125-130, hash 9a6ff667ba560cac)
and `EvalDopListStmt` (l.323-328, hash 2457a742fb6e1f67), expanded (rule C3). T1 is the induction over the carrier polynomial: constants, sums, and `p * X v`
(Leibniz rule for the derivation `Dpol l` against the product rule), with `pd_genVal` on the generators. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier MvPolynomial

variable {d : ℕ}

theorem pd_fun_add {f g : Pos d → ℝ} {w : Pos d} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w)
    (l : Fin d) : pd l (fun w' => f w' + g w') w = pd l f w + pd l g w := by
  unfold pd
  rw [fderiv_fun_add hf hg]
  rfl

theorem pd_fun_mul {f g : Pos d → ℝ} {w : Pos d} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w)
    (l : Fin d) : pd l (fun w' => f w' * g w') w = f w * pd l g w + g w * pd l f w := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]

/-- (T1b) The evaluated carrier polynomials are `C^∞` functions of `w`: the accepted statement `EvalSmoothStmt d`, expanded
(the proof is `contDiff_evalAt` of `CarrierSmooth`, stated there with implicit `Φ`, `G`). -/
theorem contDiff_evalAt_stmt (Φ : Pos d → Pos d) (G : Pos d → ℝ)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (p : TPoly d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => evalAt Φ G w p) :=
  contDiff_evalAt hΦ hG hdet p

/-- (T1) `∂_{w_l} (evalAt Φ G · p) = evalAt Φ G · (Dpol l p)`: the accepted statement `DerivEvalStmt d`, expanded. -/
theorem pd_evalAt (Φ : Pos d → Pos d) (G : Pos d → ℝ)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (l : Fin d) (p : TPoly d) (w : Pos d) :
    pd l (fun w' => evalAt Φ G w' p) w = evalAt Φ G w (Dpol l p) := by
  induction p using MvPolynomial.induction_on generalizing w with
  | C a =>
    simp [evalAt, pd, Dpol, MvPolynomial.derivation_C]
  | add p q hp hq =>
    have h1 : DifferentiableAt ℝ (fun w' => evalAt Φ G w' p) w :=
      ((contDiff_evalAt hΦ hG hdet p).differentiable (by simp)) w
    have h2 : DifferentiableAt ℝ (fun w' => evalAt Φ G w' q) w :=
      ((contDiff_evalAt hΦ hG hdet q).differentiable (by simp)) w
    have hsum : (fun w' => evalAt Φ G w' (p + q)) = fun w' => evalAt Φ G w' p + evalAt Φ G w' q := by
      funext w'
      simp [evalAt]
    rw [hsum, pd_fun_add h1 h2, hp, hq, map_add]
    simp [evalAt]
  | mul_X p v hp =>
    have h1 : DifferentiableAt ℝ (fun w' => evalAt Φ G w' p) w :=
      ((contDiff_evalAt hΦ hG hdet p).differentiable (by simp)) w
    have h2 : DifferentiableAt ℝ (fun w' => genVal Φ G w' v) w :=
      ((contDiff_genVal hΦ hG hdet v).differentiable (by simp)) w
    have hmul : (fun w' => evalAt Φ G w' (p * X v)) = fun w' => evalAt Φ G w' p * genVal Φ G w' v := by
      funext w'
      simp [evalAt]
    have hDX : Dpol l (X v) = Dgen l v := MvPolynomial.mkDerivation_X ℝ (Dgen l) v
    rw [hmul, pd_fun_mul h1 h2, hp, pd_genVal hΦ hdet l v w, Derivation.leibniz, hDX]
    simp only [evalAt, map_add, map_mul, smul_eq_mul, eval_X]

/-- One step of T1c: `D_i` of an evaluated polynomial is the evaluation of `Dop i`. -/
theorem Dfun_evalAt (Φ : Pos d → Pos d) (G : Pos d → ℝ)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (i : Fin d) (q : TPoly d) :
    Dfun Φ i (fun w => evalAt Φ G w q) = fun w => evalAt Φ G w (Dop i q) := by
  funext w
  show ∑ l : Fin d, Bent (Jinv Φ) l i w * pd l (fun w' => evalAt Φ G w' q) w =
    MvPolynomial.eval (genVal Φ G w) (∑ l : Fin d, X (TVar.bv l i) * Dpol l q)
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_evalAt Φ G hΦ hG hdet l q w, map_mul, eval_X]
  rfl

/-- (T1c) The accepted statement `EvalDopListStmt d`, expanded. -/
theorem DfunList_evalAt (Φ : Pos d → Pos d) (G : Pos d → ℝ)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0) (il : List (Fin d)) (p : TPoly d) :
    DfunList Φ il (fun w => evalAt Φ G w p) = fun w => evalAt Φ G w (DopList il p) := by
  induction il with
  | nil => rfl
  | cons i L ih =>
    show Dfun Φ i (DfunList Φ L (fun w => evalAt Φ G w p)) = fun w => evalAt Φ G w (Dop i (DopList L p))
    rw [ih]
    exact Dfun_evalAt Φ G hΦ hG hdet i (DopList L p)

end KineticRiesz.Impl.LaneO.Packet
end
