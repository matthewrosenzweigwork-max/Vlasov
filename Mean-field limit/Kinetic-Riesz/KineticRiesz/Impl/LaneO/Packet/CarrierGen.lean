module

public import KineticRiesz.Impl.LaneO.Packet.CarrierSmooth
public import KineticRiesz.Impl.LaneO.Packet.CarrierMat
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Lane O: lem:packet S-F1, derivative of each generator (support for T1)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Reviewer: X. For `C^∞` `Φ`, `G` with `det D_wΦ ≠ 0` and every generator `v`:
`∂_{w_l} (genVal Φ G · v) = evalAt Φ G · (Dgen l v)`. The cases are: `gv`, `pv` by the definition of `pdList`; `bv` by the derivative of `Ring.inverse`
(`-J⁻¹ (∂_l J) J⁻¹`); `dv` by Jacobi's formula (`CarrierMat.fderiv_det_apply`). Uses the staged carrier definitions (TopCarrier). -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier MvPolynomial

variable {d : ℕ}

theorem differentiable_fderiv_of_contDiff {Φ : Pos d → Pos d}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) : Differentiable ℝ (fderiv ℝ Φ) :=
  (hΦ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) le_rfl).differentiable (by simp)

theorem pd_coordFn {Φ : Pos d → Pos d} (hΦ : Differentiable ℝ Φ) (c e : Fin d) (w : Pos d) :
    pd e (coordFn c Φ) w = inner ℝ (eV c) (fderiv ℝ Φ w (eV e)) := by
  have h : HasFDerivAt (coordFn c Φ) ((innerSL ℝ (eV c)).comp (fderiv ℝ Φ w)) w :=
    (innerSL ℝ (eV c)).hasFDerivAt.comp w (hΦ w).hasFDerivAt
  show fderiv ℝ (coordFn c Φ) w (eV e) = _
  rw [h.fderiv]
  rfl

/-- `∂_{w_l} J_{ce} = ∂_l ∂_e Φ_c`, as an entry of `∂_l J`. -/
theorem pdList_two_coordFn {Φ : Pos d → Pos d} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (l e c : Fin d) (w : Pos d) :
    pdList [l, e] (coordFn c Φ) w = inner ℝ (eV c) (fderiv ℝ (fderiv ℝ Φ) w (eV l) (eV e)) := by
  have hdΦ : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hfun : pd e (coordFn c Φ) = fun w' => inner ℝ (eV c) (fderiv ℝ Φ w' (eV e)) :=
    funext fun w' => pd_coordFn hdΦ c e w'
  have h : HasFDerivAt (fun w' => inner ℝ (eV c) (fderiv ℝ Φ w' (eV e)))
      (((innerSL ℝ (eV c)).comp (ContinuousLinearMap.apply ℝ (Pos d) (eV e))).comp
        (fderiv ℝ (fderiv ℝ Φ) w)) w :=
    ((innerSL ℝ (eV c)).comp (ContinuousLinearMap.apply ℝ (Pos d) (eV e))).hasFDerivAt.comp w
      ((differentiable_fderiv_of_contDiff hΦ) w).hasFDerivAt
  show pd l (pd e (coordFn c Φ)) w = _
  rw [hfun]
  show fderiv ℝ (fun w' => inner ℝ (eV c) (fderiv ℝ Φ w' (eV e))) w (eV l) = _
  rw [h.fderiv]
  rfl

theorem inner_mul_mul_apply (a b : Fin d) (B H : Pos d →L[ℝ] Pos d) :
    inner ℝ (eV a) ((B * H * B) (eV b)) =
      ∑ c : Fin d, ∑ e : Fin d,
        inner ℝ (eV a) (B (eV c)) * inner ℝ (eV c) (H (eV e)) * inner ℝ (eV e) (B (eV b)) := by
  rw [mul_assoc, inner_mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The derivative of the value of each generator. -/
theorem pd_genVal {Φ : Pos d → Pos d} {G : Pos d → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hdet : ∀ w, (fderiv ℝ Φ w).det ≠ 0)
    (l : Fin d) (v : TVar d) (w : Pos d) :
    pd l (fun w' => genVal Φ G w' v) w = evalAt Φ G w (Dgen l v) := by
  have hJd : Differentiable ℝ (fderiv ℝ Φ) := differentiable_fderiv_of_contDiff hΦ
  cases v with
  | gv L =>
    simp only [evalAt, Dgen, eval_X, genVal]
    rfl
  | pv a L h =>
    simp only [evalAt, Dgen, eval_X, genVal]
    rfl
  | dv =>
    have hdetd : Differentiable ℝ (fun f : Pos d →L[ℝ] Pos d => f.det) :=
      (contDiff_det_euclid d).differentiable (by simp)
    have hD : HasFDerivAt (fun w' => (fderiv ℝ Φ w').det)
        ((fderiv ℝ (fun f : Pos d →L[ℝ] Pos d => f.det) (fderiv ℝ Φ w)).comp
          (fderiv ℝ (fderiv ℝ Φ) w)) w :=
      (hdetd (fderiv ℝ Φ w)).hasFDerivAt.comp w (hJd w).hasFDerivAt
    have hne := hdet w
    have hinv : HasFDerivAt ((fun x : ℝ => x⁻¹) ∘ fun w' => (fderiv ℝ Φ w').det)
        ((-(((fderiv ℝ Φ w).det) ^ 2)⁻¹) •
          ((fderiv ℝ (fun f : Pos d →L[ℝ] Pos d => f.det) (fderiv ℝ Φ w)).comp
            (fderiv ℝ (fderiv ℝ Φ) w))) w :=
      HasDerivAt.comp_hasFDerivAt w (hasDerivAt_inv hne) hD
    show fderiv ℝ (fun w' => ((fderiv ℝ Φ w').det)⁻¹) w (eV l) = _
    rw [show (fun w' => ((fderiv ℝ Φ w').det)⁻¹) =
      (fun x : ℝ => x⁻¹) ∘ fun w' => (fderiv ℝ Φ w').det from rfl, hinv.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [fderiv_det_apply _ _ (isUnit_of_det_ne_zero _ hne)]
    simp only [evalAt, Dgen, map_neg, map_mul, map_sum, eval_X, genVal, Bent, Jinv]
    simp_rw [pdList_two_coordFn hΦ]
    field_simp
  | bv a b =>
    obtain ⟨u, hu⟩ := isUnit_of_det_ne_zero _ (hdet w)
    have hinv0 := hasFDerivAt_ringInverse (𝕜 := ℝ) (R := Pos d →L[ℝ] Pos d) u
    rw [hu] at hinv0
    have hB := hinv0.comp w (hJd w).hasFDerivAt
    have hBent : HasFDerivAt (fun w' => Bent (Jinv Φ) a b w') _ w :=
      ((innerSL ℝ (eV a)).comp (ContinuousLinearMap.apply ℝ (Pos d) (eV b))).hasFDerivAt.comp w hB
    have hBw : Ring.inverse (fderiv ℝ Φ w) = (↑u⁻¹ : Pos d →L[ℝ] Pos d) := by
      rw [← hu, Ring.inverse_unit]
    show fderiv ℝ (fun w' => Bent (Jinv Φ) a b w') w (eV l) = _
    rw [hBent.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply, map_neg]
    rw [inner_mul_mul_apply]
    simp only [evalAt, Dgen, map_neg, map_mul, map_sum, eval_X, genVal, Bent, Jinv]
    simp_rw [pdList_two_coordFn hΦ, hBw]

end KineticRiesz.Impl.LaneO.Packet
end
