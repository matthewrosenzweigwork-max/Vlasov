module

public import KineticRiesz.Impl.LaneSF.Packet.CoeffReg
public import KineticRiesz.Impl.LaneO.Packet.TopCarrier
public import KineticRiesz.Impl.LaneN.Packet.Section0c
public import KineticRiesz.Impl.LaneO.Packet.SliceIter
public import KineticRiesz.Impl.LaneO.Packet.CarrierMat
public import KineticRiesz.Impl.LaneO.Packet.CarrierSmooth
public import KineticRiesz.Impl.LaneO.Packet.WBounds
public import KineticRiesz.Impl.LaneP.InvMatrixC2S0
public import KineticRiesz.Impl.LaneSF.Packet.TopBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # lem:packet S-F3b `coefficient_C2_after_substitution` (source l.7447-7454), lane SF

Statement: lane H, Workers/H/probes/SF3_CoeffC2_v1.lean l.33-43 (`CoeffC2Stmt d`, hash c324cbac8d05b9f7; file sha256 77528bcd...), pre-reviewed and accepted by lane X
(Workers/X/REVIEW_SF3B_STMT.md, non-vacuity and T4-feeds-CoeffC2 probes there).  The theorem `coeffC2_holds` states the expanded body (rule C3); the tie
`example : CoeffC2Stmt d := coeffC2_holds d` against H's text is kept in Workers/SF/probes (`CoeffC2_tie_*.lean`).

Route (Workers/SF/notes/SF3b_DESIGN.txt): every generator of weight `≤ 1` (`B`, `1/det J`, `G`, `∂G`, `∂²Φ_a`) evaluated at `(ξ, W ξ)` is `C^2` in `ξ` with norm
`≤ c K^(18 d + 5)`: `G`, `∂G`, `D²Y` components are continuous linear images of `D^j G`, `D^j Y` composed with `ξ ↦ (ξ, W ξ)` (`comp_bound`, Faà di Bruno of Mathlib);
`J = D_wY` is `C^2` with entries as above, `det J` a Leibniz polynomial in the entries (`det_ckBOn`), `1/det J` via the staged `LaneP.InvMatrixC2S0.inv_comp_C2_bound`
(scalar case), `B = J⁻¹ = (det J)⁻¹ adj J` (`inner_inverse_eq`, adjugate = determinant of an updated matrix).  T6 (`CoeffReg.coeffReg_holds`) then gives the polynomial bound
`C0 (c K^M)^deg`.  The support clause: off `fst '' tsupport G` the slice `G(ξ, ·)` vanishes identically, so every `∂^L G` generator is `0`, and a `G`-degree-1 polynomial
has a `G`-generator factor in each monomial.  No hypothesis beyond the statement's. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneSF.Packet.CoeffC2

open MvPolynomial KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier
  KineticRiesz.Impl.LaneO.Packet KineticRiesz.Impl.LaneSF.Packet KineticRiesz.Impl.LaneSF.Packet.CoeffReg
open scoped ContDiff Nat






section generic

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `D^{≤2}` of `g ∘ U` for `g` smooth with `D^{≤2} g ≤ B` and `U` of class `C^2` with `D^{1,2} U ≤ R`. -/
theorem comp_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {U : X → E} {B R : ℝ} (hg : ContDiff ℝ ∞ g) (hU : ContDiff ℝ 2 U) (hR : 1 ≤ R)
    (hgB : ∀ i : ℕ, i ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ B)
    (hUR : ∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ r U x‖ ≤ R) :
    CkBOn 2 (2 * B * R ^ 2) (g ∘ U) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (natCast_le_infty 2)
  refine ⟨hg2.comp hU, fun n hn x => ?_⟩
  have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := (2 : WithTop ℕ∞)) hg2 hU (n := n) (by exact_mod_cast hn) x
    (C := B) (D := R) (fun i hi => hgB i (hi.trans hn) _)
    (fun i hi1 hi2 => (hUR i hi1 (hi2.trans hn) x).trans (le_self_pow₀ hR (by omega)))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hgB 0 (by omega) (U 0))
  have hf : (n ! : ℝ) ≤ 2 := by interval_cases n <;> norm_num
  have hp : R ^ n ≤ R ^ 2 := pow_le_pow_right₀ hR hn
  refine key.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right hf hB) hp (by positivity) (by positivity)

/-- A continuous linear map of norm `≤ 1` does not increase `CkBOn 2` bounds. -/
theorem ckBOn_clm_comp {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (L : F →L[ℝ] F') (hL : ‖L‖ ≤ 1) {A : ℝ} {f : X → F} (hf : CkBOn 2 A f) : CkBOn 2 A (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp hf.1, fun j hj x => ?_⟩
  have h : ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ :=
    L.norm_iteratedFDeriv_comp_left ((hf.1.of_le (by exact_mod_cast hj)).contDiffAt) le_rfl
  calc ‖iteratedFDeriv ℝ j (fun x => L (f x)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ := h
    _ ≤ 1 * A := mul_le_mul hL (hf.2 j hj x) (norm_nonneg _) zero_le_one
    _ = A := one_mul _

theorem ckBOn_const_le (n : ℕ) {A c : ℝ} (hc : |c| ≤ A) : CkBOn n A (fun _ : X => c) := by
  have h := ckBOn_const_mul (X := X) c (ckBOn_const_one n)
  simp only [mul_one] at h
  exact ckBOn_mono hc h

theorem norm_apply_le_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : E) (hm : ‖m‖ ≤ 1) : ‖ContinuousLinearMap.apply ℝ F m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    simp only [ContinuousLinearMap.apply_apply, one_mul]
    exact (A.le_opNorm m).trans (mul_le_of_le_one_right (norm_nonneg _) hm)

/-- Determinant of a matrix of `CkBOn n A` entries (`A ≥ 1`). -/
theorem det_ckBOn (n d : ℕ) (M : X → Matrix (Fin d) (Fin d) ℝ) {A : ℝ}
    (h : ∀ a b, CkBOn n A (fun x => M x a b)) :
    CkBOn n ((Nat.factorial d : ℝ) * (2 ^ n) ^ (d + d) * A ^ d) (fun x => (M x).det) := by
  have hdet : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * ∏ i, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply']
  rw [hdet]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      CkBOn n (|(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| * ((2 ^ n) ^ (d + d) * A ^ d))
        (fun x => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * ∏ i, M x (σ i) i) := by
    intro σ _
    have hp := ckBOn_prod_pow (n := n) (K := A) (fun (i : Fin d) (x : X) => M x (σ i) i) (fun _ => 1)
      Finset.univ (fun i _ => h (σ i) i)
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
    exact ckBOn_const_mul _ hp
  have hsum := ckBOn_sum Finset.univ _ _ hterm
  refine ckBOn_mono (le_of_eq ?_) hsum
  have habs : ∀ σ : Equiv.Perm (Fin d), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  simp only [habs, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

end generic

section slice

variable {d : ℕ}

theorem norm_zero_single (i : Fin d) : ‖((0 : Pos d), eV i)‖ = 1 := by
  rw [Prod.norm_def, norm_zero, show ‖eV i‖ = 1 from KineticRiesz.Impl.LaneP.InvMatrixC2S0.norm_single_one i]
  simp

theorem fderiv_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Phase d → E}
    (hF : Differentiable ℝ F) (ξ w v : Pos d) :
    fderiv ℝ (fun w' : Pos d => F (ξ, w')) w v = fderiv ℝ F (ξ, w) ((0 : Pos d), v) := by
  have hι : HasFDerivAt (fun w' : Pos d => ((ξ, w') : Phase d))
      ((0 : Pos d →L[ℝ] Pos d).prod (ContinuousLinearMap.id ℝ (Pos d))) w :=
    (hasFDerivAt_const ξ w).prodMk (hasFDerivAt_id w)
  have h : HasFDerivAt (fun w' : Pos d => F (ξ, w'))
      ((fderiv ℝ F (ξ, w)).comp ((0 : Pos d →L[ℝ] Pos d).prod (ContinuousLinearMap.id ℝ (Pos d)))) w :=
    (hF (ξ, w)).hasFDerivAt.comp w hι
  rw [h.fderiv]
  rfl

theorem contDiff_iteratedFDeriv_infty {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) :=
  hf.iteratedFDeriv_right (by exact_mod_cast le_top)

theorem norm_inl_le : ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]

theorem norm_inr_le : ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]

/-- Derivatives of `ξ ↦ (ξ, W ξ)`. -/
theorem U_bound2 {W : Pos d → Pos d} {K : ℝ} (hW : ContDiff ℝ 2 W)
    (hK : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (ξ : Pos d) : ‖iteratedFDeriv ℝ j (fun ξ : Pos d => ((ξ, W ξ) : Phase d)) ξ‖ ≤ 1 + K := by
  have hsplit : (fun ξ : Pos d => ((ξ, W ξ) : Phase d)) =
      fun ξ => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) ξ + ((ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) ∘ W) ξ := by
    funext ξ
    simp
  have hcd : ContDiffAt ℝ (j : ℕ) ((ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) ∘ W) ξ :=
    ((ContinuousLinearMap.inr ℝ (Pos d) (Pos d)).contDiff.comp hW).contDiffAt.of_le (by exact_mod_cast hj2)
  rw [hsplit]
  refine (norm_iteratedFDeriv_clm_add_le (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) hj1 hcd).trans ?_
  have h1 : ‖iteratedFDeriv ℝ j ((ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) ∘ W) ξ‖ ≤
      ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ * ‖iteratedFDeriv ℝ j W ξ‖ :=
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)).norm_iteratedFDeriv_comp_left
      (hW.contDiffAt.of_le (by exact_mod_cast hj2)) le_rfl
  have h2 := hK j hj1 hj2 ξ
  have h3 : ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ * ‖iteratedFDeriv ℝ j W ξ‖ ≤ K := by
    simpa using mul_le_mul norm_inr_le h2 (norm_nonneg _) zero_le_one
  have h4 := norm_inl_le (d := d)
  linarith

theorem U_contDiff {W : Pos d → Pos d} (hW : ContDiff ℝ 2 W) :
    ContDiff ℝ 2 (fun ξ : Pos d => ((ξ, W ξ) : Phase d)) := contDiff_id.prodMk hW

theorem U_bound3 {W : Pos d → Pos d} {K : ℝ} (hK1 : 1 ≤ K) (hW : ContDiff ℝ 2 W)
    (hK : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K) :
    ∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ r (fun ξ : Pos d => ((ξ, W ξ) : Phase d)) ξ‖ ≤ 2 * K :=
  fun r h1 h2 ξ => (U_bound2 hW hK h1 h2 ξ).trans (by linarith)

end slice

section gens

variable {d : ℕ} {K : ℝ} {Y : Phase d → Pos d} {G : Phase d → ℝ} {W : Pos d → Pos d}

theorem gen_gv0 (hK : 1 ≤ K) (hG : ContDiff ℝ ∞ G)
    (hGb : ∀ i : ℕ, i ≤ 3 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i G p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K) :
    CkBOn 2 (2 * K * (2 * K) ^ 2) (fun ξ : Pos d => genValPh Y G (ξ, W ξ) (TVar.gv [])) :=
  comp_bound (g := G) (U := fun ξ : Pos d => ((ξ, W ξ) : Phase d)) hG (U_contDiff hW) (by linarith)
    (fun i hi p => hGb i (by omega) p) (U_bound3 hK hW hWb)

theorem gen_gv1 (hK : 1 ≤ K) (hG : ContDiff ℝ ∞ G)
    (hGb : ∀ i : ℕ, i ≤ 3 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i G p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K) (i : Fin d) :
    CkBOn 2 (2 * K * (2 * K) ^ 2) (fun ξ : Pos d => genValPh Y G (ξ, W ξ) (TVar.gv [i])) := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have e : (fun ξ : Pos d => genValPh Y G (ξ, W ξ) (TVar.gv [i])) =
      (fun p : Phase d => fderiv ℝ G p ((0 : Pos d), eV i)) ∘ (fun ξ : Pos d => ((ξ, W ξ) : Phase d)) := by
    funext ξ
    exact fderiv_slice hGd ξ (W ξ) (eV i)
  rw [e]
  have hg : ContDiff ℝ ∞ (fun p : Phase d => fderiv ℝ G p ((0 : Pos d), eV i)) :=
    (hG.fderiv_right le_rfl).clm_apply contDiff_const
  refine comp_bound hg (U_contDiff hW) (by linarith) (fun k hk p => ?_) (U_bound3 hK hW hWb)
  have h1 : ‖iteratedFDeriv ℝ k ((ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), eV i)) ∘ fderiv ℝ G) p‖ ≤
      ‖ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), eV i)‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ G) p‖ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), eV i)).norm_iteratedFDeriv_comp_left
      (((hG.fderiv_right le_rfl).of_le (natCast_le_infty k)).contDiffAt) le_rfl
  rw [norm_iteratedFDeriv_fderiv] at h1
  have h2 := norm_apply_le_one (F := ℝ) ((0 : Pos d), eV i) (norm_zero_single i).le
  refine h1.trans ?_
  calc ‖ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), eV i)‖ * ‖iteratedFDeriv ℝ (k + 1) G p‖ ≤ 1 * K :=
        mul_le_mul h2 (hGb (k + 1) (by omega) p) (norm_nonneg _) zero_le_one
    _ = K := one_mul K

theorem gen_pv2 (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K)
    (a l e : Fin d) :
    CkBOn 2 (2 * K * (2 * K) ^ 2)
      (fun ξ : Pos d => genValPh Y G (ξ, W ξ) (TVar.pv a [l, e] (by simp))) := by
  set mm : Fin 2 → Phase d := fun q => ((0 : Pos d), eV ([l, e].get q)) with hmm
  have hmm1 : ∀ q, ‖mm q‖ = 1 := fun q => norm_zero_single _
  set Λ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) (Pos d) →L[ℝ] ℝ :=
    (innerSL ℝ (eV a)).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) (Pos d) mm) with hΛ
  have hΛ' : ∀ A, Λ A = inner ℝ (eV a) (A mm) := fun A => rfl
  have hΛn : ‖Λ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [hΛ']
    calc ‖inner ℝ (eV a) (A mm)‖ ≤ ‖eV a‖ * ‖A mm‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖A‖ * ∏ q, ‖mm q‖) := by
          rw [show ‖eV a‖ = 1 from KineticRiesz.Impl.LaneP.InvMatrixC2S0.norm_single_one a]
          exact mul_le_mul_of_nonneg_left (A.le_opNorm mm) zero_le_one
      _ = 1 * ‖A‖ := by simp [hmm1]
  have hD2 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 Y) := contDiff_iteratedFDeriv_infty hY 2
  have e1 : (fun ξ : Pos d => genValPh Y G (ξ, W ξ) (TVar.pv a [l, e] (by simp))) =
      (fun p : Phase d => Λ (iteratedFDeriv ℝ 2 Y p)) ∘ (fun ξ : Pos d => ((ξ, W ξ) : Phase d)) := by
    funext ξ
    exact pdList_slice_eq_iteratedFDeriv Y hY ξ (W ξ) a [l, e]
  rw [e1]
  have hg : ContDiff ℝ ∞ (fun p : Phase d => Λ (iteratedFDeriv ℝ 2 Y p)) := Λ.contDiff.comp hD2
  refine comp_bound hg (U_contDiff hW) (by linarith) (fun k hk p => ?_) (U_bound3 hK hW hWb)
  have h1 : ‖iteratedFDeriv ℝ k (Λ ∘ iteratedFDeriv ℝ 2 Y) p‖ ≤
      ‖Λ‖ * ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ 2 Y) p‖ :=
    Λ.norm_iteratedFDeriv_comp_left ((hD2.of_le (natCast_le_infty k)).contDiffAt) le_rfl
  rw [norm_iteratedFDeriv_iteratedFDeriv'] at h1
  refine h1.trans ?_
  calc ‖Λ‖ * ‖iteratedFDeriv ℝ (k + 2) Y p‖ ≤ 1 * K :=
        mul_le_mul hΛn (hYb (k + 2) (by omega) (by omega) p) (norm_nonneg _) zero_le_one
    _ = K := one_mul K

/-- The slice Jacobian `ξ ↦ D_w Y(ξ, W ξ)` is `C^2` with bound `2K(2K)^2`. -/
theorem jac_ckBOn (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K) :
    CkBOn 2 (2 * K * (2 * K) ^ 2) (fun ξ : Pos d => fderiv ℝ (fun w => Y (ξ, w)) (W ξ)) := by
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  set Lc : (Phase d →L[ℝ] Pos d) →L[ℝ] (Pos d →L[ℝ] Pos d) :=
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) with hLc
  have hLcn : ‖Lc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    show ‖A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤ 1 * ‖A‖
    calc ‖A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤
          ‖A‖ * ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ := A.opNorm_comp_le _
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left norm_inr_le (norm_nonneg _)
      _ = 1 * ‖A‖ := by ring
  have h1 : CkBOn 2 (2 * K * (2 * K) ^ 2) ((fderiv ℝ Y) ∘ (fun ξ : Pos d => ((ξ, W ξ) : Phase d))) := by
    refine comp_bound (hY.fderiv_right le_rfl) (U_contDiff hW) (by linarith) (fun i hi p => ?_) (U_bound3 hK hW hWb)
    rw [norm_iteratedFDeriv_fderiv]
    exact hYb (i + 1) (by omega) (by omega) p
  have h2 := ckBOn_clm_comp Lc hLcn h1
  have e : (fun ξ : Pos d => fderiv ℝ (fun w => Y (ξ, w)) (W ξ)) =
      fun ξ => Lc (fderiv ℝ Y ((ξ, W ξ) : Phase d)) := by
    funext ξ
    refine ContinuousLinearMap.ext fun v => ?_
    exact fderiv_slice hYd ξ (W ξ) v
  rw [e]
  exact h2

theorem entry_ckBOn (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K)
    (a b : Fin d) :
    CkBOn 2 (2 * K * (2 * K) ^ 2) (fun ξ : Pos d => matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)) a b) := by
  have h := ckBOn_clm_comp (KineticRiesz.Impl.LaneP.InvMatrixC2S0.entryCLM a b)
    (KineticRiesz.Impl.LaneP.InvMatrixC2S0.norm_entryCLM_le a b) (jac_ckBOn hK hY hYb hW hWb)
  have e : (fun ξ : Pos d => matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)) a b) =
      fun ξ => KineticRiesz.Impl.LaneP.InvMatrixC2S0.entryCLM a b (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)) := by
    funext ξ
    exact matOf_apply _ a b
  rw [e]
  exact h

theorem det_J_ckBOn (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K) :
    CkBOn 2 ((Nat.factorial d : ℝ) * (2 ^ 2) ^ (d + d) * (2 * K * (2 * K) ^ 2) ^ d)
      (fun ξ : Pos d => (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)).det) := by
  have h := det_ckBOn 2 d (fun ξ : Pos d => matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)))
    (fun a b => entry_ckBOn hK hY hYb hW hWb a b)
  have e : (fun ξ : Pos d => (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)).det) =
      fun ξ => (matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ))).det := by
    funext ξ
    exact det_eq_matOf _
  rw [e]
  exact h

theorem adj_ckBOn (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K)
    (l i : Fin d) :
    CkBOn 2 ((Nat.factorial d : ℝ) * (2 ^ 2) ^ (d + d) * (2 * K * (2 * K) ^ 2) ^ d)
      (fun ξ : Pos d => (matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ))).adjugate l i) := by
  have hA1 : 1 ≤ 2 * K * (2 * K) ^ 2 := by
    have h2 : 1 ≤ (2 * K) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have e : (fun ξ : Pos d => (matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ))).adjugate l i) =
      fun ξ => ((matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ))).updateRow i (Pi.single l 1)).det := by
    funext ξ
    rw [Matrix.adjugate_apply]
  rw [e]
  refine det_ckBOn 2 d _ (fun a b => ?_)
  by_cases hab : a = i
  · have e2 : (fun ξ : Pos d => ((matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ))).updateRow i (Pi.single l 1)) a b) =
        fun _ => (Pi.single l (1 : ℝ) : Fin d → ℝ) b := by
      funext ξ
      simp [Matrix.updateRow_apply, hab]
    rw [e2]
    refine ckBOn_const_le 2 ?_
    rw [Pi.single_apply]
    split_ifs <;> simp <;> linarith
  · have e2 : (fun ξ : Pos d => ((matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ))).updateRow i (Pi.single l 1)) a b) =
        fun ξ => matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)) a b := by
      funext ξ
      simp [Matrix.updateRow_apply, hab]
    rw [e2]
    exact ckBOn_mono (le_of_eq rfl) (entry_ckBOn hK hY hYb hW hWb a b)

end gens

section inv

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `u⁻¹` is `C^2` when `u` is `C^2` with `D^{≤2} u ≤ A` and `|u| ≥ 1/K` (scalar case of `inv_comp_C2_bound`). -/
theorem inv_ckBOn {u : X → ℝ} {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (hu : CkBOn 2 A u)
    (hne : ∀ x, 1 ≤ K * |u x|) :
    CkBOn 2 (A * K + (A * K) ^ 3 + 2 * (A * K) ^ 5) (fun x => (u x)⁻¹) := by
  have hιn : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hu0 : ∀ x, u x ≠ 0 := fun x h => by
    have := hne x
    rw [h, abs_zero, mul_zero] at this
    linarith
  have hQ' : CkBOn 2 A (fun x => (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u x)) :=
    ckBOn_clm_comp _ hιn hu
  have hunit : ∀ r : ℝ, r ≠ 0 → ∃ v : (ℝ →L[ℝ] ℝ)ˣ, (v : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.mul ℝ ℝ r ∧
      ((v⁻¹ : (ℝ →L[ℝ] ℝ)ˣ) : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.mul ℝ ℝ r⁻¹ := by
    intro r hr
    refine ⟨⟨ContinuousLinearMap.mul ℝ ℝ r, ContinuousLinearMap.mul ℝ ℝ r⁻¹, ?_, ?_⟩, rfl, rfl⟩
    · ext
      simp [mul_inv_cancel₀ hr]
    · ext
      simp [inv_mul_cancel₀ hr]
  have hIsUnit : ∀ x, IsUnit (ContinuousLinearMap.mul ℝ ℝ (u x)) := fun x => by
    obtain ⟨v, hv, -⟩ := hunit _ (hu0 x)
    exact ⟨v, hv⟩
  have hinvEq : ∀ x, Ring.inverse (ContinuousLinearMap.mul ℝ ℝ (u x)) =
      ContinuousLinearMap.mul ℝ ℝ (u x)⁻¹ := fun x => by
    obtain ⟨v, hv, hv'⟩ := hunit _ (hu0 x)
    rw [← hv, Ring.inverse_unit, hv']
  have hAK : A ≤ A * K ∧ K ≤ A * K := ⟨by nlinarith, by nlinarith⟩
  have hinvb : ∀ x, ‖Ring.inverse (ContinuousLinearMap.mul ℝ ℝ (u x))‖ ≤ A * K := fun x => by
    rw [hinvEq]
    have h1 : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u x)⁻¹‖ ≤
        ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ‖(u x)⁻¹‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖(u x)⁻¹‖ ≤ K := by
      have hpos : 0 < |u x| := abs_pos.2 (hu0 x)
      rw [norm_inv, Real.norm_eq_abs]
      calc |u x|⁻¹ = |u x|⁻¹ * 1 := (mul_one _).symm
        _ ≤ |u x|⁻¹ * (K * |u x|) := mul_le_mul_of_nonneg_left (hne x) (inv_nonneg.2 hpos.le)
        _ = K := by field_simp
    calc ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u x)⁻¹‖
        ≤ ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ‖(u x)⁻¹‖ := h1
      _ ≤ 1 * K := mul_le_mul hιn h2 (norm_nonneg _) zero_le_one
      _ ≤ A * K := by nlinarith
  have hres := KineticRiesz.Impl.LaneP.InvMatrixC2S0.inv_comp_C2_bound
    (Q := fun x => (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u x)) (K := A * K) hQ'.1
    (fun j hj x => (hQ'.2 j hj x).trans hAK.1) hIsUnit hinvb
  have hF : CkBOn 2 (A * K + (A * K) ^ 3 + 2 * (A * K) ^ 5)
      (fun x => Ring.inverse ((ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u x))) := hres
  have hev := ckBOn_clm_comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (norm_apply_le_one (F := ℝ) 1 (by simp)) hF
  have e : (fun x => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
      (Ring.inverse ((ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u x)))) = fun x => (u x)⁻¹ := by
    funext x
    rw [hinvEq]
    simp
  rw [e] at hev
  exact hev

end inv

/-- The constant `Au` bounding determinants and adjugate entries of the slice Jacobian. -/
noncomputable def AuC (d : ℕ) (K : ℝ) : ℝ :=
  (Nat.factorial d : ℝ) * (2 ^ 2) ^ (d + d) * (2 * K * (2 * K) ^ 2) ^ d

theorem one_le_AuC (d : ℕ) {K : ℝ} (hK : 1 ≤ K) : 1 ≤ AuC d K := by
  have hd1 : (1 : ℝ) ≤ (d ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
  have h4 : (1 : ℝ) ≤ (2 ^ 2) ^ (d + d) := one_le_pow₀ (by norm_num)
  have hA : (1 : ℝ) ≤ 2 * K * (2 * K) ^ 2 := by
    have h2 : 1 ≤ (2 * K) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 h4) (one_le_pow₀ hA)

section gens2

variable {d : ℕ} {K : ℝ} {Y : Phase d → Pos d} {G : Phase d → ℝ} {W : Pos d → Pos d}

theorem gen_dv (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K)
    (hdet : ∀ p : Phase d, 1 ≤ K * |(fderiv ℝ (fun w => Y (p.1, w)) p.2).det|) :
    CkBOn 2 (AuC d K * K + (AuC d K * K) ^ 3 + 2 * (AuC d K * K) ^ 5)
      (fun ξ : Pos d => genValPh Y G (ξ, W ξ) TVar.dv) :=
  inv_ckBOn (u := fun ξ : Pos d => (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)).det) (A := AuC d K) (K := K)
    (one_le_AuC d hK) hK (det_J_ckBOn hK hY hYb hW hWb) (fun ξ => hdet (ξ, W ξ))

theorem inner_inverse_eq (T : Pos d →L[ℝ] Pos d) (hT : T.det ≠ 0) (l i : Fin d) :
    inner ℝ (eV l) (Ring.inverse T (eV i)) = (T.det)⁻¹ * (matOf d T).adjugate l i := by
  have hu : IsUnit T := isUnit_of_det_ne_zero T hT
  have h1 : T * Ring.inverse T = 1 := Ring.mul_inverse_cancel T hu
  have h2 : matOf d T * matOf d (Ring.inverse T) = 1 := by rw [← matOf_mul, h1, matOf_one]
  have h3 : (matOf d T)⁻¹ = matOf d (Ring.inverse T) := Matrix.inv_eq_right_inv h2
  rw [← matOf_apply, ← h3, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, det_eq_matOf]

theorem gen_bv (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K)
    (hdet : ∀ p : Phase d, 1 ≤ K * |(fderiv ℝ (fun w => Y (p.1, w)) p.2).det|) (l i : Fin d) :
    CkBOn 2 (2 ^ 2 * (AuC d K * K + (AuC d K * K) ^ 3 + 2 * (AuC d K * K) ^ 5) * AuC d K)
      (fun ξ : Pos d => genValPh Y G (ξ, W ξ) (TVar.bv l i)) := by
  have hinv := gen_dv (G := G) hK hY hYb hW hWb hdet
  have hadj := adj_ckBOn hK hY hYb hW hWb l i
  have hm := ckBOn_mul hinv hadj
  have e : (fun ξ : Pos d => genValPh Y G (ξ, W ξ) (TVar.bv l i)) =
      fun ξ => genValPh Y G (ξ, W ξ) TVar.dv *
        (matOf d (fderiv ℝ (fun w => Y (ξ, w)) (W ξ))).adjugate l i := by
    funext ξ
    have hne : (fderiv ℝ (fun w => Y (ξ, w)) (W ξ)).det ≠ 0 := by
      intro h0
      have h1 := hdet (ξ, W ξ)
      change 1 ≤ K * |(fderiv ℝ (fun w => Y (ξ, w)) (W ξ)).det| at h1
      rw [h0, abs_zero, mul_zero] at h1
      linarith
    exact inner_inverse_eq _ hne l i
  rw [e]
  exact hm

theorem poly_bounds {K κ A Au : ℝ} (d : ℕ) (hK : 1 ≤ K) (hκ : κ = (d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d)
    (hA : A = 2 * K * (2 * K) ^ 2) (hAu : Au = (d ! : ℝ) * (2 ^ 2) ^ (d + d) * A ^ d) :
    1 ≤ κ ∧ 1 ≤ Au ∧ A ≤ 16 * κ ^ 6 * K ^ (18 * d + 5) ∧
    Au * K + (Au * K) ^ 3 + 2 * (Au * K) ^ 5 ≤ 16 * κ ^ 6 * K ^ (18 * d + 5) ∧
    2 ^ 2 * (Au * K + (Au * K) ^ 3 + 2 * (Au * K) ^ 5) * Au ≤ 16 * κ ^ 6 * K ^ (18 * d + 5) := by
  have hd1 : (1 : ℝ) ≤ (d ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
  have h4 : (1 : ℝ) ≤ (2 ^ 2) ^ (d + d) := one_le_pow₀ (by norm_num)
  have h8 : (1 : ℝ) ≤ 8 ^ d := one_le_pow₀ (by norm_num)
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 h4) h8
  have hκ0 : 0 ≤ κ := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hKp : ∀ m : ℕ, 1 ≤ K ^ m := fun m => one_le_pow₀ hK
  have hAu' : Au = κ * K ^ (3 * d) := by rw [hAu, hA, hκ]; ring
  have hAu1 : 1 ≤ Au := by rw [hAu']; exact one_le_mul_of_one_le_of_one_le hκ1 (hKp _)
  have hK0' : Au * K = κ * K ^ (3 * d + 1) := by rw [hAu']; ring
  have hK01 : 1 ≤ Au * K := by rw [hK0']; exact one_le_mul_of_one_le_of_one_le hκ1 (hKp _)
  have hK05 : (Au * K) ^ 5 = κ ^ 5 * K ^ (15 * d + 5) := by rw [hK0']; ring
  have hκp : ∀ m : ℕ, 1 ≤ κ ^ m := fun m => one_le_pow₀ hκ1
  have hI : Au * K + (Au * K) ^ 3 + 2 * (Au * K) ^ 5 ≤ 4 * (κ ^ 5 * K ^ (15 * d + 5)) := by
    have h1 : Au * K ≤ (Au * K) ^ 5 := le_self_pow₀ hK01 (by norm_num)
    have h3 : (Au * K) ^ 3 ≤ (Au * K) ^ 5 := pow_le_pow_right₀ hK01 (by norm_num)
    rw [hK05] at h1 h3
    rw [hK05]
    linarith
  have hK6 : K ^ (15 * d + 5) ≤ K ^ (18 * d + 5) := pow_le_pow_right₀ hK (by omega)
  have hκ56 : κ ^ 5 ≤ κ ^ 6 := pow_le_pow_right₀ hκ1 (by norm_num)
  refine ⟨hκ1, hAu1, ?_, ?_, ?_⟩
  · rw [hA]
    have h3 : K ^ 3 ≤ K ^ (18 * d + 5) := pow_le_pow_right₀ hK (by omega)
    have h8' : (8 : ℝ) ≤ 16 * κ ^ 6 := by nlinarith [hκp 6]
    calc 2 * K * (2 * K) ^ 2 = 8 * K ^ 3 := by ring
      _ ≤ 16 * κ ^ 6 * K ^ (18 * d + 5) := mul_le_mul h8' h3 (by positivity) (by positivity)
  · calc Au * K + (Au * K) ^ 3 + 2 * (Au * K) ^ 5 ≤ 4 * (κ ^ 5 * K ^ (15 * d + 5)) := hI
      _ ≤ 16 * κ ^ 6 * K ^ (18 * d + 5) := by
        have h5 : 4 * κ ^ 5 ≤ 16 * κ ^ 6 := by nlinarith [hκp 5]
        calc 4 * (κ ^ 5 * K ^ (15 * d + 5)) = 4 * κ ^ 5 * K ^ (15 * d + 5) := by ring
          _ ≤ 16 * κ ^ 6 * K ^ (18 * d + 5) := mul_le_mul h5 hK6 (by positivity) (by positivity)
  · have hI0 : 0 ≤ Au * K + (Au * K) ^ 3 + 2 * (Au * K) ^ 5 := by positivity
    calc 2 ^ 2 * (Au * K + (Au * K) ^ 3 + 2 * (Au * K) ^ 5) * Au
        ≤ 2 ^ 2 * (4 * (κ ^ 5 * K ^ (15 * d + 5))) * (κ * K ^ (3 * d)) := by
          rw [← hAu']
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (by norm_num)) (by linarith)
      _ = 16 * κ ^ 6 * K ^ (18 * d + 5) := by ring

theorem gen_bound {d : ℕ} {K : ℝ} {Y : Phase d → Pos d} {G : Phase d → ℝ} {W : Pos d → Pos d}
    (hK : 1 ≤ K) (hY : ContDiff ℝ ∞ Y)
    (hYb : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K)
    (hdet : ∀ p : Phase d, 1 ≤ K * |(fderiv ℝ (fun w => Y (p.1, w)) p.2).det|)
    (hG : ContDiff ℝ ∞ G) (hGb : ∀ i : ℕ, i ≤ 3 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i G p‖ ≤ K)
    (hW : ContDiff ℝ 2 W) (hWb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K)
    (v : TVar d) (hv : twt v ≤ 1) :
    CkBOn 2 (16 * ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6 * K ^ (18 * d + 5))
      (fun ξ : Pos d => genValPh Y G (ξ, W ξ) v) := by
  obtain ⟨-, -, hAb, hIb, hbvb⟩ := poly_bounds (κ := (d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d)
    (A := 2 * K * (2 * K) ^ 2) (Au := AuC d K) d hK rfl rfl rfl
  cases v with
  | bv l i => exact ckBOn_mono hbvb (gen_bv hK hY hYb hW hWb hdet l i)
  | dv => exact ckBOn_mono hIb (gen_dv hK hY hYb hW hWb hdet)
  | gv L =>
    rcases L with _ | ⟨i, _ | ⟨j, L⟩⟩
    · exact ckBOn_mono hAb (gen_gv0 hK hG hGb hW hWb)
    · exact ckBOn_mono hAb (gen_gv1 hK hG hGb hW hWb i)
    · exact absurd hv (by simp [twt])
  | pv a L h =>
    rcases L with _ | ⟨l, _ | ⟨e, _ | ⟨x, L⟩⟩⟩
    · simp at h
    · simp at h
    · exact ckBOn_mono hAb (gen_pv2 hK hY hYb hW hWb a l e)
    · exact absurd hv (by simp [twt])

end gens2

/-- Coordinates of the generators vanish identically off the `ξ`-projection of the support of `G`. -/
theorem eval_eq_zero_of_not_mem {d : ℕ} {Y : Phase d → Pos d} {G : Phase d → ℝ} {W : Pos d → Pos d}
    (q : TPoly d) (hhom : IsWeightedHomogeneous (tgdeg (d := d)) q 1) (ξ : Pos d)
    (hξ : ξ ∉ Prod.fst '' tsupport G) : MvPolynomial.eval (genValPh Y G (ξ, W ξ)) q = 0 := by
  have hz : ∀ w : Pos d, G (ξ, w) = 0 := by
    intro w
    by_contra hne
    exact hξ ⟨(ξ, w), subset_tsupport _ (Function.mem_support.2 hne), rfl⟩
  have hzero : ∀ L : List (Fin d), pdList L (fun w => G (ξ, w)) = fun _ => 0 := by
    intro L
    induction L with
    | nil => exact funext hz
    | cons i L ih =>
      funext w
      show fderiv ℝ (pdList L (fun w => G (ξ, w))) w (eV i) = 0
      rw [ih]
      simp
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw : Finsupp.weight (tgdeg (d := d)) m = 1 := hhom (MvPolynomial.mem_support_iff.1 hm)
  have hex : ∃ v ∈ m.support, tgdeg v ≠ 0 := by
    by_contra hcon0
    have hcon : ∀ v ∈ m.support, tgdeg v = 0 := fun v hv => by
      by_contra h
      exact hcon0 ⟨v, hv, h⟩
    have hw' : ∑ v ∈ m.support, m v • tgdeg v = 1 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    have hsum0 : ∑ v ∈ m.support, m v • tgdeg v = 0 := Finset.sum_eq_zero (fun v hv => by simp [hcon v hv])
    rw [hsum0] at hw'
    exact zero_ne_one hw'
  obtain ⟨v, hvm, hvt⟩ := hex
  cases v with
  | gv L =>
    have h0 : genValPh Y G (ξ, W ξ) (TVar.gv L) = 0 := by
      show pdList L (fun w => G (ξ, w)) (W ξ) = 0
      rw [hzero L]
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero hvm (by
      show genValPh Y G (ξ, W ξ) (TVar.gv L) ^ m (TVar.gv L) = 0
      rw [h0]
      exact zero_pow (Finsupp.mem_support_iff.1 hvm))
  | bv _ _ => simp [tgdeg] at hvt
  | dv => simp [tgdeg] at hvt
  | pv _ _ _ => simp [tgdeg] at hvt

/-- **S-F3b `coefficient_C2_after_substitution`** (source l.7447-7454): expanded body of lane H's `CoeffC2Stmt`. -/
theorem coeffC2_holds (d : ℕ) :
    ∀ (q : TPoly d), q ∈ supported ℝ {v : TVar d | twt v ≤ 1} → IsWeightedHomogeneous (tgdeg (d := d)) q 1 →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
        ∀ (K : ℝ) (Y : Phase d → Pos d) (G : Phase d → ℝ) (W : Pos d → Pos d),
          1 ≤ K →
          ContDiff ℝ ∞ Y → (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i Y p‖ ≤ K) →
          (∀ p : Phase d, 1 ≤ K * |(fderiv ℝ (fun w => Y (p.1, w)) p.2).det|) →
          ContDiff ℝ ∞ G → HasCompactSupport G → (∀ i : ℕ, i ≤ 3 → ∀ p : Phase d, ‖iteratedFDeriv ℝ i G p‖ ≤ K) →
          ContDiff ℝ 2 W → (∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d, ‖iteratedFDeriv ℝ i W ξ‖ ≤ K) →
          CkBOn 2 (C * K ^ N) (fun ξ : Pos d => MvPolynomial.eval (genValPh Y G (ξ, W ξ)) q) ∧
          (∀ ξ : Pos d, ξ ∉ Prod.fst '' tsupport G → MvPolynomial.eval (genValPh Y G (ξ, W ξ)) q = 0) := by
  intro q hq hhom
  obtain ⟨C0, hC0, hreg⟩ := coeffReg_holds d q _ hq 2
  have hd1 : (1 : ℝ) ≤ (d ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
  have h4 : (1 : ℝ) ≤ (2 ^ 2) ^ (d + d) := one_le_pow₀ (by norm_num)
  have h8 : (1 : ℝ) ≤ 8 ^ d := one_le_pow₀ (by norm_num)
  have hκ1 : 1 ≤ (d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 h4) h8
  refine ⟨C0 * (16 * ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6) ^ q.totalDegree, (18 * d + 5) * q.totalDegree,
    mul_nonneg hC0 (pow_nonneg (by positivity) _), ?_⟩
  intro K Y G W hK hY hYb hdet hG hcs hGb hW hWb
  refine ⟨?_, fun ξ hξ => eval_eq_zero_of_not_mem q hhom ξ hξ⟩
  have hc1 : 1 ≤ 16 * ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6 * K ^ (18 * d + 5) := by
    have h6 : 1 ≤ ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6 := one_le_pow₀ hκ1
    have hKp : 1 ≤ K ^ (18 * d + 5) := one_le_pow₀ hK
    have := one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 16 * ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6 by
      linarith) hKp
    exact this
  have h := hreg (Pos d) (fun v ξ => genValPh Y G (ξ, W ξ) v)
    (16 * ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6 * K ^ (18 * d + 5)) hc1
    (fun v hv => gen_bound hK hY hYb hdet hG hGb hW hWb v hv)
  refine ckBOn_mono (le_of_eq ?_) h
  ring

end KineticRiesz.Impl.LaneSF.Packet.CoeffC2

end
