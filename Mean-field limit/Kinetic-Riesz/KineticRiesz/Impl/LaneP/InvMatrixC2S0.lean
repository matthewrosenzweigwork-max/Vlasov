module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false

public section

open ContinuousLinearMap

/-!
# lem:packet S-B1 `inv_matrix_C2`, section-0 re-point (lane P, Sonnet 5.5)

S0 re-point (LANES 71/73/75): `CkB` and `Bent` are the shared definitions of
`KineticRiesz.Impl.LaneN.Packet.Section0`; the statement is the one of `InvMatrixC2.inv_matrix_C2` with the inline
conjunction `ContDiff ℝ 2 f ∧ ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ K` written as `CkB 2 K f`. The original file is unchanged.

Source: l.7549-7551 ("`r⁻¹ D_ξ Z_u` is bounded with two derivatives and has uniformly bounded inverse.
Therefore `‖B‖_{C²} ≤ C_M / r`") with `B = (D_ξ Z_u)⁻¹`.  Statement: Workers/H/notes/P12_P16_SPLIT.txt (c81ea916), S-B1.

* `inv_matrix_C2`: for each `K` one constant `K'` (depending only on `K`; explicitly `K + K³ + 2K⁵`) with
  (1) `Q : Pos d → (Pos d →L Pos d)` `CkB 2 K` and `Q x` invertible with `‖(Q x)⁻¹‖ ≤ K` ⇒
      `x ↦ (Q x)⁻¹` is `CkB 2 K'`;
  (2) `D_ξ Z = r • Q`, `r > 0` ⇒ every entry `Bent B l i` of `B := x ↦ (D_ξ Z x)⁻¹` is `CkB 2 (K'/r)`.
`CkB k B f := ContDiff ℝ k f ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B` (amended section 0).
Invertibility is `IsUnit (Q x)` (the inverse is `Ring.inverse`).  Entry convention (section 0):
`Bent B l i ξ = inner (e_l) (B ξ (e_i))`, `e_j = EuclideanSpace.single j 1`.
No frozen statement; proof-internal helper for lem:packet.
-/

namespace KineticRiesz.Impl.LaneP.InvMatrixC2S0

open KineticRiesz.Impl.LaneN.Packet

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem norm_iteratedFDeriv_one_eq' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → G) (x : F) :
    ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h
  exact h.symm

theorem contDiff_ringInverse_comp {n : WithTop ℕ∞} {Q : X → E →L[ℝ] E} (hQ : ContDiff ℝ n Q)
    (hu : ∀ x, IsUnit (Q x)) : ContDiff ℝ n (fun x => Ring.inverse (Q x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨u, hu'⟩ := hu x
  have h1 : ContDiffAt ℝ n (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (Q x) := by
    rw [← hu']
    exact contDiffAt_ringInverse ℝ u
  exact h1.comp x hQ.contDiffAt

theorem fderiv_ringInverse_comp {Q : X → E →L[ℝ] E} (hQ : Differentiable ℝ Q)
    (hu : ∀ x, IsUnit (Q x)) (x : X) :
    fderiv ℝ (fun y => Ring.inverse (Q y)) x =
      (-(mulLeftRight ℝ (E →L[ℝ] E) (Ring.inverse (Q x)) (Ring.inverse (Q x)))).comp
        (fderiv ℝ Q x) := by
  obtain ⟨u, hu'⟩ := hu x
  have hinv : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
      (-mulLeftRight ℝ (E →L[ℝ] E) ↑u⁻¹ ↑u⁻¹) (Q x) := by
    rw [← hu']; exact hasFDerivAt_ringInverse u
  have h : HasFDerivAt (fun y => Ring.inverse (Q y))
      ((-mulLeftRight ℝ (E →L[ℝ] E) ↑u⁻¹ ↑u⁻¹).comp (fderiv ℝ Q x)) x :=
    hinv.comp x (hQ x).hasFDerivAt
  rw [h.fderiv, ← hu', Ring.inverse_unit]

theorem fderiv_ringInverse_comp_apply {Q : X → E →L[ℝ] E} (hQ : Differentiable ℝ Q)
    (hu : ∀ x, IsUnit (Q x)) (x : X) (w : X) :
    fderiv ℝ (fun y => Ring.inverse (Q y)) x w =
      -(Ring.inverse (Q x) * fderiv ℝ Q x w * Ring.inverse (Q x)) := by
  rw [fderiv_ringInverse_comp hQ hu x]
  simp

/-- Second derivative of the pointwise inverse. -/
theorem norm_iteratedFDeriv_two_inv_le {Q : X → E →L[ℝ] E} {K : ℝ} (hQ : ContDiff ℝ 2 Q)
    (hQ1 : ∀ x, ‖fderiv ℝ Q x‖ ≤ K) (hQ2 : ∀ x, ‖iteratedFDeriv ℝ 2 Q x‖ ≤ K)
    (hu : ∀ x, IsUnit (Q x)) (hinv : ∀ x, ‖Ring.inverse (Q x)‖ ≤ K)
    (hDN : ∀ x, ‖fderiv ℝ (fun y => Ring.inverse (Q y)) x‖ ≤ K * K * K) (x : X) :
    ‖iteratedFDeriv ℝ 2 (fun y => Ring.inverse (Q y)) x‖ ≤ 2 * K ^ 5 + K ^ 3 := by
  set N : X → E →L[ℝ] E := fun y => Ring.inverse (Q y) with hNdef
  have hN : ContDiff ℝ 2 N := contDiff_ringInverse_comp hQ hu
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hNd : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hDN1 : ContDiff ℝ 1 (fderiv ℝ N) := hN.fderiv_right (by norm_num)
  have hDQ1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hinv x)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro m
  rw [iteratedFDeriv_two_apply]
  simp only [Fin.prod_univ_two]
  set v := m 0 with hv
  set w := m 1 with hw
  have h2 : HasFDerivAt (fun y => fderiv ℝ N y w)
      ((fderiv ℝ N x).comp 0 + (fderiv ℝ (fderiv ℝ N) x).flip w) x :=
    (hDN1.differentiable (by norm_num) x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h3 : HasFDerivAt (fun y => fderiv ℝ Q y w)
      ((fderiv ℝ Q x).comp 0 + (fderiv ℝ (fderiv ℝ Q) x).flip w) x :=
    (hDQ1.differentiable (by norm_num) x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h4 := ((((hNd x).hasFDerivAt).mul' h3).mul' ((hNd x).hasFDerivAt)).neg
  have h5 : (fun y => fderiv ℝ N y w) = -(fun y => N y * fderiv ℝ Q y w * N y) := by
    funext y
    simp [hNdef, fderiv_ringInverse_comp_apply hQd hu y w]
  rw [h5] at h2
  have h6 := h2.unique h4
  have h7 := congrArg (fun L => L v) h6
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, zero_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, zero_add, map_zero, Pi.mul_apply] at h7
  have hA : ‖N x‖ ≤ K := hinv x
  have hg : ‖fderiv ℝ Q x w‖ ≤ K * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hQ1 x) (norm_nonneg w))
  have hdN : ‖fderiv ℝ N x v‖ ≤ K * K * K * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hDN x) (norm_nonneg v))
  have hD2 : ‖fderiv ℝ (fderiv ℝ Q) x v w‖ ≤ K * (‖v‖ * ‖w‖) := by
    have h := (iteratedFDeriv ℝ 2 Q x).le_opNorm m
    rw [iteratedFDeriv_two_apply] at h
    simp only [Fin.prod_univ_two] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hQ2 x) (by positivity))
  rw [h7, norm_neg]
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hT1 : ‖N x * fderiv ℝ Q x w * fderiv ℝ N x v‖ ≤ K ^ 5 * (‖v‖ * ‖w‖) := by
    calc ‖N x * fderiv ℝ Q x w * fderiv ℝ N x v‖
        ≤ ‖N x‖ * ‖fderiv ℝ Q x w‖ * ‖fderiv ℝ N x v‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K * (K * ‖w‖) * (K * K * K * ‖v‖) := by gcongr
      _ = K ^ 5 * (‖v‖ * ‖w‖) := by ring
  have hT2 : ‖N x * fderiv ℝ (fderiv ℝ Q) x v w * N x‖ ≤ K ^ 3 * (‖v‖ * ‖w‖) := by
    calc ‖N x * fderiv ℝ (fderiv ℝ Q) x v w * N x‖
        ≤ ‖N x‖ * ‖fderiv ℝ (fderiv ℝ Q) x v w‖ * ‖N x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K * (K * (‖v‖ * ‖w‖)) * K := by gcongr
      _ = K ^ 3 * (‖v‖ * ‖w‖) := by ring
  have hT3 : ‖fderiv ℝ N x v * fderiv ℝ Q x w * N x‖ ≤ K ^ 5 * (‖v‖ * ‖w‖) := by
    calc ‖fderiv ℝ N x v * fderiv ℝ Q x w * N x‖
        ≤ ‖fderiv ℝ N x v‖ * ‖fderiv ℝ Q x w‖ * ‖N x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (K * K * K * ‖v‖) * (K * ‖w‖) * K := by gcongr
      _ = K ^ 5 * (‖v‖ * ‖w‖) := by ring
  have hsum : N x * fderiv ℝ Q x w * fderiv ℝ N x v +
      (N x * fderiv ℝ (fderiv ℝ Q) x v w + fderiv ℝ N x v * fderiv ℝ Q x w) * N x =
      N x * fderiv ℝ Q x w * fderiv ℝ N x v + N x * fderiv ℝ (fderiv ℝ Q) x v w * N x +
        fderiv ℝ N x v * fderiv ℝ Q x w * N x := by noncomm_ring
  rw [hsum]
  calc _ ≤ ‖N x * fderiv ℝ Q x w * fderiv ℝ N x v‖ + ‖N x * fderiv ℝ (fderiv ℝ Q) x v w * N x‖ +
        ‖fderiv ℝ N x v * fderiv ℝ Q x w * N x‖ := norm_add₃_le
    _ ≤ K ^ 5 * (‖v‖ * ‖w‖) + K ^ 3 * (‖v‖ * ‖w‖) + K ^ 5 * (‖v‖ * ‖w‖) := by gcongr
    _ = (2 * K ^ 5 + K ^ 3) * (‖v‖ * ‖w‖) := by ring

/-- Explicit `C^2` bound for the pointwise inverse of a `C^2` family of operators. -/
theorem inv_comp_C2_bound {Q : X → E →L[ℝ] E} {K : ℝ} (hQ : ContDiff ℝ 2 Q)
    (hQK : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j Q x‖ ≤ K)
    (hu : ∀ x, IsUnit (Q x)) (hinv : ∀ x, ‖Ring.inverse (Q x)‖ ≤ K) :
    ContDiff ℝ 2 (fun x => Ring.inverse (Q x)) ∧
      ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (fun x => Ring.inverse (Q x)) x‖ ≤
        K + K ^ 3 + 2 * K ^ 5 := by
  have hN := contDiff_ringInverse_comp hQ hu
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hQ1 : ∀ x, ‖fderiv ℝ Q x‖ ≤ K := fun x => by
    rw [← norm_iteratedFDeriv_one_eq']; exact hQK 1 (by norm_num) x
  have hDN : ∀ x, ‖fderiv ℝ (fun y => Ring.inverse (Q y)) x‖ ≤ K * K * K := by
    intro x
    have hK : 0 ≤ K := (norm_nonneg _).trans (hinv x)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    rw [fderiv_ringInverse_comp_apply hQd hu x w, norm_neg]
    calc ‖Ring.inverse (Q x) * fderiv ℝ Q x w * Ring.inverse (Q x)‖
        ≤ ‖Ring.inverse (Q x)‖ * ‖fderiv ℝ Q x w‖ * ‖Ring.inverse (Q x)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K * (K * ‖w‖) * K := by
          have h1 : ‖fderiv ℝ Q x w‖ ≤ K * ‖w‖ := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hQ1 x) (norm_nonneg w))
          have h2 := hinv x
          gcongr
      _ = K * K * K * ‖w‖ := by ring
  refine ⟨hN, ?_⟩
  intro j hj x
  have hK : 0 ≤ K := (norm_nonneg _).trans (hinv x)
  have hK3 : 0 ≤ K ^ 3 := by positivity
  have hK5 : 0 ≤ K ^ 5 := by positivity
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    have := hinv x
    linarith
  · rw [norm_iteratedFDeriv_one_eq']
    have := hDN x
    nlinarith
  · have := norm_iteratedFDeriv_two_inv_le hQ hQ1 (hQK 2 le_rfl) hu hinv hDN x
    linarith

omit [CompleteSpace E] in
/-- `Ring.inverse (r • A) = r⁻¹ • Ring.inverse A` for invertible `A` and `r ≠ 0`. -/
theorem ringInverse_smul_of_isUnit {A : E →L[ℝ] E} (hA : IsUnit A) {r : ℝ} (hr : r ≠ 0) :
    IsUnit (r • A) ∧ Ring.inverse (r • A) = r⁻¹ • Ring.inverse A := by
  obtain ⟨u, hu⟩ := hA
  let u' : (E →L[ℝ] E)ˣ :=
    ⟨r • A, r⁻¹ • (↑u⁻¹ : E →L[ℝ] E), by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hr, one_smul, ← hu]; exact u.mul_inv, by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hr, one_smul, ← hu]; exact u.inv_mul⟩
  have hu' : (u' : E →L[ℝ] E) = r • A := rfl
  refine ⟨⟨u', hu'⟩, ?_⟩
  rw [← hu', Ring.inverse_unit, ← hu, Ring.inverse_unit]
  rfl

/-- The `(l,i)` entry functional on `Pos d →L Pos d`, of operator norm at most one. -/
@[expose] noncomputable def entryCLM {d : ℕ} (l i : Fin d) : (Pos d →L[ℝ] Pos d) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single l (1 : ℝ) : Pos d)).comp
    (ContinuousLinearMap.apply ℝ (Pos d) (EuclideanSpace.single i (1 : ℝ)))

theorem entryCLM_apply {d : ℕ} (l i : Fin d) (T : Pos d →L[ℝ] Pos d) :
    entryCLM l i T = inner ℝ (EuclideanSpace.single l (1 : ℝ) : Pos d)
      (T (EuclideanSpace.single i (1 : ℝ))) := rfl

theorem norm_single_one {d : ℕ} (l : Fin d) : ‖(EuclideanSpace.single l (1 : ℝ) : Pos d)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 l

theorem norm_entryCLM_le {d : ℕ} (l i : Fin d) : ‖entryCLM l i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T => ?_)
  rw [entryCLM_apply, one_mul]
  calc ‖inner ℝ (EuclideanSpace.single l (1 : ℝ) : Pos d)
        (T (EuclideanSpace.single i (1 : ℝ)))‖
      ≤ ‖(EuclideanSpace.single l (1 : ℝ) : Pos d)‖ * ‖T (EuclideanSpace.single i (1 : ℝ))‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * 1) := by
        rw [norm_single_one]
        gcongr
        have := T.le_opNorm (EuclideanSpace.single i (1 : ℝ))
        rw [norm_single_one] at this
        exact this
    _ = ‖T‖ := by ring

/-- **S-B1 `inv_matrix_C2`** (l.7549-7551).  One constant `K'` (depending only on `K`) such that
(1) the pointwise inverse of a `CkB 2 K` family of invertible operators with `‖(Q x)⁻¹‖ ≤ K` is `CkB 2 K'`;
(2) if `D_ξ Z = r • Q` (`r > 0`) then every entry of `B = (D_ξ Z)⁻¹` is `CkB 2 (K'/r)`. -/
theorem inv_matrix_C2 {d : ℕ} (K : ℝ) :
    ∃ K' : ℝ,
      (∀ Q : Pos d → Pos d →L[ℝ] Pos d,
        CkB 2 K Q →
        (∀ x, IsUnit (Q x) ∧ ‖Ring.inverse (Q x)‖ ≤ K) →
        CkB 2 K' (fun x => Ring.inverse (Q x))) ∧
      (∀ (Z : Pos d → Pos d) (Q : Pos d → Pos d →L[ℝ] Pos d) (r : ℝ), 0 < r →
        CkB 2 K Q →
        (∀ x, IsUnit (Q x) ∧ ‖Ring.inverse (Q x)‖ ≤ K) →
        (∀ x, fderiv ℝ Z x = r • Q x) →
        ∀ l i : Fin d,
          CkB 2 (K' / r) (Bent (fun x => Ring.inverse (fderiv ℝ Z x)) l i)) := by
  refine ⟨K + K ^ 3 + 2 * K ^ 5, ?_, ?_⟩
  · intro Q hQ hinv
    exact inv_comp_C2_bound hQ.1 hQ.2 (fun x => (hinv x).1) (fun x => (hinv x).2)
  · intro Z Q r hr hQ hinv hZ l i
    have hb := inv_comp_C2_bound hQ.1 hQ.2 (fun x => (hinv x).1) (fun x => (hinv x).2)
    set N : Pos d → Pos d →L[ℝ] Pos d := fun x => Ring.inverse (Q x) with hNdef
    have hN : ContDiff ℝ 2 N := hb.1
    have hBm : (fun x => Ring.inverse (fderiv ℝ Z x)) = fun x => r⁻¹ • N x := by
      funext x
      rw [hZ x]
      exact (ringInverse_smul_of_isUnit (hinv x).1 hr.ne').2
    set L : (Pos d →L[ℝ] Pos d) →L[ℝ] ℝ := r⁻¹ • entryCLM l i with hL
    have hent : Bent (fun x => Ring.inverse (fderiv ℝ Z x)) l i = L ∘ N := by
      funext ξ
      rw [hBm]
      simp [Bent, hL, entryCLM_apply, real_inner_smul_right]
    have hLn : ‖L‖ ≤ r⁻¹ := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
      calc r⁻¹ * ‖entryCLM l i‖ ≤ r⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (norm_entryCLM_le l i) (inv_pos.2 hr).le
        _ = r⁻¹ := mul_one _
    rw [hent]
    refine ⟨L.contDiff.comp hN, fun j hj x => ?_⟩
    have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
    have h1 := L.norm_iteratedFDeriv_comp_left (hN.contDiffAt (x := x)) hj'
    refine h1.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul hLn (hb.2 j hj x) (norm_nonneg _) (inv_pos.2 hr).le

end KineticRiesz.Impl.LaneP.InvMatrixC2S0
