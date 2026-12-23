module

public import KineticRiesz.Impl.LaneG.I1C2Plane

/-!
# I1-C2, node C2-7 (part 4): first frame derivatives and the tail targets (lane F)

Source l.5958-5959: "Rotation derivatives are immediate." For `q = (p, A, B)` and a `C¹` scalar profile
`f`, at an orthonormal frame, `‖D_q planeMap A B (f p)‖ ≤ 2(|f| + |f'|)` (first order only; the
order-two bound of `I1C2Plane` carries `|f''|`). The targets of eq:tails in C¹ are planar:
`p n₊ = planeMap A B (p e^{iθ})` and `p n₋ = planeMap A B (p (-e^{-iθ}))`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

/-- First-order planar bound: `‖D_q planeMap A B (f p)‖ ≤ 2(|f| + |f'|)`. -/
theorem norm_fderiv_planeMap_le {d : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (x : ℝ × Pos d × Pos d) (hA : ‖x.2.1‖ = 1) (hB : ‖x.2.2‖ = 1) :
    ‖fderiv ℝ (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) x‖ ≤
      2 * (‖f x.1‖ + ‖deriv f x.1‖) := by
  rw [← norm_iteratedFDeriv_one]
  set LA := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Pos d × Pos d)) with hLA
  set LB := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Pos d × Pos d)) with hLB
  have hLAn : ‖LA‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_fst_le _ _ _) (ContinuousLinearMap.norm_snd_le _ _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hLBn : ‖LB‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_snd_le _ _ _) (ContinuousLinearMap.norm_snd_le _ _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hre : ‖Complex.reCLM‖ ≤ 1 := by rw [Complex.reCLM_norm]
  have him : ‖Complex.imCLM‖ ≤ 1 := by rw [Complex.imCLM_norm]
  have hg : ∀ ℓ : ℂ →L[ℝ] ℝ, ContDiff ℝ 2 (fun q : ℝ × Pos d × Pos d => ℓ (f q.1)) := fun ℓ =>
    ℓ.contDiff.comp (hf.comp contDiff_fst)
  have hsplit : (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) =
      (fun q => Complex.reCLM (f q.1) • LA q) + (fun q => Complex.imCLM (f q.1) • LB q) := by
    funext q; rfl
  have hsm : ∀ (ℓ : ℂ →L[ℝ] ℝ) (L : (ℝ × Pos d × Pos d) →L[ℝ] Pos d), ‖ℓ‖ ≤ 1 → ‖L‖ ≤ 1 →
      ‖L x‖ ≤ 1 → ‖iteratedFDeriv ℝ 1 (fun q => ℓ (f q.1) • L q) x‖ ≤
        ‖f x.1‖ + ‖deriv f x.1‖ := by
    intro ℓ L hℓ hL hLx
    refine (norm_iteratedFDeriv_smul_le (hg ℓ) L.contDiff x (by norm_num)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero]
    have a0 := norm_iteratedFDeriv_fst_le hf ℓ hℓ x (i := 0) (by norm_num)
    have a1 := norm_iteratedFDeriv_fst_le hf ℓ hℓ x (i := 1) (by norm_num)
    have b0 := (norm_iteratedFDeriv_clm_le L x (m := 0) (by norm_num)).trans (max_le hLx hL)
    have b1 := (norm_iteratedFDeriv_clm_le L x (m := 1) (by norm_num)).trans (max_le hLx hL)
    rw [iteratedDeriv_zero] at a0
    rw [iteratedDeriv_one] at a1
    have c0 := mul_le_mul a0 b1 (norm_nonneg _) (norm_nonneg _)
    have c1 := mul_le_mul a1 b0 (norm_nonneg _) (norm_nonneg _)
    linarith
  have hcA : ContDiffAt ℝ 1 (fun q : ℝ × Pos d × Pos d => Complex.reCLM (f q.1) • LA q) x :=
    ((hg _).smul LA.contDiff).contDiffAt.of_le (by norm_num)
  have hcB : ContDiffAt ℝ 1 (fun q : ℝ × Pos d × Pos d => Complex.imCLM (f q.1) • LB q) x :=
    ((hg _).smul LB.contDiff).contDiffAt.of_le (by norm_num)
  rw [hsplit, iteratedFDeriv_add_apply hcA hcB]
  refine (norm_add_le _ _).trans ?_
  have h1 := hsm Complex.reCLM LA hre hLAn (by rw [show LA x = x.2.1 from rfl, hA])
  have h2 := hsm Complex.imCLM LB him hLBn (by rw [show LB x = x.2.2 from rfl, hB])
  linarith

/-- Linearity of the planar map in the profile. -/
theorem planeMap_sub' {d : ℕ} (A B : Pos d) (z w : ℂ) :
    planeMap A B (z - w) = planeMap A B z - planeMap A B w := by
  simp only [planeMap, Complex.sub_re, Complex.sub_im, sub_smul]
  abel

/-- Difference of two planar compositions: `‖D(planeMap∘f) - D(planeMap∘g)‖ ≤ 2(|f-g| + |f'-g'|)`. -/
theorem norm_fderiv_planeMap_sub_le {d : ℕ} {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : ℝ × Pos d × Pos d) (hA : ‖x.2.1‖ = 1) (hB : ‖x.2.2‖ = 1) :
    ‖fderiv ℝ (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) x -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (g q.1)) x‖ ≤
      2 * (‖f x.1 - g x.1‖ + ‖deriv f x.1 - deriv g x.1‖) := by
  have df : DifferentiableAt ℝ (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) x :=
    ((contDiff_planeMap_comp hf).differentiable (by norm_num)) x
  have dg : DifferentiableAt ℝ (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (g q.1)) x :=
    ((contDiff_planeMap_comp hg).differentiable (by norm_num)) x
  rw [← fderiv_sub df dg]
  have e : ((fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) -
      fun q => planeMap q.2.1 q.2.2 (g q.1)) =
      fun q => planeMap q.2.1 q.2.2 ((f - g) q.1) := by
    funext q; simp only [Pi.sub_apply, planeMap_sub']
  rw [e]
  refine (norm_fderiv_planeMap_le (hf.sub hg) x hA hB).trans ?_
  have hd : deriv (fun y => f y - g y) x.1 = deriv f x.1 - deriv g x.1 :=
    deriv_sub ((hf.differentiable (by norm_num)) _) ((hg.differentiable (by norm_num)) _)
  simp only [Pi.sub_apply] at *
  rw [hd]

/-- `p n₊ = planeMap A B (p e^{iθ})`. -/
theorem smul_pairNPlus_eq {d : ℕ} (p b : ℝ) (A B : Pos d) (u₀ : ℝ) :
    p • pairNPlus 0 ((p, b, A, B, u₀) : PairParam d) =
      planeMap A B ((p : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
  have e : Complex.exp (Complex.I * (pairTheta 0 b : ℂ)) =
      ((Real.cos (pairTheta 0 b) : ℝ) : ℂ) + ((Real.sin (pairTheta 0 b) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e, pairNPlus]
  simp only [planeMap, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- `p n₋ = planeMap A B (p (-e^{-iθ}))`. -/
theorem smul_pairNMinus_eq {d : ℕ} (p b : ℝ) (A B : Pos d) (u₀ : ℝ) :
    p • pairNMinus 0 ((p, b, A, B, u₀) : PairParam d) =
      planeMap A B ((p : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))) := by
  have e : Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      ((Real.cos (pairTheta 0 b) : ℝ) : ℂ) - ((Real.sin (pairTheta 0 b) : ℝ) : ℂ) * Complex.I := by
    rw [show -(Complex.I * (pairTheta 0 b : ℂ)) = ((-pairTheta 0 b : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [e, pairNMinus]
  simp only [planeMap, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

end KineticRiesz.Impl.LaneG.I1C2
