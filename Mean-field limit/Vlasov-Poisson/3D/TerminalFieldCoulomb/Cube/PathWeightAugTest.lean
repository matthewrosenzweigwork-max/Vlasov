import Mathlib
import TerminalFieldCoulomb.Hierarchy.IsC12Algebra

/-!
# The augmented test for the scalar-potential forward equation (`cube_smooth_regularity`, the corresponding source passage)

To handle the path weight `exp(-d ∫₀ˢ V(σ, Y_σ) dσ)` of the corresponding source passage we augment the state `y` by the
action `a = ∫₀ˢ V`: the augmented system has drift `(b s y, V s y)` and noise `(σ_k, 0)`.  For a
`C^{1,2}` test `f` and a smooth bounded cutoff `χ` agreeing with `exp(-d ·)` on `[-M, M]`, the test
`Θ(t, (y, a)) = f(t, y) χ(a)` is `C^{1,2}` (`isC12On_aug`) with generator
`χ(a) L f + f χ'(a) V` (`genDrift_aug`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology


/-- A smooth bounded cutoff of `exp(-d ·)` on `[-M, M]`. -/
theorem exists_expCutoff (d M : ℝ) (hM : 0 ≤ M) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ (∃ C, ∀ a, |χ a| ≤ C) ∧ (∃ C, ∀ a, |deriv χ a| ≤ C) ∧
      ∀ a, |a| ≤ M → χ a = Real.exp (-d * a) ∧ deriv χ a = -d * Real.exp (-d * a) := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨M + 1, M + 2, by linarith, by linarith⟩
  have hρ : ContDiff ℝ 2 ρ := ρ.contDiff
  set χ : ℝ → ℝ := fun a => ρ a * Real.exp (-d * a) + (1 - ρ a) with hχ
  have hχc : ContDiff ℝ 2 χ := by
    have : ContDiff ℝ 2 fun a : ℝ => Real.exp (-d * a) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact (hρ.mul this).add (contDiff_const.sub hρ)
  have hρ1 : ∀ x, |x| < M + 1 → ρ x = 1 := fun x hx =>
    ρ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx.le)
  have hρ0 : ∀ x, M + 2 ≤ |x| → ρ x = 0 := fun x hx =>
    ρ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  have hloc : ∀ a, |a| ≤ M → χ =ᶠ[𝓝 a] fun x => Real.exp (-d * x) := by
    intro a ha
    have hopen : IsOpen {x : ℝ | |x| < M + 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds (show |a| < M + 1 by linarith)] with x hx
    simp only [hχ, hρ1 x hx]; ring
  have hfar : ∀ a, M + 2 < |a| → χ =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
    intro a ha
    have hopen : IsOpen {x : ℝ | M + 2 < |x|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds ha] with x hx
    simp only [hχ, hρ0 x hx.le]; ring
  refine ⟨χ, hχc, ?_, ?_, fun a ha => ⟨?_, ?_⟩⟩
  · refine ⟨Real.exp (|d| * (M + 2)) + 1, fun a => ?_⟩
    by_cases h : |a| < M + 2
    · have h1 : |ρ a * Real.exp (-d * a)| ≤ Real.exp (|d| * (M + 2)) := by
        rw [abs_mul, abs_of_nonneg ρ.nonneg, abs_of_pos (Real.exp_pos _)]
        have : Real.exp (-d * a) ≤ Real.exp (|d| * (M + 2)) := by
          refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
        nlinarith [ρ.nonneg (x := a), ρ.le_one (x := a), Real.exp_pos (-d * a)]
      have h2 : |1 - ρ a| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ρ.nonneg (x := a), ρ.le_one (x := a)]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · push Not at h
      simp only [hχ, hρ0 a h]; simp; positivity
  · have hcont : Continuous (deriv χ) := hχc.continuous_deriv (by norm_num)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(M + 2)) (b := M + 2)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C 0, fun a => ?_⟩
    by_cases h : |a| ≤ M + 2
    · exact (hC a (by rw [mem_Icc]; exact abs_le.1 h)).trans (le_max_left _ _)
    · push Not at h
      rw [(hfar a h).deriv_eq]; simp
  · exact (hloc a ha).self_of_nhds
  · rw [(hloc a ha).deriv_eq]
    have : HasDerivAt (fun x : ℝ => Real.exp (-d * x)) (Real.exp (-d * a) * (-d * 1)) a :=
      ((hasDerivAt_id a).const_mul (-d)).exp
    rw [this.deriv]; ring

section Aug

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} {f : ℝ → E → ℝ} {χ : ℝ → ℝ}

/-- `(t, (y, a)) ↦ f(t, y) χ(a)` is `C^{1,2}` for `C^{1,2}` `f` and `C²` `χ`. -/
theorem isC12On_aug (hT : 0 < T) (hf : HRS.IsC12On T univ f) (hχ : ContDiff ℝ 2 χ) :
    HRS.IsC12On T univ (fun t (p : E × ℝ) => f t p.1 * χ p.2) :=
  isC12On_mul hT (isC12On_comp_clm (ContinuousLinearMap.fst ℝ E ℝ) hf)
    (isC12On_comp_clm (ContinuousLinearMap.snd ℝ E ℝ) (HRS.isC12On_of_contDiff T univ χ hχ))

/-- The generator of the augmented test: the action coordinate carries drift `V` and no noise. -/
theorem genDrift_aug (hT : 0 < T) (hf : HRS.IsC12On T univ f) (hχ : ContDiff ℝ 2 χ)
    {b : ℝ → E → E} {V : ℝ → E → ℝ} {σ : ι → E} {s : ℝ} (hs : s ∈ Icc 0 T) (p : E × ℝ) :
    genDrift T (fun t (p : E × ℝ) => f t p.1 * χ p.2) (fun s p => (b s p.1, V s p.1))
      (fun k => (σ k, (0 : ℝ))) s p =
      χ p.2 * genDrift T f b σ s p.1 + f s p.1 * deriv χ p.2 * V s p.1 := by
  have h1 := isC12On_comp_clm (ContinuousLinearMap.fst ℝ E ℝ) hf
  have h2 := isC12On_comp_clm (ContinuousLinearMap.snd ℝ E ℝ)
    (HRS.isC12On_of_contDiff T univ χ hχ)
  have key := genDrift_mul (b := fun s (p : E × ℝ) => (b s p.1, V s p.1))
    (σ := fun k => (σ k, (0 : ℝ))) hT h1 h2 hs p
  have e1 := genDrift_comp_clm (b := fun s (p : E × ℝ) => (b s p.1, V s p.1))
    (σ := fun k => (σ k, (0 : ℝ))) (ContinuousLinearMap.fst ℝ E ℝ) hf hs p
  have e2 := genDrift_comp_clm (b := fun s (p : E × ℝ) => (b s p.1, V s p.1))
    (σ := fun k => (σ k, (0 : ℝ))) (ContinuousLinearMap.snd ℝ E ℝ)
    (HRS.isC12On_of_contDiff T univ χ hχ) hs p
  have hχi := HRS.isC12On_of_contDiff T univ χ hχ
  have hD1 : ∀ k, fderiv ℝ (fun y : E × ℝ => f s ((ContinuousLinearMap.fst ℝ E ℝ) y)) p
      (σ k, (0 : ℝ)) = fderiv ℝ (f s) p.1 (σ k) := fun k => by
    rw [isC12On_fderiv_comp_clm_eq _ hf hs]; simp
  have hD2 : ∀ k, fderiv ℝ (fun y : E × ℝ => χ ((ContinuousLinearMap.snd ℝ E ℝ) y)) p
      (σ k, (0 : ℝ)) = 0 := fun k => by
    rw [isC12On_fderiv_comp_clm_eq _ hχi hs]; simp
  have hdχ : ∀ a v, fderiv ℝ χ a v = v * deriv χ a := fun a v => by
    have h := (fderiv ℝ χ a).map_smul v 1
    simp only [smul_eq_mul, mul_one] at h
    rw [h]; rfl
  change genDrift T (fun t y => f t ((ContinuousLinearMap.fst ℝ E ℝ) y) *
      χ ((ContinuousLinearMap.snd ℝ E ℝ) y)) _ _ s p = _
  rw [key, e1, e2]
  simp only [hD1, hD2, mul_zero, Finset.sum_const_zero, add_zero]
  unfold genDrift
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hdχ,
    map_zero, Finset.sum_const_zero, mul_zero, add_zero]
  have h0 : derivWithin (fun _ : ℝ => χ p.2) (Icc 0 T) s = 0 := by simp
  rw [h0]
  ring

/-- The first derivative of the augmented test is bounded. -/
theorem norm_fderiv_aug_le (hf : HRS.IsC12On T univ f) (hχ : ContDiff ℝ 2 χ) {s : ℝ}
    (hs : s ∈ Icc 0 T) {C C₁ Cχ Cχ' : ℝ} (hC : ∀ y, |f s y| ≤ C)
    (hC₁ : ∀ y, ‖fderiv ℝ (f s) y‖ ≤ C₁) (hCχ : ∀ a, |χ a| ≤ Cχ)
    (hCχ' : ∀ a, |deriv χ a| ≤ Cχ') (p : E × ℝ) :
    ‖fderiv ℝ (fun p : E × ℝ => f s p.1 * χ p.2) p‖ ≤ C * Cχ' + Cχ * C₁ := by
  have hχi := HRS.isC12On_of_contDiff T univ χ hχ
  have hdχ : ∀ a v, fderiv ℝ χ a v = v * deriv χ a := fun a v => by
    have h := (fderiv ℝ χ a).map_smul v 1
    simp only [smul_eq_mul, mul_one] at h
    rw [h]; rfl
  have hn : ‖fderiv ℝ χ p.2‖ ≤ Cχ' := by
    refine (fderiv ℝ χ p.2).opNorm_le_bound ((abs_nonneg _).trans (hCχ' 0)) fun v => ?_
    rw [hdχ, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCχ' _) (abs_nonneg _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hCχ0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0)
  have hm := isC12On_fderiv_mul_eq (isC12On_comp_clm (ContinuousLinearMap.fst ℝ E ℝ) hf)
    (isC12On_comp_clm (ContinuousLinearMap.snd ℝ E ℝ) hχi) hs p
  rw [isC12On_fderiv_comp_clm_eq _ hf hs, isC12On_fderiv_comp_clm_eq _ hχi hs] at hm
  have hm' : fderiv ℝ (fun p : E × ℝ => f s p.1 * χ p.2) p = _ := hm
  rw [hm']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
    exact ((fderiv ℝ χ p.2).opNorm_comp_le (ContinuousLinearMap.snd ℝ E ℝ)).trans
      ((mul_le_mul hn (ContinuousLinearMap.norm_snd_le ℝ E ℝ) (norm_nonneg _)
        ((norm_nonneg _).trans hn)).trans (by rw [mul_one]))
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hCχ _) ?_ (norm_nonneg _) hCχ0
    exact ((fderiv ℝ (f s) p.1).opNorm_comp_le (ContinuousLinearMap.fst ℝ E ℝ)).trans
      ((mul_le_mul (hC₁ p.1) (ContinuousLinearMap.norm_fst_le ℝ E ℝ) (norm_nonneg _)
        ((norm_nonneg _).trans (hC₁ p.1))).trans (by rw [mul_one]))

end Aug

end TerminalFieldCoulomb.Hierarchy
