module

public import KineticRiesz.Impl.LaneE.SingIBP

/-!
# X7g node GP.3, step (c3): the cut-off kernel error (source l.8783-8789)

With `k_ε = ψ_ε g_s` (E's cutoff `cutε`, `0` on `|y| ≤ ε`, `1` on `|y| ≥ 2ε`), the omitted gradient
"including the differentiated cutoff" is pointwise `≤ C 1_{|y| ≤ 2ε} |y|^{-1-s}`, with `C` depending only
on `s` and the fixed bump (l.8784-8787).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric

variable {d : ℕ}

theorem norm_rieszForce_eq {s : ℝ} {y : Pos d} (hy : y ≠ 0) :
    ‖rieszForce s y‖ = ‖y‖ ^ (-(s + 1)) := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold rieszForce
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    ← Real.rpow_neg hr.le, show -(s + 1) = -(s + 2) + 1 by ring, Real.rpow_add_one hr.ne']

/-- **GP.3c3 (cut-off kernel error).** -/
theorem cut_kernel_err {s : ℝ} (hs0 : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ y : Pos d, y ≠ 0 → ∀ v : Pos d,
      |fderiv ℝ (fun z => LaneE.SingIBP.cutε ε z • rieszPotential s z) y v + inner ℝ (rieszForce s y) v| ≤
        C * (closedBall (0 : Pos d) (2 * ε)).indicator (fun y => ‖y‖ ^ (-(s + 1))) y * ‖v‖ := by
  obtain ⟨M, hM0, hM⟩ := LaneE.SingIBP.exists_bound_fderiv_sbump d
  refine ⟨2 * M / s + 1, by positivity, fun ε hε y hy v => ?_⟩
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [LaneE.SingIBP.fderiv_cut_smul_apply (LaneE.SingIBP.contDiffOn_rieszPotential s) ε hy v,
    LaneH.fderiv_rieszPotential_apply s hy v, smul_eq_mul, smul_eq_mul]
  set c := LaneE.SingIBP.cutε ε y with hc
  set a : ℝ := ‖y‖ ^ (-(s + 1)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hr _
  have hga : rieszPotential s y = a * ‖y‖ / s := by
    simp only [rieszPotential, hs0.ne', ↓reduceIte, ha]
    rw [← Real.rpow_add_one hr.ne', show -(s + 1) + 1 = -s by ring]
  have hK : ‖rieszForce s y‖ = a := norm_rieszForce_eq hy
  have hexpr : fderiv ℝ (LaneE.SingIBP.cutε ε) y v * rieszPotential s y + c * -inner ℝ (rieszForce s y) v +
      inner ℝ (rieszForce s y) v =
      fderiv ℝ (LaneE.SingIBP.cutε ε) y v * rieszPotential s y + (1 - c) * inner ℝ (rieszForce s y) v := by
    ring
  rw [hexpr]
  by_cases hy2 : ‖y‖ ≤ 2 * ε
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy2)]
    have h1 : |fderiv ℝ (LaneE.SingIBP.cutε ε) y v * rieszPotential s y| ≤ 2 * M / s * a * ‖v‖ := by
      have hD : |fderiv ℝ (LaneE.SingIBP.cutε ε) y v| ≤ M * ε⁻¹ * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (LaneE.SingIBP.cutε ε) y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (LaneE.SingIBP.norm_fderiv_cutε_le hε hM y) (norm_nonneg _))
      have hg : |rieszPotential s y| = a * ‖y‖ / s := by
        rw [hga, abs_of_nonneg (by positivity)]
      have hεr : ε⁻¹ * ‖y‖ ≤ 2 := by
        rw [inv_mul_le_iff₀ hε]; linarith
      rw [abs_mul, hg]
      calc |fderiv ℝ (LaneE.SingIBP.cutε ε) y v| * (a * ‖y‖ / s)
          ≤ M * ε⁻¹ * ‖v‖ * (a * ‖y‖ / s) := mul_le_mul_of_nonneg_right hD (by positivity)
        _ = M / s * a * ‖v‖ * (ε⁻¹ * ‖y‖) := by ring
        _ ≤ M / s * a * ‖v‖ * 2 := mul_le_mul_of_nonneg_left hεr (by positivity)
        _ = 2 * M / s * a * ‖v‖ := by ring
    have h2 : |(1 - c) * inner ℝ (rieszForce s y) v| ≤ a * ‖v‖ := by
      have hc1 : |1 - c| ≤ 1 := by
        rw [abs_le]
        have := LaneE.SingIBP.cutε_nonneg ε y
        have := LaneE.SingIBP.cutε_le_one ε y
        constructor <;> linarith
      have hi : |inner ℝ (rieszForce s y) v| ≤ a * ‖v‖ := by
        rw [← hK]; exact abs_real_inner_le_norm _ _
      rw [abs_mul]
      calc |1 - c| * |inner ℝ (rieszForce s y) v| ≤ 1 * (a * ‖v‖) :=
            mul_le_mul hc1 hi (abs_nonneg _) zero_le_one
        _ = a * ‖v‖ := one_mul _
    calc _ ≤ |fderiv ℝ (LaneE.SingIBP.cutε ε) y v * rieszPotential s y| +
          |(1 - c) * inner ℝ (rieszForce s y) v| := abs_add_le _ _
      _ ≤ 2 * M / s * a * ‖v‖ + a * ‖v‖ := add_le_add h1 h2
      _ = (2 * M / s + 1) * a * ‖v‖ := by ring
  · rw [not_le] at hy2
    rw [indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.2 hy2),
      LaneE.SingIBP.fderiv_cutε_eq_zero hε (Or.inr hy2), hc, LaneE.SingIBP.cutε_eq_one hε hy2.le]
    simp

end KineticRiesz.Impl.LaneD.X7g
