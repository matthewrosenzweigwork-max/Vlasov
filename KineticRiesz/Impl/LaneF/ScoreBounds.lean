module

public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Frozen.LaneF.CutScore
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# lem:est, LE-13 (flow-independent part): cut-off scores (l.4124-4132)

For `μ = c e^{-1/g}` on `{g > 0}`, `∇ log μ = g^{-2} ∇g`. On the support of the cutoff
`χ(H log n · g)` one has `g^{-1} ≤ 2 H log n`, so the cut-off score is `≤ B_χ (2 H log n)² |∇g|`
("on the support the scores are bounded by `C_n`"), and in any case `|∇ log μ| ≤ (1 + g^{-4}) |∇g|`
("and also by `C(1 + h^{-4})`"). The derivative of `g = h ∘ Ψ_{i,t,0}` is supplied by the flow part.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

section Score

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∇ log (c e^{-1/g}) = g^{-2} ∇g` where `g > 0`. -/
theorem hasFDerivAt_log_bump {g : E → ℝ} {g' : E →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c) {v : E}
    (hg : HasFDerivAt g g' v) (hpos : 0 < g v) :
    HasFDerivAt (fun w => Real.log (c * expNegInvGlue (g w))) ((g v ^ 2)⁻¹ • g') v := by
  have hev : (fun w => Real.log (c * expNegInvGlue (g w))) =ᶠ[𝓝 v]
      fun w => Real.log c - (g w)⁻¹ := by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
    simp only [expNegInvGlue, not_le.2 hw, ↓reduceIte]
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 := (((hasDerivAt_inv hpos.ne').comp_hasFDerivAt v hg)).const_sub (Real.log c)
  convert h1 using 1
  · rfl
  · rw [neg_smul, neg_neg]

theorem fderiv_log_bump {g : E → ℝ} {c : ℝ} (hc : 0 < c) {v : E} (hg : DifferentiableAt ℝ g v)
    (hpos : 0 < g v) :
    fderiv ℝ (fun w => Real.log (c * expNegInvGlue (g w))) v = (g v ^ 2)⁻¹ • fderiv ℝ g v :=
  (hasFDerivAt_log_bump hc hg.hasFDerivAt hpos).fderiv

/-- The weight bound `|∇ log μ| ≤ (1 + g^{-4}) |∇g|`. -/
theorem norm_fderiv_log_bump_le_weight {g : E → ℝ} {c : ℝ} (hc : 0 < c) {v : E}
    (hg : DifferentiableAt ℝ g v) (hpos : 0 < g v) :
    ‖fderiv ℝ (fun w => Real.log (c * expNegInvGlue (g w))) v‖ ≤
      (1 + (g v ^ 4)⁻¹) * ‖fderiv ℝ g v‖ := by
  rw [fderiv_log_bump hc hg hpos, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hx : 0 < (g v ^ 2)⁻¹ := by positivity
  have h4 : (g v ^ 4)⁻¹ = ((g v ^ 2)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  rw [h4]
  nlinarith [sq_nonneg ((g v ^ 2)⁻¹ - 1)]

/-- On the support of the cutoff `χ(L g)`, `g^{-2} ≤ (2L)²`. -/
theorem inv_sq_le_of_cutoff_ne {χ : ℝ → ℝ} (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) {L x : ℝ}
    (hx : 0 < x) (hχ : χ (L * x) ≠ 0) : (x ^ 2)⁻¹ ≤ (2 * L) ^ 2 := by
  have h1 : 1 / 2 < L * x := lt_of_not_ge (fun h => hχ (h0 _ h))
  have h2 : x⁻¹ ≤ 2 * L := by
    rw [inv_le_iff_one_le_mul₀ hx]; linarith
  rw [← inv_pow]
  exact pow_le_pow_left₀ (by positivity) h2 2

end Score

section CutScore

variable {d n q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}

/-- The cut-off score of the comparison density, for bump data: if `v ↦ h(Ψ_{i,t,0}(x,v))` is
differentiable at `z.2`, then `|A_i(z)·k| ≤ B_χ (2 H log n)² |∇_v h_{i,t}(z)| |k|`. -/
theorem abs_cutScore_le_bump (hb : BumpWith q hq c h f₀) (χ : ℝ → ℝ) (H : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (t : ℝ) (z : Phase d) (k : Pos d)
    {Bχ : ℝ} (hχ : ∀ r, |χ r| ≤ Bχ) (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0)
    (hg : DifferentiableAt ℝ (fun v => h (Ψ i t 0 (z.1, v))) z.2) :
    |cutScore f₀ h χ H Ψ i t z k| ≤
      Bχ * (2 * (H * Real.log n)) ^ 2 * ‖fderiv ℝ (fun v => h (Ψ i t 0 (z.1, v))) z.2‖ * ‖k‖ := by
  have hB : 0 ≤ Bχ := (abs_nonneg _).trans (hχ 0)
  have hc := bump_c_pos hb
  have hf := bump_eq hb
  unfold cutScore
  rw [abs_mul]
  by_cases hχz : χ (H * Real.log n * h (Ψ i t 0 z)) = 0
  · rw [hχz, abs_zero, zero_mul]; positivity
  split_ifs with hpos
  · -- on the positivity set, `h(Ψ z) > 0`
    have hdens : compDens f₀ Ψ i t z = c * expNegInvGlue (h (Ψ i t 0 z)) := by
      simp only [compDens, hf]
    have hgpos : 0 < h (Ψ i t 0 z) := by
      by_contra hle
      simp only [hdens, expNegInvGlue, not_lt.1 hle, ↓reduceIte, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have hfun : (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) =
        fun v => Real.log (c * expNegInvGlue (h (Ψ i t 0 (z.1, v)))) := by
      funext v; simp only [compDens, hf]
    rw [hfun, fderiv_log_bump hc hg hgpos]
    have hinv := inv_sq_le_of_cutoff_ne h0 hgpos hχz
    calc |χ (H * Real.log n * h (Ψ i t 0 z))| *
          |(((h (Ψ i t 0 (z.1, z.2))) ^ 2)⁻¹ • fderiv ℝ (fun v => h (Ψ i t 0 (z.1, v))) z.2) k|
        ≤ Bχ * ((2 * (H * Real.log n)) ^ 2 *
            ‖fderiv ℝ (fun v => h (Ψ i t 0 (z.1, v))) z.2‖ * ‖k‖) := by
          refine mul_le_mul (hχ _) ?_ (abs_nonneg _) hB
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
      _ = _ := by ring
  · rw [abs_zero, mul_zero]; positivity

end CutScore

end KineticRiesz.Impl.LaneF
