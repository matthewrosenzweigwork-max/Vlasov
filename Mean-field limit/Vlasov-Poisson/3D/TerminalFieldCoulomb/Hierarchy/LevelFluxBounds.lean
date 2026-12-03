import Mathlib
import TerminalFieldCoulomb.Hierarchy.NormFluxBridge

/-!
# Level bookkeeping for eq:allflux (A43(b); nodes `cmp_norm_ineq`, `cmp_barrier`, the corresponding source passage)

The barrier induction runs over the levels `j` of one density `G` on `PS N`, with
`N_j = ∫ ‖P_j H_j‖^q`, `H_j = markedMarginalCast j (N − j) _ G w` (`N_j = 0` for `j > N`).
The registered flux bounds (`lq_fluxJ_le`, …) are stated for `G` on `PS (k + (m + 1))`
(resp. `PS (k + (m + 2))`). This file removes the `N ↔ k + m` casts and the edge levels:

* `levelNormQ`, `levelNormQ_eq`, `levelNormQ_of_lt`, `levelNormQ_nonneg`, `levelNormQ_castPS`:
  `N_j` as a function of the level, its value for any decomposition `j + m = N`, and its
  invariance under `castPS`.
* `lq_fluxJ_level`, `lq_srcS1_level`, `lq_srcS2_level`, `lq_srcS3_level`: eq:allflux at level
  `k` for any `m` (`N = k + m`), with `M_{k+1} = N_{k+1}^{1/q}`, `M_{k+2} = N_{k+2}^{1/q}`.
  The edge levels (`m = 0` for `J, S₁, S₃`; `m ≤ 1` for `S₂`) hold because the flux vanishes
  there.
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory Set Function
open scoped ENNReal

/-- `N_j = ∫ ‖P_j H_j‖^q` with `H_j = markedMarginalCast j (N − j) _ G w`, and `0` for `j > N`. -/
noncomputable def levelNormQ (N : ℕ) (Gp : Space → ℝ) (q : ℝ) (G : Existence.PS N → ℝ)
    (w : Phase1 → ℝ) (j : ℕ) : ℝ :=
  if h : j ≤ N then
    ∫ Z : Fin j → Phase1,
      ‖retWeight N Gp Z * markedMarginalCast j (N - j) (Nat.add_sub_cancel' h) G w Z‖ ^ q
  else 0

variable {N : ℕ} {Gp : Space → ℝ} {q : ℝ} {G : Existence.PS N → ℝ} {w : Phase1 → ℝ}

theorem levelNormQ_eq {j m : ℕ} (h : j + m = N) :
    levelNormQ N Gp q G w j =
      ∫ Z : Fin j → Phase1, ‖retWeight N Gp Z * markedMarginalCast j m h G w Z‖ ^ q := by
  obtain rfl : m = N - j := by omega
  simp only [levelNormQ, show j ≤ N by omega, ↓reduceDIte]

theorem levelNormQ_of_lt {j : ℕ} (h : N < j) : levelNormQ N Gp q G w j = 0 := by
  simp only [levelNormQ, show ¬ j ≤ N by omega, ↓reduceDIte]

theorem levelNormQ_nonneg (j : ℕ) : 0 ≤ levelNormQ N Gp q G w j := by
  unfold levelNormQ
  split_ifs
  · exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

theorem castPS_castPS {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') (z : Existence.PS n) :
    castPS h' (castPS h z) = castPS (h.trans h') z := by
  subst h; subst h'; rfl

/-- `N_j` is invariant under the particle-number cast `castPS`. -/
theorem levelNormQ_castPS {n n' : ℕ} (h : n = n') (G' : Existence.PS n' → ℝ) (j : ℕ) :
    levelNormQ n Gp q (fun z => G' (castPS h z)) w j = levelNormQ n' Gp q G' w j := by
  subst h; rfl

theorem markedMarginalCast_castPS {n n' : ℕ} (h : n = n') (G' : Existence.PS n' → ℝ) {j m : ℕ}
    (hj : j + m = n) :
    markedMarginalCast j m hj (fun z => G' (castPS h z)) w =
      markedMarginalCast j m (hj.trans h) G' w := by
  subst h; rfl

theorem zero_lq_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} {X : ℝ}
    (hq : 0 < q) (hf : ∀ᵐ x ∂μ, f x = 0) (hX : 0 ≤ X) : (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) ≤ X := by
  have : ∫ x, ‖f x‖ ^ q ∂μ = 0 := integral_eq_zero_of_ae (by
    filter_upwards [hf] with x hx
    simp [hx, Real.zero_rpow hq.ne'])
  rw [this, Real.zero_rpow (by positivity)]
  exact hX

/-! ### eq:allflux at every level -/

variable {ψ : Space → ℝ} {ζ a : ℝ} {k m : ℕ} {p : ℝ}

theorem kappa_nonneg' (hζ : 0 < ζ) (hζa : ζ < a) : 0 ≤ Comparison.kappa a q :=
  Real.rpow_nonneg (hζ.trans hζa).le _

/-- **`‖J_i‖_{q,k} ≤ C κ M_{k+1}` at every level** (eq:allflux): for `G` on `PS (k + m)`, any
`m` (zero flux when `m = 0`). -/
theorem lq_fluxJ_level (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + m) → ℝ} (hG : Measurable G) (hwm : Measurable w) {Cw : ℝ}
    (hw : ∀ z, |w z| ≤ Cw)
    (hM : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q) (i : Fin k) :
    (∫ Z, ‖retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i‖ ^ q) ^ (1 / q) ≤
      Comparison.fluxConst * Cw * Comparison.kappa a q *
        levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q) := by
  have hCw : 0 ≤ Cw := (abs_nonneg _).trans (hw 0)
  cases m with
  | zero =>
    refine zero_lq_le (q := q) (μ := (volume : Measure (Fin k → Phase1))) (by linarith) (ae_of_all _ fun Z => ?_) ?_
    · simp only [fluxJ, smul_zero]
    exact (mul_nonneg (mul_nonneg (mul_nonneg Comparison.fluxConst_nonneg hCw)
        (kappa_nonneg' hζ hζa)) (Real.rpow_nonneg (levelNormQ_nonneg _) _))
  | succ m =>
    rw [levelNormQ_eq (show k + 1 + m = k + (m + 1) by omega)]
    exact lq_fluxJ_le hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw (hM m _) i

/-- **`‖S₁‖_{q,k} ≤ C k κ A₁ M_{k+1}` at every level** (eq:allflux). -/
theorem lq_srcS1_level (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + m) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) {Cw A1 : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hM : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q) :
    (∫ Z, ‖retWeight (k + m) Gp Z * srcS1 ψ ζ a k m G w Z‖ ^ q) ^ (1 / q) ≤
      Comparison.fluxConst * k * Comparison.kappa a q * A1 *
        levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q) := by
  have hA1 : 0 ≤ A1 := A1_nonneg_of hDw
  cases m with
  | zero =>
    refine zero_lq_le (q := q) (μ := (volume : Measure (Fin k → Phase1))) (by linarith) (ae_of_all _ fun Z => ?_) ?_
    · simp only [srcS1, mul_zero]
    exact (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Comparison.fluxConst_nonneg
        (Nat.cast_nonneg k)) (kappa_nonneg' hζ hζa)) hA1)
        (Real.rpow_nonneg (levelNormQ_nonneg _) _))
  | succ m =>
    rw [levelNormQ_eq (show k + 1 + m = k + (m + 1) by omega)]
    exact lq_srcS1_le hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw (hM m _)

/-- **`‖S₂‖_{q,k} ≤ C N κ D M_{k+2}` at every level** (eq:allflux, `N = k + m`; zero source when
`m ≤ 1`). -/
theorem lq_srcS2_level (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + m) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) {Cw A1 D : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D)
    (hM : ∀ m' (h : k + 2 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 2) m' h G w Z‖ ^ q) :
    (∫ Z, ‖retWeight (k + m) Gp Z * srcS2 ψ ζ a k m G w Z‖ ^ q) ^ (1 / q) ≤
      (k + m : ℕ) * Comparison.fluxConst * Cw * Comparison.kappa a q * D *
        levelNormQ (k + m) Gp q G w (k + 2) ^ (1 / q) := by
  have hCw : 0 ≤ Cw := (abs_nonneg _).trans (hw 0)
  have hR : 0 ≤ (k + m : ℕ) * Comparison.fluxConst * Cw * Comparison.kappa a q * D *
      levelNormQ (k + m) Gp q G w (k + 2) ^ (1 / q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      Comparison.fluxConst_nonneg) hCw) (kappa_nonneg' hζ hζa)) hD0)
      (Real.rpow_nonneg (levelNormQ_nonneg _) _)
  match m, G, hG, hGi, hG0, hM, hR with
  | 0, G, _, _, _, _, hR => exact zero_lq_le (q := q) (μ := (volume : Measure (Fin k → Phase1))) (by linarith) (ae_of_all _ fun Z => by simp only [srcS2, mul_zero]) hR
  | 1, G, _, _, _, _, hR => exact zero_lq_le (q := q) (μ := (volume : Measure (Fin k → Phase1))) (by linarith) (ae_of_all _ fun Z => by simp only [srcS2, mul_zero]) hR
  | m + 2, G, hG, hGi, hG0, hM, _ =>
    rw [levelNormQ_eq (show k + 2 + m = k + (m + 2) by omega)]
    exact lq_srcS2_le hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD hD0 (hM m _)

/-- **`‖S₃‖_{q,k} ≤ 2 N b D M_{k+1}` at every level** (eq:allflux, `N = k + m`): any `S₃` with
`|S₃| ≤ srcS3Bound k b m G w` a.e. (the conclusion of `abs_omSource_clip_le_ae`). -/
theorem lq_srcS3_level (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) {G : Existence.PS (k + m) → ℝ} (hG : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {b D : ℝ} (hb : 0 ≤ b)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D)
    (hM : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q)
    {S3 : (Fin k → Phase1) → ℝ} (hS3m : AEStronglyMeasurable S3)
    (hS3 : ∀ᵐ Z, |S3 Z| ≤ srcS3Bound k b m G w Z) :
    (∫ Z, ‖retWeight (k + m) Gp Z * S3 Z‖ ^ q) ^ (1 / q) ≤
      2 * (k + m : ℕ) * b * D * levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q) := by
  cases m with
  | zero =>
    refine zero_lq_le (q := q) (μ := (volume : Measure (Fin k → Phase1))) (by linarith) ?_ (mul_nonneg (by positivity)
      (Real.rpow_nonneg (levelNormQ_nonneg _) _))
    filter_upwards [hS3] with Z hZ
    have : S3 Z = 0 := abs_nonpos_iff.1 (by simpa [srcS3Bound] using hZ)
    simp [this]
  | succ m =>
    rw [levelNormQ_eq (show k + 1 + m = k + (m + 1) by omega)]
    exact lq_srcS3_le hGp0 hGpm hpq hq hG hG0 hwm hw0 hb hD hD0 (hM m _) hS3m hS3

end TerminalFieldCoulomb.Hierarchy
