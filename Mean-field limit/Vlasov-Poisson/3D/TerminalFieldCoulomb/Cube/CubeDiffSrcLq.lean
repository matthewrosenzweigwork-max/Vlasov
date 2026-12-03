import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqAbsorbGlue
import TerminalFieldCoulomb.Cube.CubeDiffSym

/-!
# The `L^q` norm of the one-outside diffusion source (5c item i6; the corresponding source passage)

`lq_gvS3_le`: the cube analogue of `lq_srcS3_le` for an arbitrary measurable vector field
`gv : Phase1 → Space` in place of `∇_u w`: any `S₃` with
`|S₃| ≤ 2 (m+1) c ∫ ‖gv z‖ H_{k+1}(Z_k, z) dz` a.e. satisfies
`‖P_k S₃‖_q ≤ 2 N c D M_{k+1}` whenever `∫ ‖gv‖^p σ ≤ D^p` (Hölder with the outside weight ratio
`∏ σ`; `N = k + (m+1)`).  Same proof as `lq_srcS3_le` (via `Comparison.flux_S3_bound`).

`lq_cubeDiffSrcSym_le`: `S₃ = cubeDiffSrcSym k (m+1) G w S` with `S ≥ 0` measurable and
`∫ S^p σ ≤ D^p` gives `‖P_k S₃‖_q ≤ N D M_{k+1}` (take `gv = S e₀`, `c = 1/2`); the source's
`(N−k) ν d² ∫ |∇_v u|² w H_{k+1}` with `S = cubeExpSrc`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Function Filter TerminalFieldCoulomb.Hierarchy
open scoped ENNReal RealInnerProductSpace

variable {k m : ℕ}

/-- The majorant `c ∫ ‖gv z‖ H_{k+1}(Z_k, z) dz` (cast form). -/
noncomputable def gvBound (k : ℕ) (c : ℝ) (m : ℕ) (G : Existence.PS (k + (m + 1)) → ℝ)
    (w : Phase1 → ℝ) (gv : Phase1 → Space) : (Fin k → Phase1) → ℝ :=
  fun Z => c * ∫ z, ‖gv z‖ * markedMarginalCast (k + 1) m (by omega) G w (Fin.snoc Z z)

theorem measurable_gvBound (c : ℝ) {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G)
    {w : Phase1 → ℝ} (hwm : Measurable w) {gv : Phase1 → Space} (hgv : Measurable gv) :
    Measurable (gvBound k c m G w gv) := by
  unfold gvBound
  have hf : StronglyMeasurable (fun q : (Fin k → Phase1) × Phase1 => ‖gv q.2‖ *
      markedMarginalCast (k + 1) m (by omega) G w (Fin.snoc q.1 q.2)) :=
    (((hgv.norm).comp measurable_snd).mul
      ((measurable_markedMarginalCast (k + 1) m (by omega) hG hwm).comp
        (measurable_snoc_pair k))).stronglyMeasurable
  exact measurable_const.mul hf.integral_prod_right'.measurable

theorem gvBound_nonneg {c : ℝ} (hc : 0 ≤ c) {G : Existence.PS (k + (m + 1)) → ℝ}
    (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ} (hw0 : ∀ z, 0 ≤ w z) (gv : Phase1 → Space)
    (Z : Fin k → Phase1) : 0 ≤ gvBound k c m G w gv Z := by
  unfold gvBound
  refine mul_nonneg hc (integral_nonneg fun z => mul_nonneg (norm_nonneg _) ?_)
  rw [← markedMarginal1_eq_cast]
  exact integral_nonneg fun _ => mul_nonneg (hG0 _) (Finset.prod_nonneg fun _ _ => hw0 _)

variable {Gp : Space → ℝ} {p q : ℝ}

set_option maxHeartbeats 1600000 in
/-- **`‖S₃‖_{q,k} ≤ 2 N c D M_{k+1}`** for `|S₃| ≤ 2(N−k) c ∫ ‖gv‖ H_{k+1}`; see the module
docstring. -/
theorem lq_gvS3_le (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q)
    (hq : 4 ≤ q) {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {c D : ℝ} (hc : 0 ≤ c)
    {gv : Phase1 → Space} (hgv : Measurable gv)
    (hD : ∫⁻ z : Phase, ‖gv (WithLp.ofLp z)‖ₑ ^ p * ENNReal.ofReal (Comparison.sigmaW z) ≤
      ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q)
    {S3 : (Fin k → Phase1) → ℝ} (hS3m : AEStronglyMeasurable S3)
    (hS3 : ∀ᵐ Z, |S3 Z| ≤ gvBound k (2 * ((m + 1 : ℕ) : ℝ) * c) m G w gv Z) :
    MemLp (fun Z => retWeight (k + (m + 1)) Gp Z * S3 Z) (ENNReal.ofReal q) volume ∧
    (∫ Z, ‖retWeight (k + (m + 1)) Gp Z * S3 Z‖ ^ q) ^ (1 / q) ≤
      2 * (k + (m + 1) : ℕ) * c * D *
        (∫ Z, ‖retWeight (k + (m + 1)) Gp Z *
          markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) ^ (1 / q) := by
  have hH1 := measurable_markedMarginalCast (k + 1) m (by omega) hG hwm
  have hgw : Measurable fun x : Phase => gv (WithLp.ofLp x) :=
    hgv.comp (WithLp.measurable_ofLp _ _)
  have hcm : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) * c := by positivity
  have h := Comparison.flux_S3_bound (N := k + (m + 1)) hGp0 hGpm hpq hc _ hgw hD (k := k)
    (by push_cast; linarith) _ (measurable_liftP hH1)
    (liftP (gvBound k (2 * ((m + 1 : ℕ) : ℝ) * c) m G w gv))
    (measurable_liftP (measurable_gvBound _ hG hwm hgv))
    (fun Z => by
      show |gvBound k (2 * ((m + 1 : ℕ) : ℝ) * c) m G w gv (fun i => WithLp.ofLp (Z i))| ≤ _
      rw [abs_of_nonneg (gvBound_nonneg hcm hG0 hw0 _ _), integral_fin_one_phase]
      simp only [gvBound]
      have e : ∀ z : Phase1, Fin.append Z (fun _ : Fin 1 => WithLp.toLp 2 z) =
          toPhaseN (k + 1) (Fin.snoc (fun i => WithLp.ofLp (Z i)) z) :=
        fun z => append_toPhaseN_one (fun i => WithLp.ofLp (Z i)) z
      simp_rw [e, liftP_toPhaseN, smul_eq_mul]
      refine le_of_eq ?_
      congr 1
      · push_cast; ring
      · exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _))
  rw [eLpNorm_retWeight_mul, eLpNorm_retWeight_mul] at h
  have hmono : eLpNorm (fun Z => retWeight (k + (m + 1)) Gp Z * S3 Z) (ENNReal.ofReal q) volume ≤
      eLpNorm (fun Z => retWeight (k + (m + 1)) Gp Z *
        gvBound k (2 * ((m + 1 : ℕ) : ℝ) * c) m G w gv Z) (ENNReal.ofReal q) volume := by
    refine eLpNorm_mono_ae ((measurable_retWeight hGpm).aestronglyMeasurable.mul hS3m) ?_
    filter_upwards [hS3] with Z hZ
    have hP := (Comparison.weightP_pos (N := k + (m + 1)) hGp0 (toPhaseN k Z)).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, retWeight_eq_weightP,
      abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left (hZ.trans (le_abs_self _)) hP
  exact ⟨memLp_of_eLpNorm_le_mul (by linarith)
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM (hmono.trans h),
    lqNorm_le_of_eLpNorm_le (by linarith) (by positivity)
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM (hmono.trans h)⟩

set_option maxHeartbeats 1600000 in
/-- **`‖P_k cubeDiffSrcSym‖_q ≤ N D M_{k+1}`** (the corresponding source passage): for `S ≥ 0` measurable with
`∫ S^p σ ≤ D^p` and `S₃ = (m+1) ∫ H_{k+1}(Z_k, z) S(z) dz`. -/
theorem lq_cubeDiffSrcSym_le (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) {G : Existence.PS (k + (m + 1)) → ℝ}
    (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ} (hwm : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) {D : ℝ} {S : Phase1 → ℝ} (hSm : Measurable S) (hS0 : ∀ z, 0 ≤ S z)
    (hD : ∫⁻ z : Phase, ‖S (WithLp.ofLp z)‖ₑ ^ p * ENNReal.ofReal (Comparison.sigmaW z) ≤
      ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q)
    (hS3m : AEStronglyMeasurable (cubeDiffSrcSym k (m + 1) G w S)) :
    MemLp (fun Z => retWeight (k + (m + 1)) Gp Z * cubeDiffSrcSym k (m + 1) G w S Z)
      (ENNReal.ofReal q) volume ∧
    (∫ Z, ‖retWeight (k + (m + 1)) Gp Z * cubeDiffSrcSym k (m + 1) G w S Z‖ ^ q) ^ (1 / q) ≤
      (k + (m + 1) : ℕ) * D *
        (∫ Z, ‖retWeight (k + (m + 1)) Gp Z *
          markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) ^ (1 / q) := by
  set e0 : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  have hn : ∀ z, ‖S z • e0‖ = S z := fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hS0 z), he0]
    simp
  have hgv : Measurable fun z => S z • e0 := hSm.smul_const e0
  have hD' : ∫⁻ z : Phase, ‖(fun z => S z • e0) (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p := by
    refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) hD
    simp only [← ofReal_norm, hn]
    rw [Real.norm_of_nonneg (hS0 _)]
  have h := lq_gvS3_le (c := (1 / 2 : ℝ)) hGp0 hGpm hpq hq hG hG0 hwm hw0 (by norm_num) hgv hD'
    hD0 hM hS3m (Eventually.of_forall fun Z => by
      simp only [cubeDiffSrcSym, gvBound, hn, markedMarginal1_eq_cast]
      refine le_of_eq ?_
      rw [abs_of_nonneg]
      · rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        ring
      · refine mul_nonneg (by positivity) (integral_nonneg fun z => mul_nonneg ?_ (hS0 z))
        rw [← markedMarginal1_eq_cast]
        exact integral_nonneg fun _ => mul_nonneg (hG0 _) (Finset.prod_nonneg fun _ _ => hw0 _))
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

end TerminalFieldCoulomb.Cube
