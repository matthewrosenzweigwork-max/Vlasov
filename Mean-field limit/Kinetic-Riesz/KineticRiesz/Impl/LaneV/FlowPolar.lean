module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# [FLOW-CD] node V8b: polarization for `C²` maps (lane V)

If `f` is `C²` at `z` and the diagonal second variation satisfies `‖D(Df·ν)(z) ν‖ ≤ M ‖ν‖²` for every `ν`, then
`‖D²f(z)‖ ≤ 2M ≤ 4M` (symmetry of `D²f(z)` and `4 B(u,v) = B(u+v,u+v) − B(u−v,u−v)`, after normalizing `u`, `v`).

NOTE (finding, recorded in Workers/V/CHECKPOINT.md): the frozen `V8bP` (FLOWCD_D_SPLIT 083e1ae0) omits `0 ≤ M`, and
is then false on the zero space (`E = PUnit`, `M < 0`: the premise reads `0 ≤ 0`, the conclusion `0 ≤ 4M`).
The node is proved with the extra premise `0 ≤ M`; its only consumer V8 uses `M = (2n)^b ≥ 0`. Internal node,
no headline impact. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

/-- The polarization identity for a symmetric bilinear map. -/
theorem polar_four {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ v w, B v w = B w v) (a b : E) :
    (4 : ℝ) • B a b = B (a + b) (a + b) - B (a - b) (a - b) := by
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [hB b a]
  module

/-- **[V8b]** polarization for `C²` maps (FLOWCD_D_SPLIT `V8bP` with `0 ≤ M`). -/
theorem polar_C2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {z : E} {M : ℝ} (hM : 0 ≤ M) (hf : ContDiffAt ℝ 2 f z)
    (hdiag : ∀ ν : E, ‖fderiv ℝ (fun z' => fderiv ℝ f z' ν) z ν‖ ≤ M * ‖ν‖ ^ 2) :
    ‖iteratedFDeriv ℝ 2 f z‖ ≤ 4 * M := by
  set B := fderiv ℝ (fderiv ℝ f) z with hBdef
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : ∀ v w, B v w = B w v := hf.isSymmSndFDerivAt (by simp)
  have hdiagB : ∀ ν : E, ‖B ν ν‖ ≤ M * ‖ν‖ ^ 2 := by
    intro ν
    have h := hdiag ν
    rwa [fderiv_clm_apply hdf (differentiableAt_const ν), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h
  -- unit vectors
  have hunit : ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖B a b‖ ≤ 2 * M := by
    intro a b ha hb
    have h4 := polar_four B hsymm a b
    have hab : ‖a + b‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have hab' : ‖a - b‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have e1 : ‖B (a + b) (a + b)‖ ≤ 4 * M := (hdiagB _).trans (by
      have := pow_le_pow_left₀ (norm_nonneg (a + b)) hab 2; nlinarith)
    have e2 : ‖B (a - b) (a - b)‖ ≤ 4 * M := (hdiagB _).trans (by
      have := pow_le_pow_left₀ (norm_nonneg (a - b)) hab' 2; nlinarith)
    have : ‖(4 : ℝ) • B a b‖ ≤ 8 * M := by
      rw [h4]; exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at this
    linarith
  have hbil : ∀ u v : E, ‖B u v‖ ≤ 2 * M * (‖u‖ * ‖v‖) := by
    intro u v
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hn : ∀ w : E, w ≠ 0 → ‖‖w‖⁻¹ • w‖ ≤ 1 := fun w hw => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    have h := hunit _ _ (hn u hu) (hn v hv)
    simp only [map_smul, smul_apply, norm_smul, norm_inv, norm_norm] at h
    have e : ‖B u v‖ = ‖u‖ * ‖v‖ * (‖u‖⁻¹ * (‖v‖⁻¹ * ‖B u v‖)) := by field_simp
    rw [e]
    have hp : 0 < ‖u‖ * ‖v‖ := mul_pos hu' hv'
    nlinarith
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
  refine (hbil _ _).trans ?_
  have : 0 ≤ ‖m 0‖ * ‖m 1‖ := by positivity
  nlinarith

end KineticRiesz.Impl.LaneV
