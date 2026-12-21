module
public import KineticRiesz.Ext.KRImpulse.Smooth
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.LaneE.IsRadialCutoff
public import KineticRiesz.Frozen.LaneE.ExistsIsRadialCutoff
public import KineticRiesz.Frozen.LaneE.ExistsIsPhaseCutoff
public import KineticRiesz.Frozen.LaneE.ExistsIsTestFamily

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ContDiff NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {χ : Pos d → ℝ}

theorem exists_smooth_truncation (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ) :
    ∃ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl := by
  let F (n : ℕ) (y : Pos d) := (1 - χ ((2 : ℝ) ^ n • y)) • K y
  have h (n : ℕ) : ∃ g : Pos d → Pos d, ContDiff ℝ ∞ g ∧
      (∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C) ∧
      ∀ y, ‖g y - F n y‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hF : ContDiff ℝ 1 (F n) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y = 0
      · subst y
        refine (contDiffAt_const (c:=(0:Pos d))).congr_of_eventuallyEq ?_
        have hl : Continuous (fun x : Pos d => ‖(2:ℝ)^n • x‖) := by fun_prop
        filter_upwards [(hl.tendsto 0).eventually (gt_mem_nhds (show ‖(2:ℝ)^n • (0:Pos d)‖ < 1 by simp))]
          with x hx
        simp [F,hχ.2.2.1 _ hx.le]
      have hc : ContDiff ℝ 1 χ := hχ.1.of_le (by simp)
      exact (contDiffAt_const.sub (hc.contDiffAt.comp y (contDiffAt_id.const_smul _))).smul
        ((hK2.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by norm_num))
    have hfar (y : Pos d) (hy : 2 < ‖y‖) : F n =ᶠ[𝓝 y] K := by
      filter_upwards [(continuous_norm.tendsto y).eventually (lt_mem_nhds hy)] with x hx
      have hle : 2 < ‖(2:ℝ)^n • x‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num)))
      simp [F,hχ.2.2.2 _ hle]
    have aux {Y : Type} [NormedAddCommGroup Y] {g : Pos d → Y} (h : Continuous g)
        (h' : ∀ x, 2 < ‖x‖ → ‖g x‖ ≤ CK) : ∃ M : ℝ, ∀ y, ‖g y‖ ≤ M := by
      obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Pos d) 2).exists_bound_of_continuousOn h.continuousOn
      refine ⟨max M CK,fun x => ?_⟩
      rcases le_or_gt ‖x‖ 2 with hx|hx
      · exact (hM x (by simpa using hx)).trans (le_max_left _ _)
      exact (h' x hx).trans (le_max_right _ _)
    obtain ⟨B,hB⟩ := aux hF.continuous (fun y hy => by
      rw [(hfar y hy).eq_of_nhds]
      simpa using (hKb 0 (by decide)).2 y (by linarith))
    obtain ⟨D,hD⟩ := aux (hF.continuous_fderiv one_ne_zero) (fun y hy => by
      rw [(hfar y hy).fderiv_eq]
      simpa only [norm_iteratedFDeriv_one] using (hKb 1 (by decide)).2 y (by linarith))
    have hL : LipschitzWith (Real.toNNReal D) (F n) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable one_ne_zero)
      intro y
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hD y).trans (Real.le_coe_toNNReal D)
    exact smooth_uniform hL.uniformContinuous hB (by positivity)
  choose Kl hKl using h
  exact ⟨Kl,hKl⟩
#print axioms exists_smooth_truncation
#print axioms KineticRiesz.exists_isTestFamily
#print axioms KineticRiesz.exists_isPhaseCutoff
#print axioms KineticRiesz.exists_isRadialCutoff
end KineticRiesz.Pro.Tagged
