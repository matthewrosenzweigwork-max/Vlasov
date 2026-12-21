module

public import KineticRiesz.Pro.AngKernel

/-! A pointwise derivative bound by an arbitrary nonnegative integrable envelope.
The smooth splitting and integration by parts adapt the corresponding steps in N6Log. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

theorem ang_near_bound (s : ℝ) (hε : 0 < ε) (y : Pos d) :
    ‖(1 - cutε ε y) • rieszForce s y‖ ≤ angNear s ε y := by
  unfold angNear
  split_ifs with hy
  · rw [norm_smul,Real.norm_eq_abs]
    have h : |1 - cutε ε y| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [cutε_nonneg ε y, cutε_le_one ε y]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (LaneA.norm_rieszForce_le_rpow s y)
  · rw [cutε_eq_one hε (not_le.mp hy).le]
    simp

theorem ang_far_bound (hs0 : 0 ≤ s) (hε : 0 < ε)
    (hM : ∀ y, ‖fderiv ℝ (sbump d) y‖ ≤ M) (y e : Pos d) (hy : y ≠ 0) :
    ‖fderiv ℝ (fun z => cutε ε z • rieszForce s z) y e‖ ≤
      (M * ε⁻¹ * angNear s ε y + (s + 3) * angFar s ε y) * ‖e‖ := by
  have hK : ContDiffOn ℝ 1 (rieszForce (d := d) s) {0}ᶜ :=
    (LaneH.contDiffOn_rieszForce (d := d) s).of_le (by exact_mod_cast le_top)
  rw [fderiv_cut_smul_apply hK _ hy, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold angNear
    split_ifs with h
    · rw [norm_smul, mul_right_comm (M * ε⁻¹)]
      exact mul_le_mul (((fderiv ℝ (cutε ε) y).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_cutε_le hε hM y) (norm_nonneg _)))
        (LaneA.norm_rieszForce_le_rpow s y) (norm_nonneg _) (by
          have hM0 := (norm_nonneg _).trans (hM y)
          positivity)
    · rw [fderiv_cutε_eq_zero hε (Or.inr (not_le.mp h))]
      simp
  · unfold angFar
    split_ifs with h
    · rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cutε_le_one ε y)).trans
        (((fderiv ℝ (rieszForce s) y).le_opNorm e).trans
          (mul_le_mul_of_nonneg_right (LaneF.norm_fderiv_rieszForce_le s hs0 hy) (norm_nonneg _)))
    · rw [cutε_eq_zero hε (not_lt.mp h)]
      simp


theorem ang_grad_bound (hs0 : 0 ≤ s) (hsd1 : s + 1 < d) (hε : 0 < ε)
    (hM : ∀ y, ‖fderiv ℝ (sbump d) y‖ ≤ M) {f : Phase d → ℝ} (hf : FieldOK f)
    (x : Pos d) (B : Pos d → ℝ)
    (hb : ∀ y, |spatialDensity f (x-y)| + ε * ‖fderiv ℝ (spatialDensity f) (x-y)‖ ≤ B y)
    (hI : Integrable (fun y => angK s M ε y * B y)) :
    ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤ ∫ y, angK s M ε y * B y := by
  let ρ := spatialDensity f
  have hρ : ContDiff ℝ 1 ρ := hf.2.1
  have hρc : HasCompactSupport ρ := hf.2.2
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hB0 (y : Pos d) : 0 ≤ B y := le_trans (by positivity) (hb y)
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun y =>
    mul_nonneg (angK_nonneg hs0 hM0 hε y) (hB0 y)) fun e => ?_
  rw [fderiv_rieszFieldSmooth_apply hs0 hsd1 hρ hρc x e]
  -- split the kernel as `(1 - ψ_ε) K + ψ_ε K`
  have hd : 1 ≤ d := one_le_d_of hs0 hsd1
  have hKloc := LaneA.locallyIntegrable_rieszForce hd hs0 hsd1
  have hDc : Continuous fun t => fderiv ℝ ρ (x - t) e :=
    ((hρ.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const
  have hDcs : HasCompactSupport fun t => fderiv ℝ ρ (x - t) e :=
    LaneH.hasCompactSupport_comp_sub
      ((hρc.fderiv ℝ).comp_left (g := fun L : Pos d →L[ℝ] ℝ => L e) (by simp)) x
  have hfull : Integrable fun t => fderiv ℝ ρ (x - t) e • rieszForce s t :=
    hKloc.integrable_smul_left_of_hasCompactSupport hDc hDcs
  have hKm : AEStronglyMeasurable (rieszForce (d := d) s) volume :=
    (LaneH.measurable_rieszForce s).aestronglyMeasurable
  have hint1 : Integrable fun t => fderiv ℝ ρ (x - t) e • ((1 - cutε ε t) • rieszForce s t) := by
    refine hfull.norm.mono' (hDc.aestronglyMeasurable.smul
      ((continuous_const.sub (continuous_cutε ε)).aestronglyMeasurable.smul hKm))
      (ae_of_all _ fun t => ?_)
    rw [norm_smul, norm_smul, norm_smul]
    have h2 : ‖1 - cutε ε t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [cutε_nonneg ε t, cutε_le_one ε t]
    calc ‖fderiv ℝ ρ (x - t) e‖ * (‖1 - cutε ε t‖ * ‖rieszForce s t‖)
        ≤ ‖fderiv ℝ ρ (x - t) e‖ * (1 * ‖rieszForce s t‖) := by gcongr
      _ = ‖fderiv ℝ ρ (x - t) e‖ * ‖rieszForce s t‖ := by ring
  have hint2 : Integrable fun t => fderiv ℝ ρ (x - t) e • (cutε ε t • rieszForce s t) := by
    refine hfull.norm.mono' (hDc.aestronglyMeasurable.smul
      ((continuous_cutε ε).aestronglyMeasurable.smul hKm)) (ae_of_all _ fun t => ?_)
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs (cutε ε t)]
    have h2 := abs_cutε_le_one ε t
    calc ‖fderiv ℝ ρ (x - t) e‖ * (|cutε ε t| * ‖rieszForce s t‖)
        ≤ ‖fderiv ℝ ρ (x - t) e‖ * (1 * ‖rieszForce s t‖) := by gcongr
      _ = ‖fderiv ℝ ρ (x - t) e‖ * ‖rieszForce s t‖ := by ring
  have hsplit : (fun t => fderiv ℝ ρ (x - t) e • rieszForce s t) =
      fun t => fderiv ℝ ρ (x - t) e • ((1 - cutε ε t) • rieszForce s t) +
        fderiv ℝ ρ (x - t) e • (cutε ε t • rieszForce s t) := by
    funext t
    rw [← smul_add, ← add_smul, sub_add_cancel, one_smul]
  rw [hsplit, integral_add hint1 hint2]
  have hK : ContDiffOn ℝ 1 (rieszForce (d := d) s) {0}ᶜ :=
    (LaneH.contDiffOn_rieszForce (d := d) s).of_le (by exact_mod_cast le_top)
  set kc : Pos d → Pos d := fun t => cutε ε t • rieszForce s t with hkc
  have hkcC : ContDiff ℝ 1 kc := contDiff_cut_smul hK hε
  set φ : Pos d → ℝ := fun y => ρ (x - y) with hφ
  have hφC : ContDiff ℝ 1 φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := LaneH.hasCompactSupport_comp_sub hρc x
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hφd : ∀ y, HasFDerivAt φ (-(fderiv ℝ ρ (x - y))) y := by
    intro y
    have := (hρd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simpa [hφ, Function.comp_def] using this
  have hDφc : Continuous fun y => fderiv ℝ φ y e :=
    (hφC.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφcs : HasCompactSupport fun y => fderiv ℝ φ y e :=
    (hφc.fderiv ℝ).comp_left (g := fun L : Pos d →L[ℝ] ℝ => L e) (by simp)
  have hkcc : Continuous kc := hkcC.continuous
  have hDkcc : Continuous fun y => fderiv ℝ kc y e :=
    (hkcC.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hIBP : ∫ y, φ y • fderiv ℝ kc y e = -∫ y, fderiv ℝ φ y e • kc y :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((hDφc.smul hkcc).integrable_of_hasCompactSupport hDφcs.smul_right)
      ((hφC.continuous.smul hDkcc).integrable_of_hasCompactSupport hφc.smul_right)
      ((hφC.continuous.smul hkcc).integrable_of_hasCompactSupport hφc.smul_right)
      (fun y _ => hφC.differentiable one_ne_zero y)
      (fun y _ => hkcC.differentiable one_ne_zero y)
  have hconv : (fun t => fderiv ℝ ρ (x - t) e • (cutε ε t • rieszForce s t)) =
      fun t => -(fderiv ℝ φ t e • kc t) := by
    funext t; rw [(hφd t).fderiv]; simp [hkc]
  rw [hconv, integral_neg, ← hIBP]
  have hintF : Integrable (fun y => φ y • fderiv ℝ kc y e) :=
    (hφC.continuous.smul hDkcc).integrable_of_hasCompactSupport hφc.smul_right
  rw [← integral_add hint1 hintF,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hI.mul_const ‖e‖) ?_
  filter_upwards [ae_ne_zero (d := d) hd] with y hy
  have hval : |φ y| ≤ B y := (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))).trans (hb y)
  have hder : ‖fderiv ℝ ρ (x-y)‖ ≤ ε⁻¹ * B y := by
    rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb y)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul (φ y), Real.norm_eq_abs (φ y)]
  have h1 := ((fderiv ℝ ρ (x-y)).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right hder (norm_nonneg _))
  have h2 := ang_near_bound s hε y
  have h3 := ang_far_bound hs0 hε hM y e hy
  refine (add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by have := hB0 y; positivity))
    (mul_le_mul hval h3 (norm_nonneg _) (hB0 y))).trans ?_
  unfold angK
  exact le_of_eq (by ring)

end KineticRiesz.Impl.LaneE.C4
