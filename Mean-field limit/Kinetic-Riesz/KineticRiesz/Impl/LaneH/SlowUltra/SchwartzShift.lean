module
public import KineticRiesz.Impl.LaneH.SlowUltra.TargetCompact
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open scoped ContDiff
variable {d : ℕ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem avgShift_schwartz_hasFDeriv (μ : Measure (Pos d)) [IsFiniteMeasure μ]
    (p : SchwartzMap (Pos d) F) (x : Pos d) :
    HasFDerivAt (avgShift μ p) (avgShift μ (fderiv ℝ p) x) x := by
  let dp := SchwartzMap.fderivCLM ℝ (Pos d) F p
  obtain ⟨B₀,_,hB₀⟩ := p.decay 0 0
  obtain ⟨B₁,_,hB₁⟩ := dp.decay 0 0
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at hB₀ hB₁
  have hInt (x : Pos d) : Integrable (fun u => p (x-u)) μ :=
    (integrable_const B₀).mono' (p.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun u => hB₀ (x-u))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := univ)
    (F := fun x u => p (x-u)) (F' := fun x u => fderiv ℝ p (x-u)) (bound := fun _ => B₁)
    (by simp) (Eventually.of_forall fun x => (hInt x).1) (hInt x)
    (dp.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ (fun u x _ => hB₁ (x-u))) (integrable_const B₁) (ae_of_all _ (fun u x _ => ?_))
  have h := (p.hasFDerivAt (x-u)).comp x ((hasFDerivAt_id x).sub_const u)
  rwa [ContinuousLinearMap.comp_id] at h

theorem avgShift_schwartz_contDiff_nat (μ : Measure (Pos d)) [IsFiniteMeasure μ] (k : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (p : SchwartzMap (Pos d) G), ContDiff ℝ k (avgShift μ p) := by
  induction k with
  | zero =>
    intro G _ _ _ p
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.2 (fun x => (avgShift_schwartz_hasFDeriv μ p x).continuousAt)
  | succ k ih =>
    intro G _ _ _ p
    exact (contDiff_succ_iff_hasFDerivAt (n := k)).2
      ⟨_,ih (SchwartzMap.fderivCLM ℝ (Pos d) G p),avgShift_schwartz_hasFDeriv μ p⟩

theorem avgShift_schwartz_iterated (μ : Measure (Pos d)) [IsFiniteMeasure μ] (k : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (p : SchwartzMap (Pos d) G) (x : Pos d),
      iteratedFDeriv ℝ k (avgShift μ p) x = avgShift μ (iteratedFDeriv ℝ k p) x := by
  induction k with
  | zero =>
    intro G _ _ _ p x
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ (Pos d) G).symm.toLinearIsometry.integral_comp_comm _).symm
  | succ k ih =>
    intro G _ _ _ p x
    let dp := SchwartzMap.fderivCLM ℝ (Pos d) G p
    have hfd : fderiv ℝ (avgShift μ p) = avgShift μ dp := funext fun y =>
      (avgShift_schwartz_hasFDeriv μ p y).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,hfd,ih dp x]
    simp only [avgShift,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    let e : (Pos d [×k]→L[ℝ] (Pos d →L[ℝ] G)) ≃L[ℝ] (Pos d [×(k+1)]→L[ℝ] G) :=
      (continuousMultilinearCurryRightEquiv' ℝ k (Pos d) G).symm.toContinuousLinearEquiv
    exact (ContinuousLinearEquiv.integral_comp_comm (μ := μ) e
      (fun u => iteratedFDeriv ℝ k (fderiv ℝ p) (x-u))).symm

/-- Integration of actual translates against a compactly carried finite
measure preserves every Schwartz seminorm. The measure can be singular. -/
def avgShiftSchwartz (μ : Measure (Pos d)) [IsFiniteMeasure μ]
    (p : SchwartzMap (Pos d) F) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ᵐ u ∂μ, ‖u‖ ≤ M) : SchwartzMap (Pos d) F where
  toFun := avgShift μ p
  smooth' := contDiff_infty.2 fun n => avgShift_schwartz_contDiff_nat μ n p
  decay' := by
    intro k n
    obtain ⟨C₀,hC₀,h0⟩ := p.decay 0 n
    obtain ⟨C₁,hC₁,h1⟩ := p.decay k n
    simp only [pow_zero,one_mul] at h0
    let B := (1+M)^k * max C₀ C₁
    refine ⟨B * μ.real univ,fun x => ?_⟩
    rw [avgShift_schwartz_iterated]
    calc
      _ ≤ ‖x‖^k * ∫ u, ‖iteratedFDeriv ℝ n p (x-u)‖ ∂μ := by
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ u, ‖x‖^k * ‖iteratedFDeriv ℝ n p (x-u)‖ ∂μ := (integral_const_mul _ _).symm
      _ ≤ _ := by
        have hcont : Continuous (fun u => iteratedFDeriv ℝ n p (x-u)) :=
          (p.smooth ⊤ |>.continuous_iteratedFDeriv (mod_cast le_top)).comp
            (continuous_const.sub continuous_id)
        have hi : Integrable (fun u => iteratedFDeriv ℝ n p (x-u)) μ :=
          (integrable_const C₀).mono' hcont.aestronglyMeasurable (ae_of_all _ fun u => h0 _)
        rw [show B * μ.real univ = ∫ _u, B ∂μ by rw [integral_const,smul_eq_mul,mul_comm]]
        refine integral_mono_ae (hi.norm.const_mul _) (integrable_const B) ?_
        filter_upwards [hU] with u hu
        have hxu : ‖x‖ ≤ ‖x-u‖ + M := by
          calc
            _ = ‖(x-u)+u‖ := by rw [sub_add_cancel]
            _ ≤ ‖x-u‖+M := (norm_add_le _ _).trans (by gcongr)
        by_cases h : 1 ≤ ‖x-u‖
        · have hxx : ‖x‖ ≤ (1+M)*‖x-u‖ := by nlinarith only [hxu,mul_nonneg hM (sub_nonneg.mpr h)]
          calc
            _ ≤ ((1+M)*‖x-u‖)^k * ‖iteratedFDeriv ℝ n p (x-u)‖ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxx _) (norm_nonneg _)
            _ = (1+M)^k * (‖x-u‖^k * ‖iteratedFDeriv ℝ n p (x-u)‖) := by rw [mul_pow,mul_assoc]
            _ ≤ _ := by unfold B; gcongr; exact (h1 _).trans (le_max_right _ _)
        · have hxx : ‖x‖ ≤ 1+M := by linarith
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxx _) ((h0 _).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)

end KineticRiesz.Impl.LaneH.SlowUltra
