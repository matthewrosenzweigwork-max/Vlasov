module
public import KineticRiesz.Impl.LaneH.SlowUltra.ContinuumEntropy
public import KineticRiesz.Impl.LaneE.SingIBP
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology Metric KineticRiesz
open KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay
open KineticRiesz.Impl.LaneE.SingIBP
open scoped ENNReal ContDiff

variable {d : ℕ}

/-- Compact-support integration by parts moves the only kernel derivative
onto the actual density before the singular limit is taken. -/
theorem cut_potential_density_ibp {κ ρ : Pos d → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hρ : ContDiff ℝ 1 ρ) (hρK : HasCompactSupport ρ) (x v : Pos d) :
    (∫ y, fderiv ℝ κ (x-y) v * ρ y) = ∫ y, κ y * fderiv ℝ ρ (x-y) v := by
  let A := fun y : Pos d => κ (x-y)
  have hA : ContDiff ℝ 1 A := hκ.comp (contDiff_const.sub contDiff_id)
  have hDA (y : Pos d) : fderiv ℝ A y v = -fderiv ℝ κ (x-y) v := by
    have h := (hκ.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change fderiv ℝ (κ ∘ (fun z => x-z)) y v = _
    rw [h.fderiv]
    simp
  have hρD : HasCompactSupport (fun y => fderiv ℝ ρ y v) :=
    HasCompactSupport.fderiv_apply ℝ hρK v
  have hAa : Continuous (fun y => fderiv ℝ A y v) :=
    (hA.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hρa : Continuous (fun y => fderiv ℝ ρ y v) :=
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := A) (g := ρ) (v := v)
    ((hAa.mul hρ.continuous).integrable_of_hasCompactSupport hρK.mul_left)
    ((hA.continuous.mul hρa).integrable_of_hasCompactSupport hρD.mul_left)
    ((hA.continuous.mul hρ.continuous).integrable_of_hasCompactSupport hρK.mul_left)
    (fun y _ => hA.differentiable one_ne_zero y) (fun y _ => hρ.differentiable one_ne_zero y)
  simp_rw [hDA,neg_mul,integral_neg,neg_neg] at hIBP
  rw [← hIBP]
  let g := fun y => κ y * fderiv ℝ ρ (x-y) v
  have hrew : (fun y => A y * fderiv ℝ ρ y v) = fun y => g (x-y) := by
    funext y
    dsimp only [A,g]
    rw [sub_sub_cancel]
  rw [hrew,integral_sub_left_eq_self]

theorem cut_potential_tail_integrable {s : ℝ} (hs : 0 < s) (hsd : s < d) (r : ℝ) :
    Integrable ((closedBall (0 : Pos d) r).indicator (fun y => |rieszPotential s y|)) := by
  have hd : 1 ≤ d := by
    by_contra! hn
    have h : d = 0 := by omega
    norm_num [h] at hsd
    linarith
  let K := closedBall (0 : Pos d) r
  have h1 : IntegrableOn (fun _ : Pos d => (1:ℝ)) K := integrableOn_const ((isCompact_closedBall 0 r).measure_lt_top.ne)
  have hn := (KineticRiesz.LaneA.integrable_nearOne (d := d) hd (show s-1+1<d by linarith)).integrableOn (s := K)
  have hup := (hn.add h1).const_mul (1/s)
  apply (integrable_indicator_iff measurableSet_closedBall).2
  refine hup.mono' (measurable_rieszPotential s).abs.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  exact abs_rieszPotential_le_bdd hs y

theorem tendsto_cut_potential_defect_integral {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun n : ℕ => ∫ y : Pos d, |(1-cutε (epsSeq n) y)*rieszPotential s y|) atTop (𝓝 0) := by
  let F := fun (n : ℕ) (y : Pos d) => |(1-cutε (epsSeq n) y)*rieszPotential s y|
  let G := (closedBall (0 : Pos d) 2).indicator fun y => |rieszPotential s y|
  have hin : Integrable G := cut_potential_tail_integrable hs hsd 2
  have hf (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    ((measurable_const.sub (continuous_cutε (epsSeq n)).measurable).mul
      (measurable_rieszPotential s)).abs.aestronglyMeasurable
  have hab (n : ℕ) : ∀ᵐ y ∂volume, ‖F n y‖ ≤ G y := by
    refine ae_of_all _ fun y => ?_
    have hε : epsSeq n ≤ 1 := by
      unfold epsSeq
      have h₁ : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    by_cases hy : y ∈ closedBall (0 : Pos d) 2
    · rw [show G y = |rieszPotential s y| from indicator_of_mem hy _,Real.norm_of_nonneg (abs_nonneg _)]
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cutε_le_one _ _))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [cutε_nonneg (epsSeq n) y])
    · have hY : 2 * epsSeq n ≤ ‖y‖ := by
        rw [mem_closedBall_zero_iff,not_le] at hy
        linarith
      rw [show G y = 0 from indicator_of_notMem hy _]
      simp [F,cutε_eq_one (epsSeq_pos _) hY]
  have hp : ∀ᵐ y : Pos d ∂volume, Tendsto (fun n => F n y) atTop (𝓝 0) := by
    refine ae_of_all _ fun y => ?_
    by_cases hy : y = 0
    · subst y
      simp [F,rieszPotential,hs.ne',Real.zero_rpow (neg_ne_zero.mpr hs.ne')]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_cutε_eq_one (d := d) hy] with n hn
      simp [F,hn]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence G hf hin hab hp

end KineticRiesz.Impl.LaneH.SlowUltra
