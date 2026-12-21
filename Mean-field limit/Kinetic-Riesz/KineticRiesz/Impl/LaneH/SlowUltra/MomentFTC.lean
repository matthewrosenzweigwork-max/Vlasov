module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz

variable {d : ℕ}

theorem mean_compact_continuous {B : ℝ} {g : Phase d → ℝ}
    (hg : Continuous g) (hK : HasCompactSupport g)
    {A : ℝ → Phase d → ℝ} (hA : Continuous (Function.uncurry A)) :
    ContinuousOn (fun t => ∫ z, A t z * g z) (Icc 0 B) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hA.continuousOn
  apply continuousOn_of_dominated (F := fun t z => A t z * g z)
    (bound := fun z => max M 0 * ‖g z‖)
  · intro t _
    have hAt : Continuous (fun z => A t z) :=
      hA.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Phase d => (t,z)))
    exact (hAt.mul hg).aestronglyMeasurable
  · intro t ht
    refine ae_of_all _ (fun z => ?_)
    by_cases hz : z ∈ tsupport g
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM (t,z) ⟨ht,hz⟩).trans (le_max_left _ _)) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · exact (hg.integrable_of_hasCompactSupport hK).norm.const_mul _
  · exact ae_of_all _ (fun z =>
      ((hA.comp (continuous_id.prodMk continuous_const : Continuous (fun t : ℝ => (t,z)))).mul
        continuous_const).continuousOn)

/-- Average the characteristic FTC against the original compact datum.
The check is on the actual integrated moment, not on a formal derivative
of a possibly nonintegrable function. -/
theorem mean_compact_ftc {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) B) {g : Phase d → ℝ}
    (hg : Continuous g) (hK : HasCompactSupport g)
    {A V : ℝ → Phase d → ℝ} (hA : Continuous (Function.uncurry A))
    (hV : Continuous (Function.uncurry V))
    (hDer : ∀ z u, u ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun x => A x z) (V u z) (Ioi u) u) :
    (∫ z, A t z * g z) - (∫ z, A 0 z * g z) = ∫ u in (0 : ℝ)..t, ∫ z, V u z * g z := by
  have hFit : ∀ u, Integrable (fun z => A u z * g z) := by
    intro u
    have hAu : Continuous (fun z => A u z) :=
      hA.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Phase d => (u,z)))
    exact (hAu.mul hg).integrable_of_hasCompactSupport hK.mul_left
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hV.continuousOn
  let D : ℝ → Phase d → ℝ := fun u z => V u z * g z
  have hDc : Continuous (Function.uncurry D) := hV.mul (hg.comp continuous_snd)
  have hbound : ∀ u ∈ Icc (0 : ℝ) t, ∀ z, ‖D u z‖ ≤ max M 0 * ‖g z‖ := by
    intro u hu z
    by_cases hz : z ∈ tsupport g
    · change ‖V u z * g z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM (u,z) ⟨⟨hu.1,hu.2.trans ht.2⟩,hz⟩).trans (le_max_left _ _)) (norm_nonneg _)
    · simp [D,image_eq_zero_of_notMem_tsupport hz]
  have hInt : Integrable (Function.uncurry D) ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
    have hbd : Integrable (fun x : ℝ × Phase d => (1 : ℝ) * (max M 0 * ‖g x.2‖))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod ((hg.integrable_of_hasCompactSupport hK).norm.const_mul _)
    refine hbd.mono' hDc.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hDc.norm.measurable (by fun_prop))]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ae_of_all _ (fun z => by simpa using hbound u ⟨hu.1.le,hu.2⟩ z)
  have hFTC (z : Phase d) : A t z * g z - A 0 z * g z = ∫ u in (0 : ℝ)..t, D u z := by
    have hAc := hA.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
    have hVc := hDc.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hAc.mul continuous_const).continuousOn ?_ (hVc.intervalIntegrable _ _)).symm
    intro u hu
    exact (hDer z u ⟨hu.1,hu.2.trans_le ht.2⟩).mul_const (g z)
  rw [← integral_sub (hFit t) (hFit 0)]
  simp_rw [hFTC,intervalIntegral.integral_of_le ht.1]
  exact integral_integral_swap (f := fun z u => D u z) hInt.swap

/-- A strictly positive second mean derivative at the initial datum gives
a strictly positive signed observable at a fixed positive time. -/
theorem mean_compact_positive {B : ℝ} (hB : 0 < B) {g : Phase d → ℝ}
    (hg : Continuous g) (hK : HasCompactSupport g)
    {A V C : ℝ → Phase d → ℝ}
    (hA : Continuous (Function.uncurry A)) (hV : Continuous (Function.uncurry V))
    (hC : Continuous (Function.uncurry C))
    (hD₁ : ∀ z u, u ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun x => A x z) (V u z) (Ioi u) u)
    (hD₂ : ∀ z u, u ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun x => V x z) (C u z) (Ioi u) u)
    (ha : ∫ z, A 0 z * g z = 0) (hv : ∫ z, V 0 z * g z = 0)
    (hc : 0 < ∫ z, C 0 z * g z) :
    ∃ T ∈ Ioo (0 : ℝ) B, 0 < ∫ z, A T z * g z := by
  let AC : ℝ → ℝ := fun t => ∫ z, C t z * g z
  let AV : ℝ → ℝ := fun t => ∫ z, V t z * g z
  have hAC : ContinuousOn AC (Icc (0 : ℝ) B) := mean_compact_continuous hg hK hC
  have hAV : ContinuousOn AV (Icc (0 : ℝ) B) := mean_compact_continuous hg hK hV
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) B := ⟨le_rfl,hB.le⟩
  have hN : ∀ᶠ t in nhdsWithin (0 : ℝ) (Icc (0 : ℝ) B), AC 0 / 2 < AC t :=
    (hAC 0 hz).eventually (eventually_gt_nhds (by change AC 0 / 2 < AC 0; linarith))
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hN)
  let T := min r B / 2
  have hT : 0 < T := half_pos (lt_min hr hB)
  have hTr : T < r := by
    change min r B / 2 < r
    linarith [min_le_left r B]
  have hTB : T < B := by
    change min r B / 2 < B
    linarith [min_le_right r B]
  have hTmem : T ∈ Icc (0 : ℝ) B := ⟨hT.le,hTB.le⟩
  have hPos' : ∀ u ∈ Icc (0 : ℝ) T, AC 0 / 2 ≤ AC u := by
    intro u hu
    have huB : u ∈ Icc (0 : ℝ) B := ⟨hu.1,hu.2.trans hTB.le⟩
    have hr' : u ∈ Metric.ball (0 : ℝ) r := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]; exact hu.2.trans_lt hTr
    exact ((hrS hr') huB).le
  have hVb : ∀ u ∈ Icc (0 : ℝ) T, (AC 0 / 2) * u ≤ AV u := by
    intro u hu
    have huB : u ∈ Icc (0 : ℝ) B := ⟨hu.1,hu.2.trans hTB.le⟩
    have he := mean_compact_ftc huB hg hK hV hC hD₂
    rw [hv,sub_zero] at he
    change AV u = ∫ v in (0 : ℝ)..u, AC v at he
    rw [he]
    have hm := intervalIntegral.integral_mono_on hu.1
      (f := fun _ => AC 0 / 2) (g := AC) (μ := volume) intervalIntegrable_const
      ((hAC.mono (Icc_subset_Icc le_rfl huB.2)).intervalIntegrable_of_Icc hu.1)
      (fun v hv => hPos' v ⟨hv.1,hv.2.trans hu.2⟩)
    rw [intervalIntegral.integral_const] at hm
    convert hm using 1
    simp [smul_eq_mul,mul_comm]
  refine ⟨T,⟨hT,hTB⟩,?_⟩
  have he := mean_compact_ftc hTmem hg hK hA hV hD₁
  rw [ha,sub_zero] at he
  rw [he]
  have hm := intervalIntegral.integral_mono_on hT.le
    (f := fun u => (AC 0 / 2) * u) (g := AV) (μ := volume)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((hAV.mono (Icc_subset_Icc le_rfl hTB.le)).intervalIntegrable_of_Icc hT.le) hVb
  have hcalc : 0 < ∫ u in (0 : ℝ)..T, (AC 0 / 2) * u := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    exact mul_pos (half_pos hc) (div_pos (by nlinarith [sq_pos_of_ne_zero hT.ne']) (by norm_num))
  exact hcalc.trans_le hm

end KineticRiesz.Impl.LaneH.SlowUltra
