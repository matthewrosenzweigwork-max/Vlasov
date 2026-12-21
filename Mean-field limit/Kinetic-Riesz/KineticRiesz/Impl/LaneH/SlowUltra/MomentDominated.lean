module
public import KineticRiesz.Impl.LaneH.SlowUltra.MomentFTC
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz
variable {d : ℕ}

theorem mean_dominated_continuous {B : ℝ} {g b : Phase d → ℝ}
    (hg : Continuous g) (hb : Integrable b)
    {A : ℝ → Phase d → ℝ} (hA : Continuous (Function.uncurry A))
    (hAb : ∀ t ∈ Icc (0:ℝ) B, ∀ z, ‖A t z*g z‖ ≤ b z) :
    ContinuousOn (fun t => ∫ z, A t z * g z) (Icc 0 B) := by
  apply continuousOn_of_dominated (F := fun t z => A t z * g z) (bound := b)
  · intro t _
    exact ((hA.comp (continuous_const.prodMk continuous_id)).mul hg).aestronglyMeasurable
  · exact fun t ht => ae_of_all _ (hAb t ht)
  · exact hb
  · exact ae_of_all _ fun z => ((hA.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousOn

theorem mean_dominated_ftc {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) B) {g b : Phase d → ℝ}
    (hg : Continuous g) (hb : Integrable b) (hbm : Measurable b)
    {A V : ℝ → Phase d → ℝ} (hA : Continuous (Function.uncurry A))
    (hV : Continuous (Function.uncurry V))
    (hAb : ∀ t ∈ Icc (0:ℝ) B, ∀ z, ‖A t z*g z‖ ≤ b z)
    (hVb : ∀ t ∈ Icc (0:ℝ) B, ∀ z, ‖V t z*g z‖ ≤ b z)
    (hDer : ∀ z u, u ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun x => A x z) (V u z) (Ioi u) u) :
    (∫ z, A t z * g z) - (∫ z, A 0 z * g z) = ∫ u in (0 : ℝ)..t, ∫ z, V u z * g z := by
  have hFit (u : ℝ) (hu : u ∈ Icc (0:ℝ) B) : Integrable (fun z => A u z*g z) :=
    hb.mono' ((hA.comp (continuous_const.prodMk continuous_id)).mul hg).aestronglyMeasurable
      (ae_of_all _ (hAb u hu))
  let D : ℝ → Phase d → ℝ := fun u z => V u z * g z
  have hDc : Continuous (Function.uncurry D) := hV.mul (hg.comp continuous_snd)
  have hInt : Integrable (Function.uncurry D) ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
    have hbd : Integrable (fun x : ℝ × Phase d => (1 : ℝ)*b x.2)
        ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hb
    refine hbd.mono' hDc.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hDc.norm.measurable (show Measurable (fun x : ℝ × Phase d => (1:ℝ)*b x.2) from measurable_const.mul (hbm.comp measurable_snd)))]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ae_of_all _ fun z => by simpa [D] using hVb u ⟨hu.1.le,hu.2.trans ht.2⟩ z
  have hFTC (z : Phase d) : A t z * g z - A 0 z * g z = ∫ u in (0 : ℝ)..t, D u z := by
    have hAc := hA.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
    have hVc := hDc.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hAc.mul continuous_const).continuousOn ?_ (hVc.intervalIntegrable _ _)).symm
    intro u hu
    exact (hDer z u ⟨hu.1,hu.2.trans_le ht.2⟩).mul_const (g z)
  rw [← integral_sub (hFit t ht) (hFit 0 ⟨le_rfl,ht.1.trans ht.2⟩)]
  simp_rw [hFTC,intervalIntegral.integral_of_le ht.1]
  exact integral_integral_swap (f := fun z u => D u z) hInt.swap

/-- Positivity of the initial second moment derivative under a common integrable
envelope, so no compact-support hypothesis on the initial density is introduced. -/
theorem mean_dominated_positive {B : ℝ} (hB : 0 < B) {g : Phase d → ℝ}
    (hg : Continuous g) {b : Phase d → ℝ} (hb : Integrable b) (hbm : Measurable b)
    {A V C : ℝ → Phase d → ℝ}
    (hA : Continuous (Function.uncurry A)) (hV : Continuous (Function.uncurry V))
    (hC : Continuous (Function.uncurry C))
    (hAb : ∀ t ∈ Icc (0:ℝ) B, ∀ z, ‖A t z*g z‖ ≤ b z)
    (hVb : ∀ t ∈ Icc (0:ℝ) B, ∀ z, ‖V t z*g z‖ ≤ b z)
    (hCb : ∀ t ∈ Icc (0:ℝ) B, ∀ z, ‖C t z*g z‖ ≤ b z)
    (hD₁ : ∀ z u, u ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun x => A x z) (V u z) (Ioi u) u)
    (hD₂ : ∀ z u, u ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun x => V x z) (C u z) (Ioi u) u)
    (ha : ∫ z, A 0 z * g z = 0) (hv : ∫ z, V 0 z * g z = 0)
    (hc : 0 < ∫ z, C 0 z * g z) :
    ∃ T ∈ Ioo (0 : ℝ) B, 0 < ∫ z, A T z * g z := by
  let AC : ℝ → ℝ := fun t => ∫ z, C t z * g z
  let AV : ℝ → ℝ := fun t => ∫ z, V t z * g z
  have hAC : ContinuousOn AC (Icc (0 : ℝ) B) := mean_dominated_continuous hg hb hC hCb
  have hAV : ContinuousOn AV (Icc (0 : ℝ) B) := mean_dominated_continuous hg hb hV hVb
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
  have hVlower : ∀ u ∈ Icc (0 : ℝ) T, (AC 0 / 2) * u ≤ AV u := by
    intro u hu
    have huB : u ∈ Icc (0 : ℝ) B := ⟨hu.1,hu.2.trans hTB.le⟩
    have he := mean_dominated_ftc huB hg hb hbm hV hC hVb hCb hD₂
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
  have he := mean_dominated_ftc hTmem hg hb hbm hA hV hAb hVb hD₁
  rw [ha,sub_zero] at he
  rw [he]
  have hm := intervalIntegral.integral_mono_on hT.le
    (f := fun u => (AC 0 / 2) * u) (g := AV) (μ := volume)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((hAV.mono (Icc_subset_Icc le_rfl hTB.le)).intervalIntegrable_of_Icc hT.le) hVlower
  have hcalc : 0 < ∫ u in (0 : ℝ)..T, (AC 0 / 2) * u := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    exact mul_pos (half_pos hc) (div_pos (by nlinarith [sq_pos_of_ne_zero hT.ne']) (by norm_num))
  exact hcalc.trans_le hm


end KineticRiesz.Impl.LaneH.SlowUltra
