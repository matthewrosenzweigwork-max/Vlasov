module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyDominated
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

/-- A family of probability measures almost dominated by a fixed probability
has convergent expectations for every integrable test of that fixed law.
For the conditioned clouds the test can be log g even when g vanishes. -/
theorem integral_tendsto_of_domination {P : Measure X} [IsProbabilityMeasure P]
    {R : ℕ → Measure X} [∀ n, IsProbabilityMeasure (R n)]
    {ℓ : X → ℝ} (hℓm : Measurable ℓ) (hℓ : Integrable ℓ P)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hDom : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ 1 ∧ ENNReal.ofReal (a n) • R n ≤ P) :
    Tendsto (fun n => ∫ x, ℓ x ∂R n) atTop (𝓝 (∫ x, ℓ x ∂P)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨θ, hθ, hClose⟩ := exists_L1_close_integral_mul_le P (ψ := fun x => |ℓ x|)
    (fun _ => abs_nonneg _) hℓm.abs hℓ.abs (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 < δ/2 by positivity)
  have hA : ∀ᶠ n in atTop, 1/2 ≤ a n := (ha.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ) < 1))).mono fun _ h => h.le
  have hV : Tendsto (fun n => 2*(1-a n)/a n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub ha).const_mul 2
    change Tendsto ((fun n => 2 * (1 - a n)) / a) atTop (𝓝 0)
    simpa only [sub_self,mul_zero,zero_div] using h.div ha (by norm_num : (1:ℝ) ≠ 0)
  filter_upwards [hDom,hA,hV.eventually (eventually_lt_nhds hθ)] with n ⟨hn,_hn1,hd⟩ hn2 hVn
  let c := (a n)⁻¹
  have hc : 0 < c := inv_pos.2 hn
  have hc2 : c ≤ 2 := (inv_le_iff_one_le_mul₀ hn).2 (by linarith)
  have hd' : R n ≤ ENNReal.ofReal c • P := by
    intro U
    have h := hd U
    rw [Measure.smul_apply,smul_eq_mul] at h ⊢
    calc
      R n U = ENNReal.ofReal c*(ENNReal.ofReal (a n)*R n U) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul hc.le,inv_mul_cancel₀ hn.ne',ENNReal.ofReal_one,one_mul]
      _ ≤ _ := mul_le_mul_right h _
  obtain ⟨w,hwm,hw,hwR⟩ := withDensity_bounded_shape P (R n)
    ENNReal.ofReal_ne_top (by simp [not_le.mpr hc]) hd'
  have hw2 (x : X) : w x ∈ Icc 0 2 := ⟨(hw x).1, (hw x).2.trans
    (by rwa [ENNReal.toReal_ofReal hc.le])⟩
  have heq (u : X → ℝ) :
      (∫ x, u x ∂(R n)) = ∫ x, w x * u x ∂P := by
    rw [hwR,integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw _).1,smul_eq_mul]
  have hwmean : (∫ x, w x ∂P) = 1 := by
    have h := heq (fun _ => 1)
    simpa using h.symm
  let u := fun x => a n * w x
  have hUi : Integrable u P := ((integrable_const (2:ℝ)).mono' hwm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hw2 x).1]; exact (hw2 x).2)).const_mul _
  have hU1 (x : X) : u x ≤ 1 := by
    dsimp [u]
    have h := (hw x).2
    rw [ENNReal.toReal_ofReal hc.le] at h
    exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (mul_inv_cancel₀ hn.ne')
  have hUi' : (∫ x, u x ∂P) = a n := by unfold u; rw [integral_const_mul,hwmean,mul_one]
  have hwL := parameter_weight_L1 P hUi
    (ae_of_all _ fun x => mul_nonneg hn.le (hw x).1) (ae_of_all _ hU1) (by rwa [hUi'])
  rw [hUi'] at hwL
  have hWU (x : X) : u x / a n = w x := by dsimp [u]; exact mul_div_cancel_left₀ _ hn.ne'
  simp_rw [hWU] at hwL
  let v := fun x => |w x-1|
  have hv2 (x : X) : v x ∈ Icc 0 2 := ⟨abs_nonneg _,by
    apply abs_le.mpr
    have := hw2 x
    exact ⟨by linarith [this.1],by linarith [this.2]⟩⟩
  have hVb : (∫ x, v x * |ℓ x| ∂P) ≤ δ/2 := by
    have h := hClose v (fun _ => 0) (hwm.sub measurable_const).abs measurable_const hv2
      (fun _ => ⟨le_rfl,by norm_num⟩) (by simpa only [v,sub_zero,abs_abs] using (hwL.trans hVn.le))
    simpa only [zero_mul,integral_zero,zero_add] using h
  have hLi : Integrable ℓ (R n) := by
    rw [hwR,integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h := hℓ.bdd_mul (c := (2:ℝ)) hwm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hw2 x).1]; exact (hw2 x).2)
    simpa only [ENNReal.toReal_ofReal (hw _).1,smul_eq_mul] using h
  rw [Real.dist_eq,heq]
  have hwI := hℓ.bdd_mul (c := (2:ℝ)) hwm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hw2 x).1]; exact (hw2 x).2)
  rw [← integral_sub hwI hℓ,← Real.norm_eq_abs]
  have hnrm : (fun x => ‖w x*ℓ x-ℓ x‖) = fun x => v x * |ℓ x| := by
    funext x
    rw [show w x*ℓ x-ℓ x = (w x-1)*ℓ x by ring,Real.norm_eq_abs,abs_mul]
  exact lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans (by rw [hnrm])) (by linarith)

end KineticRiesz.Impl.LaneH.SlowUltra
