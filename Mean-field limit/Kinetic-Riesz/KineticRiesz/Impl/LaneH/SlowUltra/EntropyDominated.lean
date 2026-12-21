module
public import KineticRiesz.Impl.LaneH.SlowUltra.Conditioning
public import KineticRiesz.Impl.LaneH.SlowUltra.RestoreCompact
public import KineticRiesz.LaneG.FailureSmoothKL
public import KineticRiesz.Impl.LaneG.FailEntGoodMarg

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

theorem llr_three_measures {P Q R : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (hPQ : P ≪ Q) (hQR : Q ≪ R) :
    llr P R =ᵐ[P] llr P Q + llr Q R := by
  have hPR := hPQ.trans hQR
  filter_upwards [hPR.ae_le (Measure.rnDeriv_mul_rnDeriv hPQ (κ := R)),
    Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_pos hQR),
    hPQ.ae_le (Measure.rnDeriv_lt_top P Q), hPR.ae_le (Measure.rnDeriv_lt_top Q R)] with x he hx hx' h1 h2
  rw [llr,← he,Pi.mul_apply,ENNReal.toReal_mul,Real.log_mul
    (ENNReal.toReal_pos hx.ne' h1.ne).ne' (ENNReal.toReal_pos hx'.ne' h2.ne).ne']
  rfl

/-- Multiplicative domination tending to one implies upper semicontinuity of
finite relative entropy, including for every fixed marginal of a conditioned law. -/
theorem klDiv_upper_of_domination_tendsto {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R : ℕ → Measure X} [∀ n, IsProbabilityMeasure (R n)]
    (hKL : klDiv P Q ≠ ∞) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hDom : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ 1 ∧ ENNReal.ofReal (a n) • R n ≤ P) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, klDiv (R n) Q ≤ klDiv P Q + ENNReal.ofReal δ := by
  obtain ⟨hPQ,hℓ⟩ := klDiv_ne_top_iff.1 hKL
  let ℓ := llr P Q
  intro δ hδ
  obtain ⟨θ, hθ, hClose⟩ := exists_L1_close_integral_mul_le P (ψ := fun x => |ℓ x|)
    (fun _ => abs_nonneg _) (measurable_llr P Q).abs hℓ.abs (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 < δ/2 by positivity)
  have hA : ∀ᶠ n in atTop, 1/2 ≤ a n := (ha.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ) < 1))).mono fun _ h => h.le
  have hV : Tendsto (fun n => 2*(1-a n)/a n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub ha).const_mul 2
    change Tendsto ((fun n => 2 * (1 - a n)) / a) atTop (𝓝 0)
    simpa only [sub_self,mul_zero,zero_div] using h.div ha (by norm_num : (1:ℝ) ≠ 0)
  have hLog : Tendsto (fun n => Real.log (a n)⁻¹) atTop (𝓝 0) := by
    have h' : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 (1:ℝ)) := by simpa using ha.inv₀ one_ne_zero
    change Tendsto (Real.log ∘ fun n => (a n)⁻¹) atTop (𝓝 0)
    simpa only [Real.log_one] using (Real.continuousAt_log (x := (1:ℝ)) one_ne_zero).tendsto.comp h'
  filter_upwards [hDom,hA,hV.eventually (eventually_lt_nhds hθ),
    hLog.eventually (eventually_lt_nhds (show 0 < δ/2 by positivity))] with n ⟨hn,hn1,hd⟩ hn2 hVn hLn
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
  have hRP : R n ≪ P := fun U hU => by
    apply le_antisymm (le_trans (hd' U) ?_) bot_le
    rw [Measure.smul_apply,smul_eq_mul,hU,mul_zero]
    exact le_rfl
  have hRQ := hRP.trans hPQ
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
  have hRKL := klDiv_le_of_smul_le hn hd
  have hLri := (klDiv_ne_top_iff.1 (hRKL.trans_lt ENNReal.ofReal_lt_top).ne).2
  have hLsum : Integrable (llr (R n) Q) (R n) :=
    (hLri.add hLi).congr (llr_three_measures hRP hPQ).symm
  have h1 : (∫ x, llr (R n) P x ∂R n) ≤ Real.log c := by
    have hn0 : 0 ≤ ∫ x, llr (R n) P x ∂R n := by
      simpa [measureReal_def] using integral_llr_add_sub_measure_univ_nonneg hRP hLri
    have hnK : klDiv (R n) P = ENNReal.ofReal (∫ x, llr (R n) P x ∂R n) := by
      rw [klDiv_of_ac_of_integrable hRP hLri]; simp [measureReal_def]
    rw [hnK,ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg ((one_le_inv₀ hn).2 hn1))] at hRKL
    exact hRKL
  have h2 : (∫ x, ℓ x ∂R n) ≤ (∫ x, ℓ x ∂P) + δ/2 := by
    rw [heq]
    have hwI := hℓ.bdd_mul (c := (2:ℝ)) hwm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hw2 x).1]; exact (hw2 x).2)
    have hvm : Measurable v := (hwm.sub measurable_const).abs
    have hvI := hℓ.abs.bdd_mul (c := (2:ℝ)) hvm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hv2 x).1]; exact (hv2 x).2)
    have hh := integral_mono (hwI.sub hℓ) hvI (fun x => by
      change w x * ℓ x - ℓ x ≤ |w x-1| * |ℓ x|
      rw [← abs_mul]
      convert le_abs_self ((w x-1)*ℓ x) using 1; ring)
    change (∫ x, w x * ℓ x - ℓ x ∂P) ≤ (∫ x, v x * |ℓ x| ∂P) at hh
    rw [integral_sub hwI hℓ] at hh
    linarith
  have hKP : klDiv P Q = ENNReal.ofReal (∫ x, ℓ x ∂P) := by rw [klDiv_of_ac_of_integrable hPQ hℓ]; simp [measureReal_def,ℓ]
  have hKP0 : 0 ≤ ∫ x, ℓ x ∂P := by
    simpa [measureReal_def,ℓ] using integral_llr_add_sub_measure_univ_nonneg hPQ hℓ
  rw [klDiv_of_ac_of_integrable hRQ hLsum,integral_congr_ae (llr_three_measures hRP hPQ)]
  simp only [Pi.add_apply]
  rw [integral_add hLri hLi,hKP,← ENNReal.ofReal_add hKP0 hδ.le]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (by dsimp [c] at h1; linarith)

end KineticRiesz.Impl.LaneH.SlowUltra
