module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveBranch
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyMeasurableKernel

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d N : ℕ}

theorem compact_log_average_le {g : Phase d → ℝ} (hg : IsProbDensity g)
    (hgc : Continuous g) (hK : HasCompactSupport g) {B : ℝ} (_hB : 0 < B) (hgB : ∀ z, g z ≤ B) :
    (∫ z, Real.log (g z) ∂densMeas g) ≤ Real.log B := by
  have hP : IsProbabilityMeasure (densMeas g) := LaneE.densMeas_isProbabilityMeasure hg
  have hZ : ∀ᵐ z ∂densMeas g, 0 < g z := by
    rw [densMeas,ae_withDensity_iff hgc.measurable.ennreal_ofReal]
    exact ae_of_all _ (fun z hz => ENNReal.ofReal_pos.mp (bot_lt_iff_ne_bot.2 hz))
  have h := integral_mono_ae (compact_densMeas_log_integrable hgc hK hg.1)
    (integrable_const (Real.log B)) (hZ.mono fun z hz => Real.log_le_log hz (hgB z))
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem compact_first_position_moment_le {g : Phase d → ℝ} (hg : IsProbDensity g)
    (hgc : Continuous g) {R : ℝ} (hR : 0 ≤ R)
    (hK : tsupport g ⊆ Metric.closedBall 0 R) :
    Integrable (fun z : Phase d => ‖z.1‖^2) (densMeas g) ∧
    (∫ z, ‖z.1‖^2 ∂densMeas g) ≤ R^2 := by
  have hP : IsProbabilityMeasure (densMeas g) := LaneE.densMeas_isProbabilityMeasure hg
  have hGK : HasCompactSupport g :=
    (isCompact_closedBall (0 : Phase d) R).of_isClosed_subset (isClosed_tsupport _) hK
  have hi : Integrable (fun z : Phase d => ‖z.1‖^2) (densMeas g) :=
    compact_densMeas_integrable hgc hGK hg.1 (measurable_fst.norm.pow_const _)
      (hgc.mul (continuous_norm.comp continuous_fst |>.pow _))
  have hV : ∀ᵐ z ∂densMeas g, z ∈ Metric.closedBall 0 R := by
    rw [densMeas,ae_withDensity_iff hgc.measurable.ennreal_ofReal]
    exact ae_of_all _ (fun z hz => hK (subset_tsupport _ (fun h => hz (by simp [h]))))
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi (integrable_const (R^2)) (hV.mono fun z hz => by
    have hb := (norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz)
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (add_nonneg hR (norm_nonneg z.1))])
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem log_absolute_mean_le_growth {f : Phase d → ℝ} (P : Measure (Phase d)) [IsProbabilityMeasure P]
    {C : ℝ} (hC : 0 ≤ C) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    (hFlog : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖)) (hP : Integrable (fun z : Phase d => ‖z‖^2) P) :
    |(∫ z, Real.log (f z) ∂P)| ≤ C*(2+∫ z, ‖z‖^2 ∂P) := by
  have hI := linearGrowth_integrable P hC (hfc.log (fun z => (hfp z).ne')) hFlog hP
  refine abs_integral_le_integral_abs.trans ?_
  have hD : Integrable (fun z : Phase d => C*(2+‖z‖^2)) P := ((integrable_const (2:ℝ)).add hP).const_mul C
  have h := integral_mono hI.abs hD (fun z =>
    (hFlog z).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖-1)]) hC))
  rw [integral_const_mul,integral_add (integrable_const _) hP,integral_const,probReal_univ,one_smul] at h
  exact h

theorem positive_specificEntropy_bound (hd : 2 ≤ d) {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g f : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    {B R V T C : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (_hV : 0 ≤ V) (_hT : 0 ≤ T) (hC : 0 ≤ C)
    (hgB : ∀ z, g z ≤ B) (hgR : tsupport g ⊆ Metric.closedBall 0 R)
    (hgE : VlasovEnergyFinite s g) (hgV : vlasovEnergy s g ≤ V) (ht : |t| ≤ T)
    (hfL : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖)) :
    (N:ℝ≥0∞)⁻¹ * klDiv ((prodLaw g N).map (endFlow d N s t)) (prodLaw f N) ≤
      ENNReal.ofReal (Real.log B+C*(2+2*R^2+(4*T^2+2)*V)) := by
  by_cases hN : 0 < N
  · let i : Fin N := ⟨0,hN⟩
    let Q := ((prodLaw g N).map (endFlow d N s t)).map (Function.eval i)
    have hG : IsProbabilityMeasure (prodLaw g N) := LaneE.prodLaw_isProbabilityMeasure hg N
    have hY : Measurable (endFlow d N s t) := endFlow_measurable (Or.inl ⟨hs,hsd⟩) t
    have hYp : IsProbabilityMeasure ((prodLaw g N).map (endFlow d N s t)) := inferInstance
    have hQ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (((prodLaw g N).map (endFlow d N s t)).map (Function.eval i)))
    have hK : HasCompactSupport g :=
      (isCompact_closedBall (0:Phase d) R).of_isClosed_subset (isClosed_tsupport _) hgR
    have hE := endpoint_product_entropy (t:=t) hs hsd hg hgc.measurable hf hfc.measurable hfp i
      (compact_densMeas_log_integrable hgc hK hg.1)
      (fun j => log_firstEndpoint_integrable hd hs hsd hg hgc hK hgE hfc hfp hC hfL j)
    obtain ⟨hI,hIR⟩ := compact_first_position_moment_le hg hgc hR hgR
    have he := exact_endpoint_second_moment hd hs hsd (abs_nonneg t) (mem_endFlow_window t) hg hgc.measurable hgE hI i
    rw [← funext (endFlow_eq_exactFlowAt hs.le (abs_nonneg t) (mem_endFlow_window t) (d:=d) (N:=N))] at he
    obtain ⟨hQ2,hQ2b⟩ := he
    have hL := log_absolute_mean_le_growth Q hC hfc hfp hfL hQ2
    have hLc := (neg_le_abs _).trans hL
    have hNV : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hE,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← mul_assoc,
      ENNReal.inv_mul_cancel hNV (ENNReal.natCast_ne_top _),one_mul]
    apply ENNReal.ofReal_le_ofReal
    have he' := compact_log_average_le hg hgc hK hB hgB
    have htv : t^2 ≤ T^2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hEn : 0 ≤ vlasovEnergy s g := positive_vlasovEnergy_nonneg hs g
    have hx : (4*t^2+2)*vlasovEnergy s g ≤ (4*T^2+2)*V :=
      mul_le_mul (by linarith) hgV hEn (by positivity)
    have hQB : (∫ z, ‖z‖^2 ∂Q) ≤ 2*R^2+(4*T^2+2)*V :=
      hQ2b.trans (by linarith)
    calc
      _ ≤ Real.log B + C*(2+(∫ z, ‖z‖^2 ∂Q)) := by linarith
      _ ≤ _ := by
        have hb : 2+(∫ z, ‖z‖^2 ∂Q) ≤ 2+2*R^2+(4*T^2+2)*V := by linarith
        exact add_le_add_right (mul_le_mul_of_nonneg_left hb hC) (Real.log B)
  · have hn : N = 0 := Nat.eq_zero_of_not_pos hN
    subst N
    have hQ := LaneE.prodLaw_isProbabilityMeasure hf 0
    have hPhi : endFlow d 0 s t = id := funext fun _ => Subsingleton.elim _ _
    have hProd : prodLaw g 0 = prodLaw f 0 := by
      unfold prodLaw
      exact congrArg Measure.pi (funext fun i : Fin 0 => Fin.elim0 i)
    rw [hPhi,Measure.map_id,hProd,klDiv_self,mul_zero]
    exact bot_le

end KineticRiesz.Impl.LaneH.SlowUltra
