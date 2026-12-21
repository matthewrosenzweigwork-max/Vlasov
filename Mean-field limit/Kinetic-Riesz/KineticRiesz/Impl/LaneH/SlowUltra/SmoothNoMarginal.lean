module
public import KineticRiesz.LaneG.FailureSmoothKL
public import KineticRiesz.Impl.LaneH.SlowUltra.MixProduct

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneF InformationTheory
open scoped ENNReal ContDiff
variable {d N : ℕ} {ι : Type*} [Fintype ι]

theorem densLaw_smDens_univ_ac {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}
    (hfP : IsProbDensity f) (hfm : Measurable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1) {μ : Measure (Config d N)} [IsProbabilityMeasure μ]
    (hAC : μ ≪ prodLaw f N) :
    densLaw (smDens f ψ μ) univ = 1 := by
  have hTm : ∀ j, Measurable (smT f ψ j) := fun j => measurable_const.mul (hfm.mul (hψm j))
  have hTi : ∀ j, Integrable (smT f ψ j) := fun j =>
    (integrable_f_mul_psi hfm hfP.2.1 hψm hψ0 hψ1 j).const_mul _
  rw [show (univ : Set (Config d N)) = univ.pi (fun _ => univ) from (Set.pi_univ univ).symm,
    densLaw_smDens_box μ hfP.1 hψ0 hTm hTi _ fun _ => MeasurableSet.univ,
    sum_smWt_mul_prod hψm hψ0 hψ1 μ (fun _ j => ∫ z in univ, smT f ψ j z)]
  have hall : ∀ᵐ Z ∂μ, ∀ i, ∑ j, (∫ z in univ, smT f ψ j z) * ψ j (Z i) = 1 := by
    rw [ae_all_iff]
    intro i
    have h0 := ae_sum_psi_eq_one hfm hfP.1 hfP.2.1 hψm hψ0 hψ1 hψK
    rw [← prodLaw_eval N i hfP] at h0
    filter_upwards [hAC.ae_le (ae_of_ae_map (measurable_pi_apply i).aemeasurable h0)] with Z hZ
    simpa using hZ
  rw [integral_congr_ae (hall.mono fun Z hZ => Finset.prod_eq_one fun i _ => hZ i)]
  simp


theorem isCcProbDensity_smDens_ac {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}
    (hf : IsCcProbDensity f)
    (hψs : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z)
    (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1)
    {μ : Measure (Config d N)} [IsProbabilityMeasure μ]
    (hAC : μ ≪ prodLaw f N) :
    IsCcProbDensity (smDens f ψ μ) := by
  obtain ⟨hfs, hfc, hf0, hf1⟩ := hf
  have hfm : Measurable f := hfs.continuous.measurable
  have hfi : Integrable f := hfs.continuous.integrable_of_hasCompactSupport hfc
  have hψm : ∀ j, Measurable (ψ j) := fun j => (hψs j).continuous.measurable
  have hq := contDiff_smDens μ hfs hψs
  have hqc := hasCompactSupport_smDens (ψ := ψ) μ hfc
  refine ⟨hq, hqc, smDens_nonneg μ hf0 hψ0, ?_⟩
  have hU := densLaw_smDens_univ_ac ⟨hf0,hfi,hf1⟩ hfm hψm hψ0 hψ1 hψK hAC
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hU
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun Z =>
    smDens_nonneg μ hf0 hψ0 Z) hq.continuous.aestronglyMeasurable]
  rw [hU, ENNReal.toReal_one]


theorem exists_smoothed_law_ac {f : Phase d → ℝ} (hf : IsCcProbDensity f) {g : Config d N → ℝ} (hgm : Measurable g)
    {C : ℝ} (hb : ∀ Z, g Z ∈ Icc 0 C)
    (hμ : IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hsym : IsSymmetric ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    {L : ℕ} (φ : Fin L → Config d N → ℝ) (hφ0 : ∀ l Z, 0 ≤ φ l Z) (hφm : ∀ l, Measurable (φ l))
    (hφi : ∀ l, Integrable (φ l) (prodLaw f N)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : Config d N → ℝ) (h : Config d N → ℝ),
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      densLaw q = (prodLaw f N).withDensity (fun Z => ENNReal.ofReal (h Z)) ∧
      Measurable h ∧ (∀ Z, h Z ∈ Icc 0 C) ∧ ∫ Z, |h Z - g Z| ∂(prodLaw f N) ≤ δ ∧
      (∀ l, ∫ Z, h Z * φ l Z ∂(prodLaw f N) ≤ ∫ Z, g Z * φ l Z ∂(prodLaw f N) + δ ∧
        ∫ Z, g Z * φ l Z ∂(prodLaw f N) ≤ ∫ Z, h Z * φ l Z ∂(prodLaw f N) + δ) ∧
      (∀ k n (e : k + n = N),
        klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) ≤
          klDiv (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) + ENNReal.ofReal δ ∧
        klDiv (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) ≤ klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) + ENNReal.ofReal δ) ∧
      klDiv (densLaw q) (prodLaw f N) ≤
        klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) (prodLaw f N) +
          ENNReal.ofReal δ ∧
      klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) (prodLaw f N) ≤
        klDiv (densLaw q) (prodLaw f N) + ENNReal.ofReal δ := by
  have hfP : IsProbDensity f := ⟨hf.2.2.1, hf.1.continuous.integrable_of_hasCompactSupport hf.2.1,
    hf.2.2.2⟩
  have hfm : Measurable f := hf.1.continuous.measurable
  have := restore_densMeas_isProb hfP
  have hP : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hC : 0 ≤ C := ((hb 0).1.trans (hb 0).2)
  -- tolerances
  have hT := fun l => exists_L1_close_integral_mul_le (prodLaw f N) (hφ0 l) (hφm l) (hφi l) hC hδ
  choose θT hθT hT' using hT
  obtain ⟨θ₁, hθ₁, hθ₁le⟩ := exists_pos_le_fin θT hθT
  obtain ⟨θ₂, hθ₂, hKL⟩ := exists_kl_close C hδ
  set θ := min (min θ₁ θ₂) δ with hθdef
  have hθ : 0 < θ := lt_min (lt_min hθ₁ hθ₂) hδ
  obtain ⟨ε, hε, hS⟩ := exists_scale_smOp_close hf (N := N)
    ((integrable_const C).mono hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb Z).1, abs_of_nonneg hC]
      exact (hb Z).2)) hθ
  obtain ⟨t, ψ, hψs, hψ0, hψK, hψ1, hψsupp⟩ := exists_smallPartition hf.2.1 hε
  have hψm : ∀ j, Measurable (ψ j) := fun j => (hψs j).continuous.measurable
  have hψK' : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1 := fun z hz => hψK z (subset_tsupport f hz)
  have hψx : ∀ j z, ψ j z ≠ 0 → dist z (j : Phase d) < ε := fun j z hz =>
    Metric.mem_ball.1 (hψsupp j (subset_tsupport _ hz))
  have hSg := hS ψ (fun j => (j : Phase d)) hψm hψ0 hψ1 hψK' hψx
  set μ := (prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z) with hμdef
  set q := smDens f ψ μ
  set h : Config d N → ℝ := fun Z => min (smOp f ψ (prodLaw f N) g Z) C with hhdef
  have hS0 := smOp_nonneg (prodLaw f N) hf.2.2.1 hψ0 (fun Z => (hb Z).1)
  have hhm : Measurable h := (measurable_smOp _ hψm g).min measurable_const
  have hhb : ∀ Z, h Z ∈ Icc 0 C := fun Z => ⟨le_min (hS0 Z) hC, min_le_right _ _⟩
  have hae := ae_smOp_le hfP hfm hψm hψ0 hψ1 hψK' hgm hb (N := N)
  have hlaw : densLaw q = (prodLaw f N).withDensity (fun Z => ENNReal.ofReal (h Z)) := by
    rw [densLaw_smDens_withDensity hfP hfm hψm hψ0 hgm fun Z => (hb Z).1]
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with Z hZ
    simp only [h, min_eq_left hZ]
  have hd : ∫ Z, |h Z - g Z| ∂(prodLaw f N) ≤ θ := by
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun Z => abs_nonneg _)
      ?_ (Filter.Eventually.of_forall fun Z => ?_)) hSg
    · exact ((integrable_smOp (f := f) (P := prodLaw f N) hψm hψ0 hψ1 g).sub
        ((integrable_const C).mono hgm.aestronglyMeasurable (Filter.Eventually.of_forall
          fun Z => by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb Z).1, abs_of_nonneg hC]
            exact (hb Z).2))).abs
    · obtain ⟨b0, b1⟩ := hb Z
      simp only [h]
      rcases le_total (smOp f ψ (prodLaw f N) g Z) C with hc | hc
      · rw [min_eq_left hc]
      · rw [min_eq_right hc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  have hθle1 : θ ≤ θ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hθle2 : θ ≤ θ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hθle3 : θ ≤ δ := min_le_right _ _
  have hd' : ∫ Z, |g Z - h Z| ∂(prodLaw f N) ≤ θ := by
    simpa only [abs_sub_comm] using hd
  have hq := isCcProbDensity_smDens_ac hf hψs hψ0 hψ1 hψK'
    (withDensity_absolutelyContinuous (prodLaw f N) (fun Z => ENNReal.ofReal (g Z)))
  refine ⟨q, h, hq, isSymmetric_smDens hfm hψm hsym, hlaw, hhm, hhb,
    hd.trans hθle3, fun l => ⟨hT' l h g hhm hgm hhb hb (hd.trans (hθle1.trans (hθ₁le l))),
      hT' l g h hgm hhm hb hhb (hd'.trans (hθle1.trans (hθ₁le l)))⟩, fun k n e => ?_,
    ?_, ?_⟩
  · subst e
    rw [hlaw, marg_withDensity hfP hhm hhb, marg_withDensity hfP hgm hb]
    have hmd := integral_abs_mdens_sub_le (k := k) (n := n) hfP hhm hgm hhb hb
    have hmd' := integral_abs_mdens_sub_le (k := k) (n := n) hfP hgm hhm hb hhb
    have hP' : IsProbabilityMeasure (prodLaw f k) := by unfold prodLaw; infer_instance
    exact ⟨hKL (prodLaw f k) _ _ (measurable_mdens hhm hfP) (measurable_mdens hgm hfP)
        (mdens_mem_Icc hfP hhb) (mdens_mem_Icc hfP hb) ((hmd.trans hd).trans hθle2),
      hKL (prodLaw f k) _ _ (measurable_mdens hgm hfP) (measurable_mdens hhm hfP)
        (mdens_mem_Icc hfP hb) (mdens_mem_Icc hfP hhb) ((hmd'.trans hd').trans hθle2)⟩
  · rw [hlaw]
    exact hKL (prodLaw f N) h g hhm hgm hhb hb (hd.trans hθle2)
  · rw [hlaw]
    exact hKL (prodLaw f N) g h hgm hhm hb hhb (hd'.trans hθle2)

end KineticRiesz.Impl.LaneH.SlowUltra
