module
public import KineticRiesz.Pro.PrManyOutputLimits

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {sd : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c s θ : ℝ}

theorem phase_trim_nonneg_bounds (n : ℕ) (hn : 0 < n) (hb : BumpWith q hq c h μ) :
    let κ := massKept μ (trimScale n)
    0 ≤ κ ∧ κ ≤ 1 ∧ 1-κ ≤ (2*volume.real (tsupport μ))* (n:ℝ)^(-2 : ℝ) := by
  have hu : 0 < trimScale n := by
    unfold trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn)) 2
  have hμ1 := (mass_bounds hb hu).2.le
  have h0 : 0 ≤ massKept μ (trimScale n) := by
    unfold massKept
    exact integral_nonneg (fun z => (shave_bounds hu (bump_nonneg hb z)).1)
  refine ⟨h0,hμ1,?_⟩
  have h := (mass_bounds hb hu).1
  have he : trimScale n = (n:ℝ)^(-2 : ℝ) := by
    rw [trimScale,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two,inv_pow]
  rw [← he]
  linarith only [h]

theorem untrimmed_norm_bound (hb : BumpWith q hq c h μ)
    {R : ℝ} (hR : ∀ z : Phase d, μ z ≠ 0 → ‖z‖ ≤ R) :
    ∀ᵐ z ∂prodLaw μ n, ∀ i, ‖z i‖ ≤ R := by
  let ν := densMeas μ
  have hν : IsProbabilityMeasure ν := restore_densMeas_isProb
    ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have h : ∀ᵐ z ∂ν, ‖z‖ ≤ R := by
    unfold ν densMeas
    rw [ae_withDensity_iff (bump_contDiff hb (n := 0)).continuous.measurable.ennreal_ofReal]
    exact ae_of_all _ fun z hz => hR z (fun he => hz (he ▸ ENNReal.ofReal_zero))
  refine ae_all_iff.mpr fun i => ?_
  have hmap : (prodLaw μ n).map (fun Z : Config d n => Z i) = ν := by
    rw [prodLaw]; exact (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  exact ae_of_ae_map (p := fun z : Phase d => ‖z‖ ≤ R)
    (measurable_pi_apply i).aemeasurable (by rw [hmap]; exact h)

theorem separated_radius_by_product (hd : 1 ≤ d) (e : Fin N ≃ Vertex sd)
    (hb : BumpWith q hq c h μ) {R : ℝ} (hR : ∀ z : Phase d, μ z ≠ 0 → ‖z‖ ≤ R)
    {f : Config d N → ℝ} (hf : GoodNoise e (jitScale n θ) f)
    {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ((prodLaw μ n).prod (configMeas f))
      ((labelled hq e ∘ latent e) ⁻¹' sepBad r) ≤ a := by
  let P := prodLaw μ n
  let ν := configMeas f
  let F := labelled hq e ∘ latent e
  have hν : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hP : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  have hF : Measurable F := (labelled_measurable hq e).comp (latent_meas e)
  have hν1 : IsProbabilityMeasure ν := hf.2.2.2.1
  have hL : IsProbabilityMeasure ((P.prod ν).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have he : (P.prod ν).map F = (rawExperiment e P f).map (labelled hq e) := by
    rw [rawExperiment,Measure.map_map (g := labelled hq e) (f := latent e)
      (labelled_measurable hq e) (latent_meas e)]
  have hn : ∀ᵐ z ∂(P.prod ν).map F, NoCollision z := by
    rw [he]
    apply (ae_map_iff (labelled_measurable hq e).aemeasurable (KineticRiesz.LaneG.isOpen_noCollision d N).measurableSet).2
    filter_upwards [experiment_injective hd e hf (untrimmed_norm_bound hb hR)] with ξ hξ
    intro i j hij hsame
    exact hij (e.injective (hξ hsame))
  obtain ⟨r,hr,hra⟩ := exists_sep_radius hn ha
  exact ⟨r,hr,by simpa only [Measure.map_apply hF (sepBad_measurable r)] using hra⟩

theorem untrimmed_bad_le (v : ProcedureRow hq μ θ N sd)
    (hb : BumpWith q hq c h μ) (hn : 0 < n)
    (hκ : 0 < massKept μ (trimScale n))
    {a b : ℝ≥0∞}
    (hs : ((prodLaw μ n).prod (configMeas v.f)) ((labelled hq v.e ∘ latent v.e) ⁻¹' sepBad v.sep) ≤ a)
    (he : ((prodLaw (trimmed μ (trimScale n)) n).prod (configMeas v.f))
      {w | 1 < |(particleEnergy s (labelled hq v.e (latent v.e w))-vlasovEnergy s μ)*v.scale|} ≤ b) :
    ((prodLaw μ n).prod (configMeas v.f)) (v.bad s) ≤
      a+b+ENNReal.ofReal ((2*volume.real (tsupport μ))* (n:ℝ)^(-1 : ℝ)) := by
  let u := trimScale n
  let κ := massKept μ u
  let P := prodLaw μ n
  let Qt := prodLaw (trimmed μ u) n
  let ν := configMeas v.f
  let F := labelled hq v.e ∘ latent v.e
  let Be := {w | 1 < |(particleEnergy s (F w)-vlasovEnergy s μ)*v.scale|}
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hu : 0 < u := by
    unfold u trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn)) 2
  have ht : IsProbabilityMeasure (densMeas (trimmed μ u)) :=
    restore_densMeas_isProb (trimmed_spec hb hu hκ).1
  have hP : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  have hQt : IsProbabilityMeasure Qt := by unfold Qt prodLaw; infer_instance
  have hν : IsProbabilityMeasure ν := v.noise.2.2.2.1
  obtain ⟨hk0,hk1,hloss⟩ := phase_trim_nonneg_bounds n hn hb
  have hbE : MeasurableSet Be :=
    measurableSet_lt measurable_const
      (((((KineticRiesz.Impl.LaneG.Failure.measurable_particleEnergy s).comp
        ((labelled_measurable hq v.e).comp (latent_meas v.e))).sub measurable_const).mul_const
        v.scale).abs)
  have hle : ENNReal.ofReal (κ^n) • Qt.prod ν ≤ P.prod ν := by
    rw [←Measure.prod_smul_left,ENNReal.ofReal_pow hk0,←thinSelected_normalized hb hu hκ]
    exact Measure.prod_mono (thinReps_le hb hu P) le_rfl
  have hd : 1-κ^n ≤ (2*volume.real (tsupport μ))*(n:ℝ)^(-1:ℝ) := by
    have hp := one_sub_prod_le_sum (Finset.univ : Finset (Fin n)) (fun _ => κ)
      (fun _ => hk0) (fun _ => hk1)
    rw [Finset.prod_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
    refine hp.trans ((mul_le_mul_of_nonneg_left hloss (by positivity : 0 ≤ (n:ℝ))).trans_eq ?_)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [mul_left_comm]
    congr 1
    rw [show (-1:ℝ) = 1 + -2 by norm_num, Real.rpow_add hn', Real.rpow_one]
  change (P.prod ν) (F ⁻¹' sepBad v.sep ∪ Be) ≤ _
  exact (measure_union_le _ _).trans
    ((add_le_add hs (untrimmed_event_le (P.prod ν) (Qt.prod ν)
      (pow_nonneg hk0 _) (pow_le_one₀ hk0 hk1) hle hbE)).trans
      ((add_le_add le_rfl (add_le_add he (ENNReal.ofReal_le_ofReal hd))).trans_eq (by ac_rfl)))

end KineticRiesz.Pro.PrMany
