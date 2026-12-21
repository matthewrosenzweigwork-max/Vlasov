module
public import KineticRiesz.Impl.LaneH.SlowUltra.Galilean
public import KineticRiesz.Impl.LaneH.SlowUltra.LocalRefCap
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedFirst

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal ContDiff
variable {d N : ℕ}

theorem measurePreserving_shiftConfig (u : Phase d) :
    MeasurePreserving (shiftConfig u : Config d N → Config d N) volume volume :=
  volume_preserving_pi (fun _ : Fin N => measurePreserving_add_right volume u)

theorem map_withDensity_equiv_of_preserving {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} (he : MeasurePreserving e μ μ)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).map e = μ.withDensity (g ∘ e.symm) := by
  ext A hA
  rw [Measure.map_apply e.measurable hA,withDensity_apply _ (hA.preimage e.measurable),withDensity_apply _ hA]
  have hh := setLIntegral_map (μ := μ) hA (hg.comp e.symm.measurable) e.measurable
  rw [he.map_eq] at hh
  simpa only [Function.comp_apply,MeasurableEquiv.symm_apply_apply] using hh.symm

theorem shiftConfig_prodLaw_shape {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    (u : Phase d) :
    (prodLaw f N).map (shiftConfig (-u)) = (volume : Measure (Config d N)).withDensity
      (fun Z => ENNReal.ofReal (prodDensity f (shiftConfig u Z))) := by
  let e : Config d N ≃ᵐ Config d N := MeasurableEquiv.addRight (fun _ => (-u))
  have hm : Measurable (fun Z : Config d N => ENNReal.ofReal (prodDensity f Z)) :=
    (Finset.measurable_prod _ (fun i _ => hfm.comp (measurable_pi_apply i))).ennreal_ofReal
  rw [prodLaw_eq_withDensity hf]
  have hpres : MeasurePreserving e volume volume := measurePreserving_shiftConfig (-u)
  change ((volume : Measure (Config d N)).withDensity
    (fun Z => ENNReal.ofReal (prodDensity f Z))).map e = _
  rw [map_withDensity_equiv_of_preserving hpres hm]
  congr 1
  funext Z
  have he : e.symm Z = shiftConfig u Z := by
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    change Z i = Z i+u+-u
    simp [add_assoc]
  simp only [Function.comp_apply,he]

theorem shiftConfig_ref_restrict_dom {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {K : Set (Phase d)} (hK : MeasurableSet K) (u : Phase d) {C : ℝ} (hC : 1 ≤ C)
    (hF : ∀ z ∈ K, f z ≤ C*f (z+u)) :
    (prodLaw f N).restrict (everyLabel N K) ≤
      ENNReal.ofReal (C^N) • (prodLaw f N).map (shiftConfig (-u)) := by
  let B := everyLabel N K
  have hB : MeasurableSet B := measurable_everyLabel hK N
  apply Measure.le_iff.2
  intro A hA
  rw [Measure.restrict_apply hA,Measure.smul_apply,smul_eq_mul,shiftConfig_prodLaw_shape hf hfm,
    prodLaw_eq_withDensity hf,withDensity_apply _ (hA.inter hB),withDensity_apply _ hA]
  have hm : Measurable (fun Z : Config d N => ENNReal.ofReal (prodDensity f (shiftConfig u Z))) :=
    (Finset.measurable_prod _ (fun i _ => hfm.comp ((measurable_pi_apply i).add measurable_const))).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  calc
    _ ≤ ∫⁻ Z in A∩B, ENNReal.ofReal (C^N) * ENNReal.ofReal (prodDensity f (shiftConfig u Z)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hA.inter hB)] with Z hZ
      rw [← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hC) _)]
      apply ENNReal.ofReal_le_ofReal
      unfold prodDensity
      rw [← show ∏ _ : Fin N, C = C^N from by simp,← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => hf.1 (Z i)) (fun i _ => hF (Z i) (hZ.2 i))
    _ ≤ _ := lintegral_mono_set Set.inter_subset_left

theorem shiftConfig_klDiv_upper {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {K : Set (Phase d)} (hK : MeasurableSet K) (u : Phase d) {C : ℝ} (hC : 1 ≤ C)
    (hF : ∀ z ∈ K, f z ≤ C*f (z+u)) (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hPK : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) :
    klDiv (P.map (shiftConfig u)) (prodLaw f N) ≤
      klDiv P (prodLaw f N) + ENNReal.ofReal ((N:ℝ)*Real.log C) := by
  let Q := prodLaw f N
  have hQ := LaneE.prodLaw_isProbabilityMeasure hf N
  have hS : IsProbabilityMeasure (Q.map (shiftConfig (-u))) :=
    (Measure.isProbabilityMeasure_map_iff (measurePreserving_shiftConfig (-u)).measurable.aemeasurable).2 hQ
  have hDC := klDiv_ref_upper_of_local_domination P Q (Q.map (shiftConfig (-u)))
    (measurable_everyLabel hK N) hPK (one_le_pow₀ hC) (shiftConfig_ref_restrict_dom hf hfm hK u hC hF)
  rw [Real.log_pow] at hDC
  let e : Config d N ≃ᵐ Config d N := MeasurableEquiv.addRight (fun _ => u)
  have he : (Q.map (shiftConfig (-u))).map e = Q := by
    rw [Measure.map_map e.measurable (measurePreserving_shiftConfig (-u)).measurable]
    have hcomp : e ∘ shiftConfig (-u) = id := by
      funext Z i
      change Z i + -u + u = Z i
      simp [add_assoc]
    rw [hcomp,Measure.map_id]
  rw [← klDiv_map_measEquiv e P (Q.map (shiftConfig (-u))),he] at hDC
  exact hDC

theorem sharedShiftLaw_eq_bind (P : Measure (Config d N)) (R : Measure (Phase d))
    [SFinite P] [SFinite R] :
    sharedShiftLaw P R = R.bind (fun u => P.map (shiftConfig u)) := by
  have hm : Measurable (fun p : Phase d × Config d N => shiftConfig p.1 p.2) :=
    measurable_pi_iff.2 (fun i => ((measurable_pi_apply i).comp measurable_snd).add measurable_fst)
  have hif : Measurable (fun u : Phase d => P.map (shiftConfig u)) :=
    Measure.measurable_of_measurable_coe _ (fun S hS => by
      simp_rw [Measure.map_apply (measurePreserving_shiftConfig _).measurable hS]
      exact measurable_measure_prodMk_left (hm hS))
  apply Measure.ext
  intro S hS
  have hmp : Measurable (fun p : Config d N × Phase d => shiftConfig p.2 p.1) :=
    hm.comp measurable_swap
  rw [sharedShiftLaw,Measure.map_apply hmp hS,Measure.bind_apply hS hif.aemeasurable]
  have he : (fun p : Config d N × Phase d => shiftConfig p.2 p.1) ⁻¹' S =
      Prod.swap ⁻¹' ((fun p : Phase d × Config d N => shiftConfig p.1 p.2) ⁻¹' S) := rfl
  rw [he,← Measure.map_apply measurable_swap (hS.preimage hm),Measure.prod_swap,
    Measure.prod_apply (hS.preimage hm)]
  congr 1
  funext u
  exact (Measure.map_apply (measurePreserving_shiftConfig u).measurable hS).symm

end KineticRiesz.Impl.LaneH.SlowUltra
