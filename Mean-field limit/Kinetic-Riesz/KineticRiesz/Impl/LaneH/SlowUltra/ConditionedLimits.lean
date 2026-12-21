module
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedEndpointKL
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointConvergence

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz
open scoped ENNReal
variable {d : ℕ}

theorem limit_kl_compact_formula {q f : Phase d → ℝ}
    (hq : IsProbDensity q) (hqc : Continuous q) (hf : IsProbDensity f) (hfc : Continuous f)
    {K : Set (Phase d)} (hK : IsCompact K) (hfK : ∀ z ∈ K, 0 < f z) (hqS : tsupport q ⊆ K) :
    klDiv (densMeas q) (densMeas f) =
      ENNReal.ofReal ((∫ z, Real.log (q z) ∂densMeas q) -
        ∫ z, K.indicator (fun z => Real.log (f z)) z ∂densMeas q) := by
  have hQ : IsProbabilityMeasure (densMeas q) := LaneE.densMeas_isProbabilityMeasure hq
  have hF : IsProbabilityMeasure (densMeas f) := LaneE.densMeas_isProbabilityMeasure hf
  have hqK : HasCompactSupport q := hK.of_isClosed_subset (isClosed_tsupport _) hqS
  have hSupp : ∀ z, q z ≠ 0 → 0 < f z := fun z hz => hfK z (hqS (subset_tsupport _ hz))
  have hAE : ∀ᵐ z ∂densMeas q, z ∈ K := by
    rw [densMeas,ae_withDensity_iff hqc.measurable.ennreal_ofReal]
    exact ae_of_all _ fun z hz => hqS (subset_tsupport _ fun he => hz (by simp [he]))
  obtain ⟨hψm,M,_,hM⟩ := log_on_compact_measurable_bounded hfc hK hfK
  have hEq : K.indicator (fun z => Real.log (f z)) =ᵐ[densMeas q] fun z => Real.log (f z) :=
    hAE.mono (fun z hz => indicator_of_mem hz _)
  have hFint := ((integrable_const M).mono' hψm.aestronglyMeasurable (ae_of_all _ hM)).congr hEq
  rw [klDiv_withDensity_log_difference_of_support hqc.measurable hfc.measurable hq.1 hf.1 hSupp (μ := densMeas q) (ν := densMeas f) rfl rfl
    (compact_densMeas_log_integrable hqc hqK hq.1) hFint, integral_congr_ae hEq]

def conditionedTransformedLaw {s t : ℝ} (hs : 0 < s) (hsd : s < d) (S : Phase d ≃ᵐ Phase d)
    (g f : Phase d → ℝ) (G : (N : ℕ) → Set (Config d N)) (N : ℕ) : Measure (Config d N) :=
  if prodLaw g N (G N) = 0 then prodLaw f N else
    (ProbabilityTheory.cond (prodLaw g N) (G N)).map ((endFlowEquiv hs hsd t).trans
      (MeasurableEquiv.piCongrRight (fun _ : Fin N => S)))

theorem conditionedTransformedLaw_probability {s t : ℝ} (hs : 0 < s) (hsd : s < d) (S : Phase d ≃ᵐ Phase d)
    {g f : Phase d → ℝ} (hg : IsProbDensity g) (hf : IsProbDensity f) (G : (N : ℕ) → Set (Config d N)) (N : ℕ) :
    IsProbabilityMeasure (conditionedTransformedLaw (t:=t) hs hsd S g f G N) := by
  unfold conditionedTransformedLaw
  split
  · exact LaneE.prodLaw_isProbabilityMeasure hf N
  · have := LaneE.prodLaw_isProbabilityMeasure hg N
    have := ProbabilityTheory.cond_isProbabilityMeasure ‹prodLaw g N (G N) ≠ 0›
    infer_instance

theorem conditionedTransformedLaw_symmetric {s t : ℝ} (hs : 0 < s) (hsd : s < d) (S : Phase d ≃ᵐ Phase d)
    {g f : Phase d → ℝ} (hg : IsProbDensity g) (hf : IsProbDensity f)
    {G : (N : ℕ) → Set (Config d N)} (hG : ∀ N, MeasurableSet (G N))
    (hGσ : ∀ N Z (σ : Equiv.Perm (Fin N)), Z ∘ σ ∈ G N ↔ Z ∈ G N) (N : ℕ) :
    IsSymmetric (conditionedTransformedLaw (t:=t) hs hsd S g f G N) := by
  unfold conditionedTransformedLaw
  split
  · exact LaneE.prodLaw_isSymmetric hf N
  · refine map_isSymmetric_of_equivariant (symmetric_cond (LaneE.prodLaw_isSymmetric hg N)
       (hG N) (hGσ N)) (MeasurableEquiv.measurable _) ?_
    intro Z σ
    funext i
    change S (endFlow d N s t (Z ∘ σ) i) = S (endFlow d N s t Z (σ i))
    rw [endFlow_comp_perm hs hsd]
    rfl

theorem conditioned_transformed_specificEntropy_tendsto {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    (S : Phase d ≃ᵐ Phase d) (hS : MeasurePreserving S volume volume)
    {g q r f : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g) (hKg : HasCompactSupport g)
    (hq : IsProbDensity q) (hr : IsProbDensity r) (hrc : Continuous r) (hf : IsProbDensity f) (hfc : Continuous f)
    (hpush : (densMeas q).map S = densMeas r)
    (hLog : (∫ z, Real.log (r z) ∂densMeas r) = ∫ z, Real.log (g z) ∂densMeas g)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : 1 ≤ N,
      etvDist (margLE 1 hk ((prodLaw g N).map (endFlow d N s t))) (prodLaw q 1) ≤ ε)
    {G : (N : ℕ) → Set (Config d N)} (hG : ∀ N, MeasurableSet (G N))
    (hGσ : ∀ N Z (σ : Equiv.Perm (Fin N)), Z ∘ σ ∈ G N ↔ Z ∈ G N)
    (hCond : Tendsto (fun N => prodLaw g N (G N)) atTop (𝓝 1))
    {K : Set (Phase d)} (hK : IsCompact K) (hfK : ∀ z ∈ K, 0 < f z) (hrK : tsupport r ⊆ K)
    (hEK : ∀ N Z, Z ∈ G N → ∀ i : Fin N, S (endFlow d N s t Z i) ∈ K) :
    Tendsto (fun N : ℕ => (N:ℝ≥0∞)⁻¹ * klDiv (conditionedTransformedLaw (t:=t) hs hsd S g f G N) (prodLaw f N))
      atTop (𝓝 (klDiv (densMeas r) (densMeas f))) := by
  let ψ := K.indicator (fun z => Real.log (f z))
  have hP (N : ℕ) : IsProbabilityMeasure (prodLaw g N) := LaneE.prodLaw_isProbabilityMeasure hg N
  obtain ⟨hψ,M,hM,hB⟩ := log_on_compact_measurable_bounded hfc hK hfK
  have hEx := conditioned_endpoint_mean_tendsto (t:=t) hs hsd hg hq h hG hCond
    (hψ.comp S.measurable) hM (fun x => hB (S x))
  have hPush : (∫ z, ψ z ∂densMeas r) = ∫ z, ψ (S z) ∂densMeas q := by
    rw [← hpush,integral_map S.measurable.aemeasurable hψ.aestronglyMeasurable]
  change Tendsto _ atTop (𝓝 (∫ z, ψ (S z) ∂densMeas q)) at hEx
  rw [← hPush] at hEx
  have hC := conditioned_central_log_tendsto hg hgc hKg hCond
  have hp : Tendsto (fun N => (prodLaw g N).real (G N)) atTop (𝓝 (1:ℝ)) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hCond
    change Tendsto (fun N => (prodLaw g N).real (G N)) atTop (𝓝 ((1:ℝ≥0∞).toReal)) at ht
    simpa only [ENNReal.toReal_one] using ht
  have hpen : Tendsto (fun N => Real.log ((prodLaw g N).real (G N))/(N:ℝ)) atTop (𝓝 0) := by
    have ht := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hp
    have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,Real.log_one,div_eq_mul_inv,mul_zero] using ht.mul hi
  have hl := ENNReal.tendsto_ofReal ((hC.sub hEx).sub hpen)
  rw [sub_zero,← hLog,← limit_kl_compact_formula hr hrc hf hfc hK hfK hrK] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hCond.eventually (eventually_gt_nhds (show (0:ℝ≥0∞) < 1 by simp))]
      with N hN hPG
  let e : Config d N ≃ᵐ Config d N := (endFlowEquiv hs hsd t).trans (MeasurableEquiv.piCongrRight (fun _ => S))
  have hE : MeasurePreserving e volume volume :=
    (volume_preserving_pi (fun _ : Fin N => hS)).comp (endFlow_measurePreserving hs hsd t)
  have hEσ (Z : Config d N) (σ : Equiv.Perm (Fin N)) : e (Z ∘ σ) = e Z ∘ σ := by
    funext i
    change S (endFlow d N s t (Z ∘ σ) i) = S (endFlow d N s t Z (σ i))
    rw [endFlow_comp_perm hs hsd]
    rfl
  have he := normalizedConditionedEndpointKL e hE hEσ hg hgc hKg hf hfc
    (hG N) hPG.ne' (hGσ N) hK hfK (hEK N) ⟨0,hN⟩
  unfold conditionedTransformedLaw
  rw [ite_eq_right hPG.ne',dite_eq_left hN,dite_eq_left hN]
  exact he.symm

end KineticRiesz.Impl.LaneH.SlowUltra
