module
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedEntropyIdentity
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedCentralLog

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz
open KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal
variable {d N : ℕ}

theorem map_isSymmetric_of_equivariant {P : Measure (Config d N)} (hP : IsSymmetric P)
    {F : Config d N → Config d N} (hFm : Measurable F)
    (hF : ∀ Z (σ : Equiv.Perm (Fin N)), F (Z ∘ σ) = F Z ∘ σ) :
    IsSymmetric (P.map F) := by
  intro σ
  let R := fun Z : Config d N => Z ∘ σ
  have hR : Measurable R := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  change (P.map F).map R = _
  rw [Measure.map_map hR hFm,show R ∘ F = F ∘ R from (funext fun Z => hF Z σ).symm,
    ← Measure.map_map hFm hR,hP σ]

theorem log_on_compact_measurable_bounded {f : Phase d → ℝ} (hfc : Continuous f)
    {K : Set (Phase d)} (hK : IsCompact K) (hfK : ∀ z ∈ K, 0 < f z) :
    Measurable (K.indicator (fun z => Real.log (f z))) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖K.indicator (fun z => Real.log (f z)) z‖ ≤ M := by
  refine ⟨hfc.measurable.log.indicator hK.isClosed.measurableSet,?_⟩
  have hc : ContinuousOn (fun z => Real.log (f z)) K := hfc.continuousOn.log (fun z hz => (hfK z hz).ne')
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 0 M,le_max_left _ _,fun z => ?_⟩
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
    exact (hM z hz).trans (le_max_right _ _)
  · rw [indicator_of_notMem hz,norm_zero]
    exact le_max_left _ _

theorem normalizedConditionedEndpointKL (E : Config d N ≃ᵐ Config d N)
    (hE : MeasurePreserving E volume volume)
    (hEσ : ∀ Z (σ : Equiv.Perm (Fin N)), E (Z ∘ σ) = E Z ∘ σ)
    {g f : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g) (hKg : HasCompactSupport g)
    (hf : IsProbDensity f) (hfc : Continuous f)
    {G : Set (Config d N)} (hG : MeasurableSet G) (hp : prodLaw g N G ≠ 0)
    (hGσ : ∀ Z (σ : Equiv.Perm (Fin N)), Z ∘ σ ∈ G ↔ Z ∈ G)
    {K : Set (Phase d)} (hK : IsCompact K) (hfK : ∀ z ∈ K, 0 < f z)
    (hS : ∀ Z ∈ G, ∀ i : Fin N, E Z i ∈ K) (i : Fin N) :
    let R := ProbabilityTheory.cond (prodLaw g N) G
    (N:ℝ≥0∞)⁻¹ * klDiv (R.map E) (prodLaw f N) =
      ENNReal.ofReal ((∫ Z, Real.log (g (Z i)) ∂R) -
        (∫ Z, K.indicator (fun z => Real.log (f z)) (E Z i) ∂R) -
          Real.log ((prodLaw g N).real G) / N) := by
  intro R
  let P := prodLaw g N
  let Q := R.map E
  have hP : IsProbabilityMeasure P := LaneE.prodLaw_isProbabilityMeasure hg N
  have hR : IsProbabilityMeasure R := ProbabilityTheory.cond_isProbabilityMeasure hp
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hF : IsProbabilityMeasure (prodLaw f N) := LaneE.prodLaw_isProbabilityMeasure hf N
  have hRs : IsSymmetric R := symmetric_cond (LaneE.prodLaw_isSymmetric hg N) hG hGσ
  have hQs : IsSymmetric Q := map_isSymmetric_of_equivariant hRs E.measurable hEσ
  have hPR : ∀ᵐ Z ∂R, Z ∈ G := Measure.ae_smul_measure (ae_restrict_mem hG) _
  have hKQ : ∀ᵐ Z ∂Q, ∀ j : Fin N, Z j ∈ K := by
    rw [ae_map_iff E.measurable.aemeasurable]
    · exact hPR.mono hS
    · rw [show {x : Config d N | ∀ j : Fin N, x j ∈ K} =
          (⋂ j : Fin N, (fun Z : Config d N => Z j) ⁻¹' K) from Set.ext (fun _ => by simp)]
      exact MeasurableSet.iInter fun j => (measurable_pi_apply j) hK.isClosed.measurableSet
  have hRg (j : Fin N) : Integrable (fun Z => Real.log (g (Z j))) R := by
    have hI := compact_densMeas_log_integrable hgc hKg hg.1
    rw [← prodLaw_eval N j hg] at hI
    exact projected_cond_integrable hp (measurable_pi_apply j) hgc.measurable.log hI
  have hRgpos : ∀ᵐ Z ∂R, ∀ j : Fin N, 0 < g (Z j) :=
    Measure.ae_smul_measure (ae_restrict_of_ae (ae_prodDensity_pos hg hgc.measurable)) _
  obtain ⟨hgi,hgE⟩ := log_prod_mean hgc.measurable hRs i hRgpos hRg
  obtain ⟨hψm,M,_,hM⟩ := log_on_compact_measurable_bounded hfc hK hfK
  have hQf (j : Fin N) : Integrable (fun Z => Real.log (f (Z j))) Q := by
    have hjm : Measurable (fun Z : Config d N => K.indicator (fun z => Real.log (f z)) (Z j)) :=
      hψm.comp (measurable_pi_apply j)
    refine ((integrable_const M).mono' hjm.aestronglyMeasurable
      (ae_of_all _ fun Z => hM (Z j))).congr ?_
    exact hKQ.mono fun Z hZ => indicator_of_mem (hZ j) _
  obtain ⟨hfi,hfE⟩ := log_prod_mean hfc.measurable hQs i
    (hKQ.mono fun Z hZ j => hfK _ (hZ j)) hQf
  have hgm : Measurable (prodDensity g : Config d N → ℝ) :=
    Finset.measurable_prod _ (fun j _ => hgc.measurable.comp (measurable_pi_apply j))
  have hfm : Measurable (prodDensity f : Config d N → ℝ) :=
    Finset.measurable_prod _ (fun j _ => hfc.measurable.comp (measurable_pi_apply j))
  have hRf := hfi.comp_measurable E.measurable
  have he := conditional_map_entropy_formula volume E hE hgm hfm
    (fun Z => Finset.prod_nonneg (fun j _ => hg.1 (Z j)))
    (fun Z => Finset.prod_nonneg (fun j _ => hf.1 (Z j)))
    hG (prodLaw_eq_withDensity hg N) (prodLaw_eq_withDensity hf N) hp
    (fun Z hZ _ => Finset.prod_pos (fun j _ => hfK _ (hS Z hZ j))) hgi hRf
  have hFpush : (∫ Z, Real.log (prodDensity f (E Z)) ∂R) = ∫ Z, Real.log (prodDensity f Z) ∂Q :=
    (integral_map E.measurable.aemeasurable hfm.log.aestronglyMeasurable).symm
  have hFpush' : (∫ Z, Real.log (f (Z i)) ∂Q) = ∫ Z, K.indicator (fun z => Real.log (f z)) (E Z i) ∂R := by
    change (∫ Z, Real.log (f (Z i)) ∂R.map E) = _
    have hZ : Measurable (fun Z : Config d N => Real.log (f (Z i))) := hfc.measurable.log.comp (measurable_pi_apply i)
    rw [integral_map E.measurable.aemeasurable hZ.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hPR] with Z hZ
    rw [indicator_of_mem (hS Z hZ i)]
  rw [hFpush,hgE,hfE,hFpush'] at he
  have hNp : 0 < N := Nat.zero_lt_of_lt i.2
  have hNE : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast hNp.ne'
  have hNR : (N:ℝ) ≠ 0 := by exact_mod_cast hNp.ne'
  change (N:ℝ≥0∞)⁻¹ * klDiv Q (prodLaw f N) = _
  rw [he,show (N:ℝ)*(∫ Z, Real.log (g (Z i)) ∂R) - Real.log (P.real G) -
      (N:ℝ)*(∫ Z, K.indicator (fun z => Real.log (f z)) (E Z i) ∂R) =
      (N:ℝ)*((∫ Z, Real.log (g (Z i)) ∂R) -
        (∫ Z, K.indicator (fun z => Real.log (f z)) (E Z i) ∂R) -
            Real.log (P.real G) / N) by field_simp; ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← mul_assoc,
    ENNReal.inv_mul_cancel hNE (ENNReal.natCast_ne_top _),one_mul]

end KineticRiesz.Impl.LaneH.SlowUltra
