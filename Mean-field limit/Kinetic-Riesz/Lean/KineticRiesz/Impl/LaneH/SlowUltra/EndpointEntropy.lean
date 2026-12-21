module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointIdentification
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointMoment
public import KineticRiesz.Impl.LaneE.CriterionHellinger
public import Mathlib.InformationTheory.KullbackLeibler.Basic

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter InformationTheory KineticRiesz
open KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal
variable {d N : ℕ}

theorem klDiv_withDensity_log_difference {X : Type*} [MeasurableSpace X] {m : Measure X}
    {q r : X → ℝ} (hqm : Measurable q) (hrm : Measurable r) (hq : ∀ z, 0 ≤ q z)
    (hr : ∀ z, 0 < r z) {μ ν : Measure X}
    (hμ : μ = m.withDensity (fun z => ENNReal.ofReal (q z)))
    (hν : ν = m.withDensity (fun z => ENNReal.ofReal (r z)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hIQ : Integrable (fun z => Real.log (q z)) μ) (hIR : Integrable (fun z => Real.log (r z)) μ) :
    klDiv μ ν = ENNReal.ofReal ((∫ z, Real.log (q z) ∂μ) - ∫ z, Real.log (r z) ∂μ) := by
  let a : X → ℝ≥0∞ := fun z => ENNReal.ofReal (q z/r z)
  have ham : Measurable a := (hqm.div hrm).ennreal_ofReal
  have hD : μ = ν.withDensity a := by
    rw [hν,← withDensity_mul m hrm.ennreal_ofReal ham,hμ]
    congr 1
    funext z
    change ENNReal.ofReal (q z) = ENNReal.ofReal (r z) * ENNReal.ofReal (q z/r z)
    rw [← ENNReal.ofReal_mul (hr z).le, mul_div_cancel₀ (q z) (hr z).ne']
  have hA : μ ≪ ν := hD.symm ▸ withDensity_absolutelyContinuous ν a
  have hRad : μ.rnDeriv ν =ᵐ[μ] a := hA.ae_le (hD.symm ▸ Measure.rnDeriv_withDensity ν ham)
  have hPos : ∀ᵐ z ∂μ, 0 < q z := by
    rw [hμ,ae_withDensity_iff hqm.ennreal_ofReal]
    filter_upwards with z
    simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le,imp_self]
  have hEq : llr μ ν =ᵐ[μ] fun z => Real.log (q z) - Real.log (r z) := by
    filter_upwards [hRad,hPos] with z h1 h2
    rw [llr,h1]
    change Real.log ((ENNReal.ofReal (q z/r z)).toReal) = _
    rw [ENNReal.toReal_ofReal (div_nonneg (hq z) (hr z).le),Real.log_div h2.ne' (hr z).ne']
  have hIi : Integrable (llr μ ν) μ := (hIQ.sub hIR).congr hEq.symm
  rw [klDiv_of_ac_of_integrable hA hIi,integral_congr_ae hEq,integral_sub hIQ hIR]
  simp [measureReal_def]

theorem ae_prodDensity_pos {g : Phase d → ℝ} (hg : IsProbDensity g) (hgm : Measurable g) :
    ∀ᵐ Z ∂prodLaw g N, ∀ i : Fin N, 0 < g (Z i) := by
  have hp : ∀ᵐ z ∂densMeas g, 0 < g z := by
    rw [densMeas,ae_withDensity_iff hgm.ennreal_ofReal]
    filter_upwards with z
    simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le,imp_self]
  rw [ae_all_iff]
  intro i
  have hi : Measurable (fun Z : Config d N => Z i) := measurable_pi_apply i
  have hpm : MeasurableSet {z | 0 < g z} := measurableSet_lt measurable_const hgm
  have hAE : ∀ᵐ z ∂(prodLaw g N).map (fun Z => Z i), 0 < g z := by
    rwa [prodLaw_eval N i hg]
  exact ae_of_ae_map hi.aemeasurable hAE


theorem log_prod_mean {g : Phase d → ℝ} (hgm : Measurable g) {Q : Measure (Config d N)}
    (hQ : IsSymmetric Q) (i : Fin N) (hg : ∀ᵐ Z ∂Q, ∀ j : Fin N, 0 < g (Z j))
    (hi : ∀ j : Fin N, Integrable (fun Z : Config d N => Real.log (g (Z j))) Q) :
    Integrable (fun Z : Config d N => Real.log (prodDensity g Z)) Q ∧
      (∫ Z : Config d N, Real.log (prodDensity g Z) ∂Q) =
        (N:ℝ)*(∫ Z : Config d N, Real.log (g (Z i)) ∂Q) := by
  have he : (fun Z : Config d N => Real.log (prodDensity g Z)) =ᵐ[Q]
      fun Z => ∑ j : Fin N, Real.log (g (Z j)) := by
    filter_upwards [hg] with Z hZ
    exact Real.log_prod (fun j _ => (hZ j).ne')
  refine ⟨(integrable_finsetSum (Finset.univ : Finset (Fin N)) (fun j _ => hi j)).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  exact (label_moment_average hQ i hgm.log hi).symm

/-- Liouville's specific-entropy identity on the actual original endpoint
product paths; no bounded reference inverse or compact endpoint hypothesis. -/
theorem endpoint_product_entropy {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g f : Phase d → ℝ} (hg : IsProbDensity g) (hgm : Measurable g) (hf : IsProbDensity f)
    (hfm : Measurable f) (hfp : ∀ z, 0 < f z) (i : Fin N)
    (hgI : Integrable (fun z => Real.log (g z)) (densMeas g))
    (hfI : ∀ j : Fin N, Integrable (fun z => Real.log (f z))
      (((prodLaw g N).map (endFlow d N s t)).map (fun Z => Z j))) :
    klDiv ((prodLaw g N).map (endFlow d N s t)) (prodLaw f N) =
      ENNReal.ofReal ((N:ℝ)*((∫ z, Real.log (g z) ∂densMeas g) -
        ∫ z, Real.log (f z) ∂(((prodLaw g N).map (endFlow d N s t)).map (fun Z => Z i)))) := by
  let P := prodLaw g N
  let E := endFlowEquiv (N := N) hs hsd t
  let Q := P.map E
  let F := prodLaw f N
  have hEm := E.measurable
  have hF : IsProbabilityMeasure F := LaneE.prodLaw_isProbabilityMeasure hf N
  have hP : IsProbabilityMeasure P := LaneE.prodLaw_isProbabilityMeasure hg N
  have hQ : IsProbabilityMeasure Q := ⟨by change (P.map E) univ = 1; rw [Measure.map_apply hEm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hPG (j : Fin N) : Integrable (fun Z : Config d N => Real.log (g (Z j))) P := by
    rw [← prodLaw_eval N j hg] at hgI
    exact hgI.comp_measurable (measurable_pi_apply j)
  obtain ⟨hgi,hgE⟩ := log_prod_mean hgm (LaneE.prodLaw_isSymmetric hg N) i (ae_prodDensity_pos hg hgm) hPG
  have hq : IsSymmetric Q := by
    have he := funext (endFlow_eq_exactFlowAt (d := d) hs.le (abs_nonneg t) (mem_endFlow_window t) (N := N))
    change IsSymmetric (P.map (endFlow d N s t))
    rw [he]
    exact exactEndpoint_symmetric hs hsd (abs_nonneg t) (mem_endFlow_window t) (LaneE.prodLaw_isSymmetric hg N)
  have hQF (j : Fin N) : Integrable (fun Z : Config d N => Real.log (f (Z j))) Q :=
    (hfI j).comp_measurable (measurable_pi_apply j)
  obtain ⟨hfi,hfE⟩ := log_prod_mean hfm hq i (ae_of_all _ (fun _ _ => hfp _)) hQF
  have hR : Q = volume.withDensity (fun Z => ENNReal.ofReal (prodDensity g (E.symm Z))) := by
    unfold Q P
    rw [prodLaw_eq_withDensity hg]
    exact map_withDensity_equiv E (endFlow_measurePreserving hs hsd t)
      ((Finset.measurable_prod _ (fun j _ => hgm.comp (measurable_pi_apply j))).ennreal_ofReal)
  have hGm : Measurable (fun Z : Config d N => prodDensity g (E.symm Z)) :=
    (Finset.measurable_prod _ (fun j _ => hgm.comp (measurable_pi_apply j))).comp E.symm.measurable
  have hFm : Measurable (prodDensity f : Config d N → ℝ) :=
    Finset.measurable_prod _ (fun j _ => hfm.comp (measurable_pi_apply j))
  have hS : Integrable (fun Z => Real.log (prodDensity g (E.symm Z))) Q := by
    apply (integrable_map_measure hGm.log.aestronglyMeasurable hEm.aemeasurable).2
    change Integrable (fun Z => Real.log (prodDensity g (E.symm (E Z)))) P
    simpa only [E.symm_apply_apply] using hgi
  have hSR : (∫ Z, Real.log (prodDensity g (E.symm Z)) ∂Q) = ∫ Z, Real.log (prodDensity g Z) ∂P := by
    rw [integral_map hEm.aemeasurable hGm.log.aestronglyMeasurable]
    simp only [E.symm_apply_apply]
  change klDiv Q F = _
  rw [klDiv_withDensity_log_difference hGm hFm
    (fun Z => Finset.prod_nonneg (fun j _ => hg.1 _))
    (fun Z => Finset.prod_pos (fun j _ => hfp _)) hR (prodLaw_eq_withDensity hf N) hS hfi,
    hSR,hgE,hfE]
  have hMG : (∫ z, Real.log (g z) ∂densMeas g) =
      ∫ Z : Config d N, Real.log (g (Z i)) ∂P := by
    rw [← prodLaw_eval N i hg]
    exact integral_map (measurable_pi_apply i).aemeasurable hgm.log.aestronglyMeasurable
  have hMF : (∫ z, Real.log (f z) ∂(Q.map (fun Z => Z i))) =
      ∫ Z : Config d N, Real.log (f (Z i)) ∂Q :=
    integral_map (measurable_pi_apply i).aemeasurable hfm.log.aestronglyMeasurable
  change _ = ENNReal.ofReal ((N:ℝ)*((∫ z, Real.log (g z) ∂densMeas g) -
    ∫ z, Real.log (f z) ∂(Q.map (fun Z => Z i))))
  rw [hMG,hMF,mul_sub]

end KineticRiesz.Impl.LaneH.SlowUltra
