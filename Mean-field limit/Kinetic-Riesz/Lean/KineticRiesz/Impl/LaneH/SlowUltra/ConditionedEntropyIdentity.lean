module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointEntropy
public import Mathlib.Probability.ConditionalProbability

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set InformationTheory KineticRiesz
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

/-- Reference zeros are allowed if they occur only where the actual law has
zero density. This is needed for compact targets after joint conditioning. -/
theorem klDiv_withDensity_log_difference_of_support {m : Measure X}
    {q r : X → ℝ} (hqm : Measurable q) (hrm : Measurable r) (hq : ∀ z, 0 ≤ q z)
    (hr : ∀ z, 0 ≤ r z) (hS : ∀ z, q z ≠ 0 → 0 < r z) {μ ν : Measure X}
    (hμ : μ = m.withDensity (fun z => ENNReal.ofReal (q z)))
    (hν : ν = m.withDensity (fun z => ENNReal.ofReal (r z)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hIQ : Integrable (fun z => Real.log (q z)) μ) (hIR : Integrable (fun z => Real.log (r z)) μ) :
    klDiv μ ν = ENNReal.ofReal ((∫ z, Real.log (q z) ∂μ) - ∫ z, Real.log (r z) ∂μ) := by
  let a := fun z => ENNReal.ofReal (q z/r z)
  have ham : Measurable a := (hqm.div hrm).ennreal_ofReal
  have hD : μ = ν.withDensity a := by
    rw [hν,← withDensity_mul m hrm.ennreal_ofReal ham,hμ]
    congr 1
    funext z
    change ENNReal.ofReal (q z) = ENNReal.ofReal (r z) * ENNReal.ofReal (q z/r z)
    by_cases hz : q z = 0
    · simp [hz]
    · rw [← ENNReal.ofReal_mul (hr z),mul_div_cancel₀ (q z) (hS z hz).ne']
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
    rw [ENNReal.toReal_ofReal (div_nonneg (hq z) (hr z)),Real.log_div h2.ne' (hS z h2.ne').ne']
  have hIi : Integrable (llr μ ν) μ := (hIQ.sub hIR).congr hEq.symm
  rw [klDiv_of_ac_of_integrable hA hIi,integral_congr_ae hEq,integral_sub hIQ hIR]
  simp [measureReal_def]

theorem condition_withDensity_real (m : Measure X) {g : X → ℝ} (hgm : Measurable g)
    (_hg : ∀ x, 0 ≤ g x) {G : Set X} (hG : MeasurableSet G)
    {P : Measure X} [IsProbabilityMeasure P]
    (hP : P = m.withDensity (fun x => ENNReal.ofReal (g x))) (hp : P G ≠ 0) :
    ProbabilityTheory.cond P G = m.withDensity (fun x => ENNReal.ofReal ((G.indicator g) x / P.real G)) := by
  have hp' : 0 < P.real G := ENNReal.toReal_pos hp (measure_ne_top _ _)
  unfold ProbabilityTheory.cond
  rw [show P.restrict G = m.withDensity (G.indicator (fun x => ENNReal.ofReal (g x))) from
    by rw [hP,withDensity_indicator hG,restrict_withDensity hG]]
  rw [← withDensity_smul _ (hgm.ennreal_ofReal.indicator hG)]
  congr 1
  funext x
  by_cases hx : x ∈ G
  · simp only [indicator_of_mem hx, Pi.smul_apply,smul_eq_mul]
    symm
    rw [ENNReal.ofReal_div_of_pos hp',div_eq_mul_inv,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P G),
      mul_comm]
  · simp [indicator_of_notMem hx]

/-- Exact entropy of the transformed conditional law. The event is on the
initial configuration, and volume preservation is used at the actual image. -/
theorem conditional_map_entropy_formula (m : Measure X) (E : X ≃ᵐ X)
    (he : MeasurePreserving E m m) {g f : X → ℝ} (hgm : Measurable g) (hfm : Measurable f)
    (hg : ∀ x, 0 ≤ g x) (hf : ∀ x, 0 ≤ f x) {G : Set X} (hG : MeasurableSet G)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P = m.withDensity (fun x => ENNReal.ofReal (g x)))
    (hQ : Q = m.withDensity (fun x => ENNReal.ofReal (f x)))
    (hp : P G ≠ 0) (hgf : ∀ x ∈ G, g x ≠ 0 → 0 < f (E x))
    (hIg : Integrable (fun x => Real.log (g x)) (ProbabilityTheory.cond P G))
    (hIf : Integrable (fun x => Real.log (f (E x))) (ProbabilityTheory.cond P G)) :
    klDiv ((ProbabilityTheory.cond P G).map E) Q = ENNReal.ofReal
      ((∫ x, Real.log (g x) ∂ProbabilityTheory.cond P G) - Real.log (P.real G) -
        ∫ x, Real.log (f (E x)) ∂ProbabilityTheory.cond P G) := by
  let R := ProbabilityTheory.cond P G
  let p := P.real G
  let a := fun x => G.indicator g x / p
  let b := fun y => a (E.symm y)
  have ha : Measurable a := (hgm.indicator hG).div_const _
  have hb : Measurable b := ha.comp E.symm.measurable
  have hp' : 0 < p := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hR : R = m.withDensity (fun x => ENNReal.ofReal (a x)) := condition_withDensity_real m hgm hg hG hP hp
  have hMp : R.map E = m.withDensity (fun y => ENNReal.ofReal (b y)) := by
    rw [hR,map_withDensity_equiv E he ha.ennreal_ofReal]
    rfl
  have hRprob : IsProbabilityMeasure R := ProbabilityTheory.cond_isProbabilityMeasure hp
  have hRM : IsProbabilityMeasure (R.map E) := inferInstance
  have han (x : X) : 0 ≤ a x := div_nonneg (indicator_nonneg (fun y _ => hg y) x) hp'.le
  have hS (y : X) (hy : b y ≠ 0) : 0 < f y := by
    have hs : E.symm y ∈ G := by
      by_contra hn
      exact hy (by simp [b,a,indicator_of_notMem hn])
    have hg : g (E.symm y) ≠ 0 := by
      intro hz
      exact hy (by simp [b,a,indicator_of_mem hs,hz])
    simpa only [E.apply_symm_apply] using hgf (E.symm y) hs hg
  have hLG : ∀ᵐ x ∂R, x ∈ G ∧ 0 < g x := by
    have h₁ : ∀ᵐ x ∂R, x ∈ G :=
      Measure.ae_smul_measure (ae_restrict_mem hG) _
    have h₂ : ∀ᵐ x ∂P, 0 < g x := by
      rw [hP,ae_withDensity_iff hgm.ennreal_ofReal]
      filter_upwards with z
      simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le,imp_self]
    exact h₁.and (Measure.ae_smul_measure (ae_restrict_of_ae h₂) _)
  have hLog : (fun x => Real.log (b (E x))) =ᵐ[R] fun x => Real.log (g x) - Real.log p := by
    filter_upwards [hLG] with x hx
    simp only [b,E.symm_apply_apply,a,indicator_of_mem hx.1,Real.log_div hx.2.ne' hp'.ne']
  have hbI : Integrable (fun y => Real.log (b y)) (R.map E) := by
    rw [integrable_map_measure (hb.log.aestronglyMeasurable) E.measurable.aemeasurable]
    exact ((hIg.sub (integrable_const _))).congr hLog.symm
  have hfI : Integrable (fun y => Real.log (f y)) (R.map E) := by
    rwa [integrable_map_measure (hfm.log.aestronglyMeasurable) E.measurable.aemeasurable]
  rw [klDiv_withDensity_log_difference_of_support hb hfm (fun y => han (E.symm y)) hf hS hMp hQ hbI hfI,
    integral_map E.measurable.aemeasurable hb.log.aestronglyMeasurable,
    integral_map E.measurable.aemeasurable hfm.log.aestronglyMeasurable,integral_congr_ae hLog,integral_sub hIg (integrable_const _),
    integral_const,probReal_univ,one_smul]

end KineticRiesz.Impl.LaneH.SlowUltra
