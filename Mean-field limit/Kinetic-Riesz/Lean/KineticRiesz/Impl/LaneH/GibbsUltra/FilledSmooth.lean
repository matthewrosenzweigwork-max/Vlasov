module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FilledTest
public import KineticRiesz.LaneG.RoundObsWitness
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF InformationTheory
open KineticRiesz.LaneG (densLaw IsCcProbDensity)
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Round
open scoped ENNReal
variable {d N K L : ℕ}

/-- The same fixed-size compact smooth law meets every original test,
observed entropy target, and filled cost error. All observations are fixed
before selecting the smoothing radius; no second family of laws is used. -/
theorem smooth_with_filled_observations {f : Phase d → ℝ} (hf : IsCcProbDensity f)
    {g : Config d N → ℝ} (hgm : Measurable g) {C : ℝ} (hgC : ∀ Z, g Z ∈ Icc 0 C)
    (hQp : IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hQs : IsSymmetric ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hQm : ∀ i, ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)).map (fun Z => Z i) = densMeas f)
    (Ψ : Fin K → Config d N → ℝ) (hΨ0 : ∀ l Z, 0 ≤ Ψ l Z) (hΨm : ∀ l, Measurable (Ψ l))
    (hΨi : ∀ l, Integrable (Ψ l) (prodLaw f N))
    (D : Fin L → Phase d → Phase d) (hD : ∀ l, Measurable (D l))
    {V : Config d N → ℝ≥0∞} (hV : Measurable V) (hVf : (∫⁻ Z, V Z ∂prodLaw f N) ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    let P := prodLaw f N
    let Q := P.withDensity fun Z => ENNReal.ofReal (g Z)
    ∃ q : Config d N → ℝ, ∃ h : Config d N → ℝ,
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧ (∀ i, (densLaw q).map (fun Z => Z i) = densMeas f) ∧
      densLaw q = P.withDensity (fun Z => ENNReal.ofReal (h Z)) ∧
      Measurable h ∧ (∀ Z, h Z ∈ Icc 0 C) ∧
      (∀ l, (∫⁻ Z, ENNReal.ofReal (Ψ l Z) ∂densLaw q) ≤
        (∫⁻ Z, ENNReal.ofReal (Ψ l Z) ∂Q) + ENNReal.ofReal δ) ∧
      (∀ k n (e : k+n = N), klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) ≤
        klDiv (marg k n (e ▸ Q)) (prodLaw f k) + ENNReal.ofReal δ) ∧
      (∀ l, observedEntropy (D l) (densLaw q) f ≤ observedEntropy (D l) Q f + ENNReal.ofReal δ) ∧
      ∀ l, (∫⁻ Z, V Z ∂fillLaw P (fun Z i => D l (Z i)) (densLaw q)) ≤
        (∫⁻ Z, V Z ∂fillLaw P (fun Z i => D l (Z i)) Q) + ENNReal.ofReal δ := by
  intro P Q
  have hfP := isProbDensity_of_isCcProbDensity hf
  have := LaneE.densMeas_isProbabilityMeasure hfP
  have hp := LaneE.prodLaw_isProbabilityMeasure hfP N
  obtain ⟨θ,hθ,hObs⟩ := exists_obs_close (d := d) C hδ
  let δ' := min δ θ
  have hδ' : 0 < δ' := lt_min hδ hθ
  let OD := fun l (Z : Config d N) i => D l (Z i)
  have hOD (l : Fin L) : Measurable (OD l) :=
    Measurable.of_eval fun i => (hD l).comp (measurable_pi_apply i)
  let Ξ := fun l z => (filledTest P (OD l) V z).toReal
  let Φ : Fin (K+L) → Config d N → ℝ := Fin.addCases Ψ Ξ
  have hΦ0 (l : Fin (K+L)) (Z : Config d N) : 0 ≤ Φ l Z := by
    induction l using Fin.addCases with
    | left l => simpa only [Φ,Fin.addCases_left] using hΨ0 l Z
    | right l => simp only [Φ,Fin.addCases_right,Ξ,ENNReal.toReal_nonneg]
  have hΦm (l : Fin (K+L)) : Measurable (Φ l) := by
    induction l using Fin.addCases with
    | left l => simpa only [Φ,Fin.addCases_left] using hΨm l
    | right l => simpa only [Φ,Fin.addCases_right,Ξ] using
        (measurable_filledTest P (hOD l) V).ennreal_toReal
  have hΦi (l : Fin (K+L)) : Integrable (Φ l) P := by
    induction l using Fin.addCases with
    | left l => simpa only [Φ,Fin.addCases_left] using hΨi l
    | right l => simpa only [Φ,Fin.addCases_right,Ξ] using (filledTest_integrable P (hOD l) hVf).1
  obtain ⟨q,h,hq,hqs,hqm,hQeq,hhm,hhC,hclose,hTest,hKL,_,_⟩ :=
    exists_smoothed_law hf hgm hgC hQp hQs hQm Φ hΦ0 hΦm hΦi hδ'
  have hA {l : Fin (K+L)} :
      (∫⁻ Z, ENNReal.ofReal (Φ l Z) ∂densLaw q) ≤
        (∫⁻ Z, ENNReal.ofReal (Φ l Z) ∂Q) + ENNReal.ofReal δ := by
    rw [hQeq,lintegral_withDensity_ofReal_eq P hhm hhC (hΦm l) (hΦ0 l) (hΦi l),
      lintegral_withDensity_ofReal_eq P hgm hgC (hΦm l) (hΦ0 l) (hΦi l),
      ← ENNReal.ofReal_add (integral_nonneg fun Z => mul_nonneg (hgC Z).1 (hΦ0 l Z)) hδ.le]
    exact ENNReal.ofReal_le_ofReal ((hTest l).1.trans (by dsimp [δ']; gcongr; exact min_le_left _ _))
  refine ⟨q,h,hq,hqs,hqm,hQeq,hhm,hhC,?_ ,?_,?_,?_⟩
  · intro l
    simpa only [Φ,Fin.addCases_left] using (hA (l := Fin.castAdd L l))
  · intro k n e
    exact (hKL k n e).1.trans (by gcongr; exact min_le_left _ _)
  · intro l
    rw [hQeq]
    exact hObs f (hD l) h g hhm hgm hhC hgC (hclose.trans (min_le_right _ _))
  · intro l
    have hQac : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hqac : densLaw q ≪ P := hQeq ▸ withDensity_absolutelyContinuous _ _
    have hqI : Integrable q := by
      by_contra h
      have hh := hq.2.2.2
      rw [integral_undef h] at hh
      exact zero_ne_one hh
    have hqP : IsProbDens q := ⟨hq.2.2.1,hqI,hq.2.2.2⟩
    have : IsProbabilityMeasure (densLaw q) := by
      constructor
      rw [densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hqP.2.1 (ae_of_all _ hqP.1),hqP.2.2,ENNReal.ofReal_one]
    have := hQp
    rw [lintegral_filledTest P _ (hOD l) (hqac.map (hOD l)) hV hVf,
      lintegral_filledTest P _ (hOD l) (hQac.map (hOD l)) hV hVf]
    have hfinite := (filledTest_integrable P (hOD l) hVf).2
    have heq : ∀ᵐ Z ∂P, ENNReal.ofReal (Ξ l Z) = filledTest P (OD l) V Z :=
      hfinite.mono fun _ hz => ENNReal.ofReal_toReal hz.ne
    have hh := hA (l := Fin.natAdd K l)
    simp only [Φ,Fin.addCases_right] at hh
    rwa [lintegral_congr_ae (hqac.ae_le heq),lintegral_congr_ae (hQac.ae_le heq)] at hh

end KineticRiesz.Impl.LaneH.GibbsUltra
