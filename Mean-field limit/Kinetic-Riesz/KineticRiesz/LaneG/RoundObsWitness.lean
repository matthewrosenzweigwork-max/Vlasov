module

public import KineticRiesz.LaneG.RoundObsRestore
public import KineticRiesz.LaneG.RoundObsSmooth
public import KineticRiesz.LaneG.FailureAssemblyCondA

/-!
# th:round, node TR4a: the per-`N` witness with the observed-entropy bound (source l.7272-7276)

"The procedures of Sections sec:correct and sec:smoothing preserve these finitely many estimates."
Variant of the staged F20-main per-`N` witness `witness_for_N` (FailureAssemblyCondA) for finitely
many observations `Dobs l`: the smoothed law `q` additionally satisfies
`obs(q) ≤ (1-γ) obs(D♯P₀) + N γ log(1/γ) + δ` against `f₀ = D♯ fc`, by TR2 (correction,
`observedEntropy_restoreQ_le`) and TR3 (smoothing, `exists_obs_close`; the smoothing tolerance is
`min δ θ`). `smooth_for_N_obs` is `smooth_for_N` (F20-main (c)) with the observed clause.
Consumer: TR4b. Proof-internal helpers for th:round; unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF KineticRiesz.LaneH KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- `smooth_for_N` (F20-main (c)) together with the observed entropies of finitely many
observations (TR3): the smoothed law is within `δ` of the given law for each observation. -/
theorem smooth_for_N_obs {s : ℝ} (hs0 : 0 ≤ s) {f : Phase d → ℝ} (hf : IsCcProbDensity f) {N : ℕ}
    (h1 : 1 ≤ N) {g : Config d N → ℝ} (hgm : Measurable g) {C : ℝ} (hb : ∀ Z, g Z ∈ Icc 0 C)
    (hμ : IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hsym : IsSymmetric ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hmarg : ∀ i, ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)).map (fun Z => Z i) =
      densMeas f)
    (E : ℝ) (hEi : Integrable (fun Z : Config d N => |particleEnergy s Z - E|) (prodLaw f N))
    {φ : Pos d → ℝ} (hφc : Continuous φ) (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {L : ℕ} (Dobs : Fin L → Phase d → Phase d) (hDm : ∀ l, Measurable (Dobs l))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Config d N → ℝ,
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas f) ∧
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E| ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E|
          ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) + ENNReal.ofReal δ ∧
      ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z) ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z)
          ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) + ENNReal.ofReal δ ∧
      (∀ k n (e : k + n = N),
        InformationTheory.klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) ≤
          InformationTheory.klDiv
            (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) + ENNReal.ofReal δ ∧
        InformationTheory.klDiv
            (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) ≤
          InformationTheory.klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) + ENNReal.ofReal δ) ∧
      InformationTheory.klDiv (densLaw q) (prodLaw f N) ≤
        InformationTheory.klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))
          (prodLaw f N) + ENNReal.ofReal δ ∧
      InformationTheory.klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))
          (prodLaw f N) ≤ InformationTheory.klDiv (densLaw q) (prodLaw f N) + ENNReal.ofReal δ ∧
      ∀ l, observedEntropy (Dobs l) (densLaw q) f ≤
        observedEntropy (Dobs l) ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) f +
          ENNReal.ofReal δ := by
  have hP := isProbDensity_of_isCcProbDensity hf
  have := LaneE.prodLaw_isProbabilityMeasure hP N
  have := restore_densMeas_isProb hP
  obtain ⟨θ, hθ, hobs⟩ := exists_obs_close (d := d) C hδ
  set δ' := min δ θ with hδ'def
  have hδ' : 0 < δ' := lt_min hδ hθ
  have hw : ENNReal.ofReal δ' ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  let φs : Fin 2 → Config d N → ℝ := ![fun Z => |particleEnergy s Z - E|, c9Test s φ ⟨0, h1⟩]
  have hφ0 : ∀ l Z, 0 ≤ φs l Z := by
    intro l Z; fin_cases l
    · exact abs_nonneg _
    · exact (c9Test_mem hφb _ Z).1
  have hφm : ∀ l, Measurable (φs l) := by
    intro l; fin_cases l
    · exact continuous_abs.measurable.comp ((measurable_particleEnergy s).sub_const E)
    · exact measurable_c9Test hs0 hφc _
  have hφi : ∀ l, Integrable (φs l) (prodLaw f N) := by
    intro l; fin_cases l
    · exact hEi
    · exact Integrable.of_bound (hφm 1).aestronglyMeasurable 1 (Eventually.of_forall fun Z => by
        have := c9Test_mem hφb (s := s) ⟨0, h1⟩ Z
        show |c9Test s φ ⟨0, h1⟩ Z| ≤ 1
        rw [abs_of_nonneg this.1]; exact this.2)
  obtain ⟨q, h, hq, hqs, hqm, hqh, hhm, hhb, hd, htest, hklm, hkl1, hkl2⟩ :=
    exists_smoothed_law hf hgm hb hμ hsym hmarg φs hφ0 hφm hφi hδ'
  refine ⟨q, hq, hqs, hqm, ?_, ?_, fun k n e => ⟨(hklm k n e).1.trans (by gcongr),
    (hklm k n e).2.trans (by gcongr)⟩, hkl1.trans (by gcongr), hkl2.trans (by gcongr),
    fun l => ?_⟩
  · have ht : ∫ Z, h Z * |particleEnergy s Z - E| ∂(prodLaw f N) ≤
        ∫ Z, g Z * |particleEnergy s Z - E| ∂(prodLaw f N) + δ :=
      (htest 0).1.trans (add_le_add (le_refl _) (min_le_left δ θ))
    have e1 : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E|
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (h Z)) =
        ENNReal.ofReal (∫ Z, h Z * |particleEnergy s Z - E| ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hhm hhb (hφm 0) (hφ0 0) (hφi 0)
    have e2 : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E|
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) =
        ENNReal.ofReal (∫ Z, g Z * |particleEnergy s Z - E| ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hgm hb (hφm 0) (hφ0 0) (hφi 0)
    rw [hqh, e1, e2, ← ENNReal.ofReal_add (integral_nonneg fun Z => mul_nonneg (hb Z).1
      (abs_nonneg _)) hδ.le]
    exact ENNReal.ofReal_le_ofReal ht
  · have ht : ∫ Z, h Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N) ≤
        ∫ Z, g Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N) + δ :=
      (htest 1).1.trans (add_le_add (le_refl _) (min_le_left δ θ))
    have e1 : ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z)
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (h Z)) =
        ENNReal.ofReal (∫ Z, h Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hhm hhb (hφm 1) (hφ0 1) (hφi 1)
    have e2 : ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z)
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) =
        ENNReal.ofReal (∫ Z, g Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hgm hb (hφm 1) (hφ0 1) (hφi 1)
    rw [hqh, e1, e2, ← ENNReal.ofReal_add (integral_nonneg fun Z => mul_nonneg (hb Z).1
      (c9Test_mem hφb _ Z).1) hδ.le]
    exact ENNReal.ofReal_le_ofReal ht
  · rw [hqh]
    exact hobs f (hDm l) h g hhm hgm hhb hb (hd.trans (min_le_right _ _))

/-- TR4a: the per-`N` witness of F20-main (`witness_for_N`) together with the observed-entropy
bound through the correction (TR2) and the smoothing (TR3), for finitely many observations:
`obs(q) ≤ (1-γ) obs(D♯P₀) + N γ log(1/γ) + δ` against `f₀ = D♯ fc`. -/
theorem witness_for_N_obs {s : ℝ} (hs0 : 0 ≤ s) {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ}
    (hfc : IsCcProbDensity fc) {N : ℕ} (h1 : 1 ≤ N) {P₀ : Measure (Config d N)}
    [IsProbabilityMeasure P₀] (hsym : IsSymmetric P₀) {g : Config d N → ℝ} (hgm : Measurable g)
    {C : ℝ} (hgC : ∀ Z, g Z ∈ Icc 0 C)
    (hP₀ : P₀ = (prodLaw fc N).withDensity fun Z => ENNReal.ofReal (g Z))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hEi : Integrable (fun Z : Config d N =>
      |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|)
      (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N))
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    {L : ℕ} (Dobs : Fin L → Phase d → Phase d) (hDm : ∀ l, Measurable (Dobs l))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Config d N → ℝ,
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas (pushDens (phaseScale d ha.ne' ha.ne') fc)) ∧
      IsProbabilityMeasure (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
        (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) ∧
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
          ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal
            |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
          ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
      ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z)
          ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
      (∀ k n (e : k + n = N),
        InformationTheory.klDiv (marg k n (e ▸ densLaw q))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
          InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
              (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ ∧
        InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
              (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
          InformationTheory.klDiv (marg k n (e ▸ densLaw q))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ) ∧
      InformationTheory.klDiv (densLaw q) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) + ENNReal.ofReal δ ∧
      InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (densLaw q) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) +
          ENNReal.ofReal δ ∧
      ∀ l, observedEntropy (Dobs l) (densLaw q) (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
        ENNReal.ofReal (1 - γ) *
            observedEntropy (Dobs l) (P₀.map (scaleMap a a))
              (pushDens (phaseScale d ha.ne' ha.ne') fc) +
          ENNReal.ofReal (N * γ * Real.log (1 / γ)) + ENNReal.ofReal δ := by
  obtain ⟨gR, hgRm, hgRC, hR, hRprob, hRsym, hRmarg⟩ :=
    restored_shape ha hfc h1 hsym hgm hgC hP₀ hγ0 hγ1 hdom
  have hφc' : Continuous fun x : Pos d => φ₀ (a⁻¹ • x) := hφc.comp (continuous_const_smul _)
  obtain ⟨q, hq, hqsym, hqmarg, hE, hT, hK, hF1, hF2, hO⟩ :=
    smooth_for_N_obs hs0 (isCcProbDensity_f₀ ha hfc) h1 hgRm hgRC hRprob hRsym hRmarg _ hEi hφc'
      (fun x => hφb _) Dobs hDm hδ
  rw [← hR] at hRprob hE hT hK hF1 hF2 hO
  have hf₀ := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ ha hfc)
  have hpr : IsProbabilityMeasure (P₀.map (scaleMap a a)) := inferInstance
  have hdom' := hdom_map_scale ha hfc.1.continuous.measurable h1 P₀ _ hdom
  refine ⟨q, hq, hqsym, hqmarg, hRprob, hE, hT, hK, hF1, hF2, fun l => (hO l).trans ?_⟩
  gcongr
  exact observedEntropy_restoreQ_le h1 hf₀ (hDm l) (P₀.map (scaleMap a a)) hγ0 hγ1 hdom'

end KineticRiesz.Impl.LaneG.Round
