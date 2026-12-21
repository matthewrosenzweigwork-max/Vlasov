module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FilledSmooth
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF InformationTheory
open KineticRiesz.LaneG (IsCcProbDensity densLaw)
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Round KineticRiesz.LaneG.Scaling
open scoped ENNReal
variable {d N L : ℕ}

theorem witness_for_N_observed_filled {s : ℝ} (hs0 : 0 ≤ s) {a : ℝ} (ha : 0 < a)
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) (hN : 1 ≤ N) (P₀ : Measure (Config d N))
    [IsProbabilityMeasure P₀] (hSym : IsSymmetric P₀) {g : Config d N → ℝ} (hgm : Measurable g)
    {C : ℝ} (hgC : ∀ Z, g Z ∈ Icc 0 C)
    (hEq : P₀ = (prodLaw fc N).withDensity fun Z => ENNReal.ofReal (g Z))
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (hdom : (ENNReal.ofReal (1-γ) • P₀).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas fc)
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφ01 : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    (Dobs : Fin L → Phase d → Phase d) (hDm : ∀ l, Measurable (Dobs l))
    {V : Config d N → ℝ≥0∞} (hVm : Measurable V)
    (hVi : (∫⁻ Z, V Z ∂prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≠ ∞)
    (hEi : Integrable (fun Z : Config d N =>
      |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|)
      (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N)) :
    let f := pushDens (phaseScale d ha.ne' ha.ne') fc
    let P := prodLaw f N
    let S := P₀.map (scaleMap a a)
    let R := restoreQ hN f (ENNReal.ofReal (1-γ) • S) γ
    let Ψ := fun x : Pos d => φ₀ (a⁻¹ • x)
    ∃ q : Config d N → ℝ,
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧ (∀ i, (densLaw q).map (fun Z => Z i) = densMeas f) ∧
      (∃ c : ℝ≥0∞, c ≠ ∞ ∧ densLaw q ≤ c • P) ∧ IsProbabilityMeasure R ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂densLaw q) ≤
        (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂R) + ENNReal.ofReal δ ∧
      (∫⁻ Z, ENNReal.ofReal (c9Test s Ψ ⟨0,hN⟩ Z) ∂densLaw q) ≤
        (∫⁻ Z, ENNReal.ofReal (c9Test s Ψ ⟨0,hN⟩ Z) ∂R) + ENNReal.ofReal δ ∧
      (∀ k n (e : k+n = N), klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) ≤
        klDiv (marg k n (e ▸ R)) (prodLaw f k) + ENNReal.ofReal δ) ∧
      (∀ l, observedEntropy (Dobs l) (densLaw q) f ≤ ENNReal.ofReal (1-γ) *
        observedEntropy (Dobs l) S f + ENNReal.ofReal (N*γ*Real.log (1/γ)) + ENNReal.ofReal δ) ∧
      ∀ l, (∫⁻ Z, V Z ∂fillLaw P (fun Z i => Dobs l (Z i)) (densLaw q)) ≤
        (∫⁻ Z, V Z ∂fillLaw P (fun Z i => Dobs l (Z i)) R) + ENNReal.ofReal δ := by
  intro f P S R Ψ
  have hfCC : IsCcProbDensity f := isCcProbDensity_f₀ ha hfc
  have hf₀ := isProbDensity_of_isCcProbDensity hfCC
  have HP : IsProbabilityMeasure P := LaneE.prodLaw_isProbabilityMeasure hf₀ N
  obtain ⟨gR,hgRm,hgRC,hR,hRprob,hRs,hRm⟩ := restored_shape ha hfc hN hSym hgm hgC hEq hγ0 hγ1 hdom
  have hφc' : Continuous Ψ := hφc.comp (continuous_const_smul _)
  have hφ01' (x : Pos d) : 0 ≤ Ψ x ∧ Ψ x ≤ 1 := hφ01 _
  let Fs : Fin 2 → Config d N → ℝ :=
    ![fun Z => |particleEnergy s Z-vlasovEnergy s f|,c9Test s Ψ ⟨0,hN⟩]
  have hF0 (i : Fin 2) (Z : Config d N) : 0 ≤ Fs i Z := by
    fin_cases i
    · exact abs_nonneg _
    · exact (c9Test_mem hφ01' _ _).1
  have hFm (i : Fin 2) : Measurable (Fs i) := by
    fin_cases i
    · exact continuous_abs.measurable.comp ((measurable_particleEnergy s).sub_const _)
    · exact measurable_c9Test hs0 hφc' _
  have hFi (i : Fin 2) : Integrable (Fs i) P := by
    fin_cases i
    · exact hEi
    · exact Integrable.of_bound (hFm 1).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
        have hh := c9Test_mem hφ01' (s := s) ⟨0,hN⟩ Z
        change ‖c9Test s Ψ ⟨0,hN⟩ Z‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
        exact hh.2)
  have hpr : IsProbabilityMeasure S := inferInstance
  have hdom' := hdom_map_scale ha hfc.1.continuous.measurable hN P₀ _ hdom
  obtain ⟨q,h,hq,hqs,hqm,hQeq,hhm,hhC,hTests,hKL,hO,hV⟩ := smooth_with_filled_observations
    hfCC hgRm hgRC hRprob hRs hRm Fs hF0 hFm hFi Dobs hDm hVm hVi hδ
  rw [← hR] at hRprob hTests hKL hO hV
  refine ⟨q,hq,hqs,hqm,?_,hRprob,hTests 0,hTests 1,hKL,?_,hV⟩
  · refine ⟨ENNReal.ofReal ((1-γ)*C + γ*γ⁻¹ ^ N),ENNReal.ofReal_ne_top,?_⟩
    rw [hQeq,← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun Z => ENNReal.ofReal_le_ofReal (hhC Z).2)
  · intro l
    refine (hO l).trans ?_
    gcongr
    exact observedEntropy_restoreQ_le hN hf₀ (hDm l) S hγ0 hγ1 hdom'

end KineticRiesz.Impl.LaneH.GibbsUltra
