module

public import KineticRiesz.Impl.LaneH.GibbsUltra.SlowStatements
public import KineticRiesz.LaneE.ProdLaw
public import KineticRiesz.LaneG.FailureProduct
public import KineticRiesz.LaneG.FailureFlow
public import KineticRiesz.LaneG.FailureFcirc
public import KineticRiesz.LaneG.FailureEnergy

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open Set MeasureTheory Topology Filter InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG (densLaw timeOne)
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneH.GibbsUltra
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}

theorem prod_lawSeq {f : Phase d → ℝ} (hf : IsProbDensity f) (hfc : Continuous f) :
    lawSeq (fun _ => prodDensity f) = prodLaw f := by
  funext N
  exact densLaw_prodDens hf.1 hfc.measurable N

theorem product_isSmoothSymCompactLaw {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hsm : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (N : ℕ) :
    IsSmoothSymCompactLaw (prodDensity (N := N) f) := by
  obtain ⟨hsmooth,hcomp,hpos,hint⟩ := isCcProbDensity_prodDens hf hsm hcs N
  have hpμ := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf N
  have he : (∫⁻ Z, ENNReal.ofReal (prodDens f N Z)) = 1 := by
    have h := congrArg (fun P : Measure (Config d N) => P univ)
      (densLaw_prodDens hf.1 hsm.continuous.measurable N)
    rw [densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at h
    exact h
  have hI := (lintegral_ofReal_ne_top_iff_integrable hsmooth.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ hpos)).1 (he ▸ ENNReal.one_ne_top)
  exact ⟨hsmooth,hcomp,⟨hpos,hI,hint⟩,
    (densLaw_prodDens hf.1 hsm.continuous.measurable N).symm ▸ KineticRiesz.LaneE.prodLaw_isSymmetric hf N⟩

/-- Exact plain-product energy and collision conclusions of the th:slow alternatives. -/
theorem product_energyCond (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfc : Continuous f) (hcs : HasCompactSupport f) :
    EnergyCond s f (prodLaw f) := by
  obtain ⟨Mρ,hMρ,hρ⟩ := spatialDensityL_bdd_of_cc hfc hcs
  obtain ⟨hEn, ht⟩ := tendsto_energy_prodLaw (Or.inl ⟨hs,hsd⟩) hf hfc.measurable hMρ
    (ae_of_all _ hρ) (kineticPart_ne_top_of_cc hfc hcs) (logMoment_ne_top_of_cc hfc hcs hf.1)
  refine ⟨hEn,fun N => ?_,ht⟩
  rw [← densLaw_prodDens hf.1 hfc.measurable N]
  exact ae_iff.1 (ae_noCollision_densLaw (by omega : 1 ≤ d) (prodDens f N))

/-- The map used in the frozen th:slow statement is the actual unique particle flow
on the collision-free set; its measurability is available for all absolutely
continuous laws, not inferred from the convergence alternative. -/
theorem actual_phaseAtOne_measurable (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    {Q : (N : ℕ) → Config d N → ℝ} (N : ℕ) :
    AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N) :=
  aemeasurable_particlePath hs.le (by omega : 1 ≤ d) (Q N)

noncomputable def productTest {s : ℝ} (f₀ φ : Phase d → ℝ) (N : ℕ) : ℝ :=
  if h : 0 < N then ∫ Z, φ (phaseAtOne s Z ⟨0,h⟩) ∂(prodLaw f₀ N) else 0

theorem gap_of_productTest_not_tendsto {s : ℝ} {f₀ φ : Phase d → ℝ} {m : ℝ}
    (h : ¬ Tendsto (productTest (s := s) f₀ φ) atTop (𝓝 m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
      δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(prodLaw f₀ N)) - m| := by
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨δ,hδ,hf⟩ := h
  refine ⟨δ,hδ,(hf.and_eventually (eventually_gt_atTop 0)).mono fun N hN => ?_⟩
  refine ⟨hN.2,?_⟩
  simpa [productTest, dite_eq_left hN.2, Real.dist_eq] using hN.1

/-- Complete the compact product alternative of the frozen result from an actual
product-law discrepancy, with zero entropy for every size. This is one arm of
the manuscript's dichotomy, not an assumption of the final theorem. -/
theorem slow_part2_of_product_failure {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    {hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))}
    {f0 : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {φ : Phase d → ℝ}
    (hsm : ContDiff ℝ ∞ f0) (hcs : HasCompactSupport f0) (hp : IsProbDensity f0)
    (hsol : IsUniqueSmoothSol s f0 0 1 f)
    (hφ : ContDiff ℝ ∞ φ) (hφ01 : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1)
    (hfail : ¬ Tendsto (productTest (s := s) f0 φ) atTop (𝓝 (∫ z, φ z * f 1 z))) :
    th_slow_part2_stmt d hd s hs hsd hcase := by
  refine Or.inl ⟨f0,f,φ,hsm,hcs,hp,hsol,hφ,hφ01,fun _ _ => ?_⟩
  let Q : (N : ℕ) → Config d N → ℝ := fun _ => prodDensity f0
  have hQeq : lawSeq Q = prodLaw f0 := prod_lawSeq hp hsm.continuous
  refine ⟨Q,fun _ => rfl,product_isSmoothSymCompactLaw hp hsm hcs,?_,?_,?_,
    actual_phaseAtOne_measurable hd hs,?_⟩
  · rw [hQeq]
    exact (KineticRiesz.LaneE.initCond_prodLaw hp).2
  · rw [hQeq]
    exact product_energyCond hd hs hsd hp hsm.continuous hcs
  · rw [hQeq]
    refine Eventually.of_forall fun N => ?_
    have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hp N
    rw [klDiv_self]
    exact bot_le
  · rw [hQeq]
    exact gap_of_productTest_not_tendsto hfail

/-- The position-test product alternative of the first exact branch. -/
theorem slow_part1_of_product_failure {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    {hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)}
    {f0 : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {ψ : Pos d → ℝ}
    (hsm : ContDiff ℝ ∞ f0) (hcs : HasCompactSupport f0) (hp : IsProbDensity f0)
    (hsol : IsUniqueSmoothSol s f0 0 1 f)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hfail : ¬ Tendsto (productTest (s := s) f0 (fun z => ψ z.1)) atTop
      (𝓝 (∫ z, ψ z.1 * f 1 z))) :
    th_slow_part1_stmt d hd s hs hsd hcase := by
  refine ⟨f0,f,(fun z => ψ z.1),hsm,hcs,hp,hsol,hψ.comp contDiff_fst,
    (fun z => hψ01 z.1),⟨ψ,hψ,hψc,rfl⟩,fun _ _ => ?_⟩
  let Q : (N : ℕ) → Config d N → ℝ := fun _ => prodDensity f0
  have hQeq : lawSeq Q = prodLaw f0 := prod_lawSeq hp hsm.continuous
  refine ⟨Q,product_isSmoothSymCompactLaw hp hsm hcs,?_,?_,?_,actual_phaseAtOne_measurable hd hs,?_⟩
  · rw [hQeq]
    exact KineticRiesz.LaneE.initCond_prodLaw hp
  · rw [hQeq]
    exact product_energyCond hd hs hsd hp hsm.continuous hcs
  · rw [hQeq]
    refine Eventually.of_forall fun N => ?_
    have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hp N
    rw [klDiv_self]
    exact bot_le
  · rw [hQeq]
    exact gap_of_productTest_not_tendsto hfail

end KineticRiesz.Impl.LaneH.SlowUltra
