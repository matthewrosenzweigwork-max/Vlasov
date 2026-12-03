import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.Phase
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Frozen.CoulombField
import TerminalFieldCoulomb.Frozen.SpatialDensity
import TerminalFieldCoulomb.Glassey.Analytic.FieldDerivative
import TerminalFieldCoulomb.Glassey.Analytic.FieldLipschitz

/-!
# `C¹`-regularity of the field of a bounded `C¹` solution density (supporting estimate `g_field_derivative`)

For `u` with `IsC1Bounded u T R` (restated verbatim from the classical lane's standing hypotheses)
we prove: the spatial density `ρ(t) = spatialDensity u t` is `C¹` with compact support, uniformly
for `t ∈ [0,T]`, and the field `coulombField u t` is Fréchet differentiable with derivative `DE t x`
jointly continuous on `[0,T] × ℝ³` (`exists_hasFDerivAt_coulombField`).
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- Local instance avoiding a costly search (used by unique-differentiability on `ℝ × Phase`). -/
local instance : ContinuousSMul ℝ Phase := IsBoundedSMul.continuousSMul

/-- Standing hypotheses on a density (restated verbatim from the classical lane):
`C¹` on `[0,∞) × ℝ⁶`, support in `‖x‖, ‖v‖ ≤ R` on `[0,T]`. -/
structure IsC1Bounded (u : ℝ → Phase → ℝ) (T R : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ici 0 ×ˢ univ)
  support : ∀ t ∈ Icc 0 T, ∀ x v, u t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R

/-- The linear homeomorphism `Space × Space ≃ Phase`, `(x,v) ↦ phase x v`. -/
noncomputable def phaseEquiv : (Space × Space) ≃L[ℝ] Phase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm

theorem phaseEquiv_apply (x v : Space) : phaseEquiv (x, v) = phase x v := rfl

theorem norm_phase_sq (x v : Space) : ‖phase x v‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
  have h := WithLp.prod_norm_eq_of_L2 (phase x v)
  rw [h, Real.sq_sqrt (by positivity)]
  rfl

theorem norm_le_norm_phase_snd (x v : Space) : ‖v‖ ≤ ‖phase x v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_phase_sq]; nlinarith [sq_nonneg ‖x‖]

theorem norm_le_norm_phase_fst (x v : Space) : ‖x‖ ≤ ‖phase x v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_phase_sq]; nlinarith [sq_nonneg ‖v‖]

theorem norm_phase_le' (x v : Space) : ‖phase x v‖ ≤ ‖x‖ + ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_phase_sq]; nlinarith [norm_nonneg x, norm_nonneg v]

/-- Derivative of `x ↦ phase x v`. -/
noncomputable def phaseDx : Space →L[ℝ] Phase :=
  (phaseEquiv : (Space × Space) →L[ℝ] Phase).comp (ContinuousLinearMap.inl ℝ Space Space)

theorem hasFDerivAt_phase_fst (v x : Space) : HasFDerivAt (fun x => phase x v) phaseDx x := by
  have h := (phaseEquiv : (Space × Space) →L[ℝ] Phase).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)
  exact h

section Slice

variable {u : ℝ → Phase → ℝ}

/-- The joint function. -/
def jointOf (u : ℝ → Phase → ℝ) : ℝ × Phase → ℝ := fun p => u p.1 p.2

/-- `[0,∞) × ℝ⁶`. -/
def halfSpace : Set (ℝ × Phase) := Ici 0 ×ˢ univ

/-- The joint derivative `J = fderivWithin G [0,∞)×ℝ⁶`. -/
noncomputable def jointDeriv (u : ℝ → Phase → ℝ) (p : ℝ × Phase) : ℝ × Phase →L[ℝ] ℝ :=
  fderivWithin ℝ (jointOf u) halfSpace p

theorem hasFDerivAt_slice (hu : ContDiffOn ℝ 1 (jointOf u) halfSpace) {t : ℝ} (ht : 0 ≤ t)
    (z : Phase) :
    HasFDerivAt (u t) ((jointDeriv u (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) z := by
  have hmem : (t, z) ∈ halfSpace := ⟨ht, mem_univ _⟩
  have hd : DifferentiableWithinAt ℝ (jointOf u) halfSpace (t, z) :=
    (hu.differentiableOn one_ne_zero) _ hmem
  have h1 : HasFDerivWithinAt (jointOf u) (jointDeriv u (t, z)) halfSpace (t, z) :=
    hd.hasFDerivWithinAt
  have h2 : HasFDerivAt (fun z : Phase => (t, z)) (ContinuousLinearMap.inr ℝ ℝ Phase) z :=
    hasFDerivAt_prodMk_right t z
  have h3 := h1.comp z h2.hasFDerivWithinAt (s := univ) (fun w _ => ⟨ht, mem_univ _⟩)
  rw [hasFDerivWithinAt_univ] at h3
  exact h3

end Slice

section Bounded

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

/-- The `z`-derivative of the time slice `u t`, expressed through the joint derivative. -/
noncomputable def sliceDeriv (u : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Phase →L[ℝ] ℝ :=
  (jointDeriv u (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)

theorem uniqueDiffOn_halfSpace : UniqueDiffOn ℝ halfSpace :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

theorem continuousOn_jointDeriv (hu : ContDiffOn ℝ 1 (jointOf u) halfSpace) :
    ContinuousOn (jointDeriv u) halfSpace :=
  hu.continuousOn_fderivWithin uniqueDiffOn_halfSpace le_rfl

theorem continuousOn_sliceDeriv (hu : ContDiffOn ℝ 1 (jointOf u) halfSpace) :
    ContinuousOn (fun p : ℝ × Phase => sliceDeriv u p.1 p.2) halfSpace := by
  have h := ((ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ Phase)).continuous.comp_continuousOn (continuousOn_jointDeriv hu)
  exact h

theorem phase_eta (z : Phase) : phase (WithLp.ofLp z).1 (WithLp.ofLp z).2 = z := rfl

theorem eq_zero_of_norm_gt (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T) {z : Phase}
    (hz : 2 * R < ‖z‖) : u t z = 0 := by
  by_contra hne
  have := h.support t ht _ _ (by rwa [phase_eta])
  have h2 := norm_phase_le' (WithLp.ofLp z).1 (WithLp.ofLp z).2
  rw [phase_eta] at h2
  linarith [this.1, this.2]

theorem sliceDeriv_eq_zero_of_norm_gt (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T)
    {z : Phase} (hz : 2 * R < ‖z‖) : sliceDeriv u t z = 0 := by
  have hd := hasFDerivAt_slice h.contDiffOn ht.1 z
  have : u t =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact eq_zero_of_norm_gt h ht hw
  have h0 : HasFDerivAt (u t) (0 : Phase →L[ℝ] ℝ) z := (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq this
  exact hd.unique h0

theorem exists_bounds (h : IsC1Bounded u T R) :
    ∃ B Mu : ℝ, 0 ≤ B ∧ 0 ≤ Mu ∧
      (∀ t ∈ Icc 0 T, ∀ z, ‖sliceDeriv u t z‖ ≤ B) ∧ (∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ Mu) := by
  set K : Set (ℝ × Phase) := Icc 0 T ×ˢ closedBall (0 : Phase) (2 * R) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKs : K ⊆ halfSpace := fun p hp => ⟨hp.1.1, mem_univ _⟩
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn ((continuousOn_sliceDeriv h.contDiffOn).mono hKs)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (h.contDiffOn.continuousOn.mono hKs)
  refine ⟨max B 0, max M 0, le_max_right _ _, le_max_right _ _, fun t ht z => ?_, fun t ht z => ?_⟩
  · by_cases hz : ‖z‖ ≤ 2 * R
    · exact (hB (t, z) ⟨ht, by simpa using hz⟩).trans (le_max_left _ _)
    · rw [sliceDeriv_eq_zero_of_norm_gt h ht (not_le.mp hz)]; simp
  · by_cases hz : ‖z‖ ≤ 2 * R
    · have := hM (t, z) ⟨ht, by simpa using hz⟩
      have h2 : |u t z| ≤ M := by simpa [jointOf, Real.norm_eq_abs] using this
      exact h2.trans (le_max_left _ _)
    · rw [eq_zero_of_norm_gt h ht (not_le.mp hz)]
      simp

end Bounded

section Density

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

theorem continuous_phase_snd (y : Space) : Continuous (fun v => phase y v) :=
  phaseEquiv.continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_phase_fst (v : Space) : Continuous (fun y => phase y v) :=
  phaseEquiv.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_slice (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (u t) :=
  continuous_iff_continuousAt.mpr (fun z => (hasFDerivAt_slice h.contDiffOn ht.1 z).continuousAt)

theorem integrable_slice (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space) :
    Integrable (fun v => u t (phase y v)) := by
  refine ((continuous_slice h ht).comp (continuous_phase_snd y)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) (fun v hv => ?_))
  by_contra hne
  exact hv (by simpa using (h.support t ht y v hne).2)

theorem density_support (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T) {y : Space}
    (hy : spatialDensity u t y ≠ 0) : ‖y‖ ≤ R := by
  by_contra hlt
  apply hy
  unfold spatialDensity
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun v => ?_))
  by_contra hne
  exact hlt (h.support t ht y v hne).1

theorem density_bound (h : IsC1Bounded u T R) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ y, |spatialDensity u t y| ≤ M := by
  obtain ⟨B, Mu, hB, hMu, -, hbd⟩ := exists_bounds h
  refine ⟨Mu * (volume (closedBall (0 : Space) R)).toReal, fun t ht y => ?_⟩
  have hint : Integrable ((closedBall (0 : Space) R).indicator (fun _ => (Mu : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have := norm_integral_le_of_norm_le hint (μ := (volume : Measure Space))
    (f := fun v => u t (phase y v))
    (Filter.Eventually.of_forall (fun v => by
      by_cases hv : v ∈ closedBall (0 : Space) R
      · rw [Set.indicator_of_mem hv]; simpa [Real.norm_eq_abs] using hbd t ht _
      · rw [Set.indicator_of_notMem hv]
        have : u t (phase y v) = 0 := by
          by_contra hne; exact hv (by simpa using (h.support t ht y v hne).2)
        rw [this]; simp))
  rw [integral_indicator measurableSet_closedBall, setIntegral_const] at this
  calc |spatialDensity u t y| = ‖∫ v, u t (phase y v)‖ := rfl
    _ ≤ _ := this
    _ = Mu * (volume (closedBall (0 : Space) R)).toReal := by
        rw [smul_eq_mul, mul_comm]; rfl

theorem density_lipschitz (h : IsC1Bounded u T R) :
    ∃ Λ : ℝ, ∀ t ∈ Icc 0 T, ∀ y y', |spatialDensity u t y - spatialDensity u t y'| ≤
      Λ * ‖y - y'‖ := by
  obtain ⟨B, Mu, hB, hMu, hsl, -⟩ := exists_bounds h
  refine ⟨B * (volume (closedBall (0 : Space) R)).toReal, fun t ht y y' => ?_⟩
  have hlip : LipschitzWith (Real.toNNReal B) (u t) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (fun z => (hasFDerivAt_slice h.contDiffOn ht.1 z).differentiableAt) (fun z => ?_)
    rw [(hasFDerivAt_slice h.contDiffOn ht.1 z).fderiv, ← NNReal.coe_le_coe, coe_nnnorm,
      Real.coe_toNNReal _ hB]
    exact hsl t ht z
  have hint : Integrable ((closedBall (0 : Space) R).indicator (fun _ => B * ‖y - y'‖)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hdiff : spatialDensity u t y - spatialDensity u t y' =
      ∫ v, (u t (phase y v) - u t (phase y' v)) := by
    unfold spatialDensity
    rw [integral_sub (integrable_slice h ht y) (integrable_slice h ht y')]
  rw [hdiff]
  have := norm_integral_le_of_norm_le hint (μ := (volume : Measure Space))
    (f := fun v => u t (phase y v) - u t (phase y' v))
    (Filter.Eventually.of_forall (fun v => by
      by_cases hv : v ∈ closedBall (0 : Space) R
      · rw [Set.indicator_of_mem hv]
        have h1 := hlip.dist_le_mul (phase y v) (phase y' v)
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hB] at h1
        have h2 : ‖phase y v - phase y' v‖ = ‖y - y'‖ := by
          have e : phase y v - phase y' v = phase (y - y') 0 := by
            simp only [phase, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
          rw [e]
          have := norm_phase_sq (y - y') 0
          simp only [norm_zero] at this
          nlinarith [norm_nonneg (phase (y - y') 0), norm_nonneg (y - y')]
        rw [h2] at h1
        simpa [Real.norm_eq_abs] using h1
      · rw [Set.indicator_of_notMem hv]
        have e1 : u t (phase y v) = 0 := by
          by_contra hne; exact hv (by simpa using (h.support t ht y v hne).2)
        have e2 : u t (phase y' v) = 0 := by
          by_contra hne; exact hv (by simpa using (h.support t ht y' v hne).2)
        rw [e1, e2]; simp))
  rw [integral_indicator measurableSet_closedBall, setIntegral_const] at this
  calc |∫ v, (u t (phase y v) - u t (phase y' v))| ≤ _ := this
    _ = B * (volume (closedBall (0 : Space) R)).toReal * ‖y - y'‖ := by
        rw [smul_eq_mul]; unfold Measure.real; ring

theorem density_continuousOn (h : IsC1Bounded u T R) :
    ContinuousOn (Function.uncurry (spatialDensity u)) (Icc 0 T ×ˢ univ) := by
  obtain ⟨B, Mu, hB, hMu, -, hbd⟩ := exists_bounds h
  have hball : Integrable ((closedBall (0 : Space) R).indicator (fun _ => (Mu : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  unfold spatialDensity Function.uncurry
  refine continuousOn_of_dominated (bound := (closedBall (0 : Space) R).indicator (fun _ => Mu))
    (F := fun (p : ℝ × Space) v => u p.1 (phase p.2 v)) ?_ ?_ hball ?_
  · intro p hp
    exact ((continuous_slice h hp.1).comp (continuous_phase_snd p.2)).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall (fun v => ?_)
    by_cases hv : v ∈ closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hv]; simpa [Real.norm_eq_abs] using hbd p.1 hp.1 _
    · rw [Set.indicator_of_notMem hv]
      have : u p.1 (phase p.2 v) = 0 := by
        by_contra hne; exact hv (by simpa using (h.support p.1 hp.1 p.2 v hne).2)
      rw [this]; simp
  · refine Filter.Eventually.of_forall (fun v => ?_)
    have hc := h.contDiffOn.continuousOn
    have hmaps : MapsTo (fun p : ℝ × Space => (p.1, phase p.2 v)) (Icc 0 T ×ˢ univ) halfSpace :=
      fun p hp => ⟨hp.1.1, mem_univ _⟩
    exact hc.comp (continuous_fst.prodMk ((continuous_phase_fst v).comp continuous_snd)).continuousOn hmaps

/-- **Field `C¹` for a bounded `C¹` solution density** (UPDATE 2 shape; supporting estimate
`g_field_derivative`). Corollary of `exists_fderiv_field_family`. -/
theorem exists_hasFDerivAt_coulombField (h : IsC1Bounded u T R) (hT : 0 ≤ T) :
    ∃ DE : ℝ → Space → Space →L[ℝ] Space,
      (∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x) ∧
      ContinuousOn (Function.uncurry DE) (Icc 0 T ×ˢ univ) := by
  obtain ⟨M, hM⟩ := density_bound h
  obtain ⟨Λ, hΛ⟩ := density_lipschitz h
  exact exists_fderiv_field_family (spatialDensity u) T R M Λ hT (density_continuousOn h)
    (fun t ht y hy => density_support h ht hy) hM hΛ

end Density

end TerminalFieldCoulomb.Glassey.Analytic
