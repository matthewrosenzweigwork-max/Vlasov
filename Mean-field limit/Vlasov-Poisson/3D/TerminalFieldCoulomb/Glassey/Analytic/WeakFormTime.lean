import Mathlib
import TerminalFieldCoulomb.Glassey.Analytic.FieldC1
import TerminalFieldCoulomb.Glassey.Analytic.PhaseIBP

/-!
# Weak form of the Vlasov equation and its time-integrated version (supporting estimate `g_energy`)

For `u` with `IsC1Bounded u T R` solving the frozen-form equation on `[0,T]`
(`∂ₜu + dₓu·v + dᵥu·(c K*ρ) = 0`, `fderivWithin` on `[0,∞) × ℝ⁶`) and every `ψ ∈ C¹(Phase)`:
* `weak_form`: `∫ ψ ∂ₜu(t) = ∫ (v·∇ₓψ + E·∇ᵥψ) u(t)` (justifies Glassey (4.11), (4.14));
* `integrated_weak_form`: `∫ ψ (u(t) - u(s)) = ∫ₛᵗ ∫ ψ ∂ₜu(τ) dτ` for `0 ≤ s ≤ t ≤ T`.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb

local instance : ContinuousSMul ℝ Phase := IsBoundedSMul.continuousSMul

/-- The time derivative `∂ₜu(τ, z) = dJ(τ,z)(1,0)`. -/
noncomputable def tderiv (u : ℝ → Phase → ℝ) (τ : ℝ) (z : Phase) : ℝ := jointDeriv u (τ, z) (1, 0)

theorem jointDeriv_one_apply (u : ℝ → Phase → ℝ) (τ : ℝ) (z w : Phase) :
    jointDeriv u (τ, z) (1, w) = tderiv u τ z + sliceDeriv u τ z w := by
  have : ((1 : ℝ), w) = ((1 : ℝ), (0 : Phase)) + (0, w) := by simp
  rw [this, map_add]; rfl

section Weak

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

theorem fderiv_slice_eq (hu : ContDiffOn ℝ 1 (jointOf u) halfSpace) {t : ℝ} (ht : 0 ≤ t) (z : Phase) :
    fderiv ℝ (u t) z = sliceDeriv u t z :=
  (hasFDerivAt_slice hu ht z).fderiv

theorem contDiff_slice (hu : ContDiffOn ℝ 1 (jointOf u) halfSpace) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 1 (u t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_slice hu ht z).differentiableAt, ?_⟩
  have : fderiv ℝ (u t) = fun z => sliceDeriv u t z := funext (fderiv_slice_eq hu ht)
  rw [this]
  have hc := continuousOn_sliceDeriv hu
  exact hc.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ _⟩)

theorem hasCompactSupport_slice (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasCompactSupport (u t) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phase) (2 * R)) (fun z hz =>
    eq_zero_of_norm_gt h ht (by simpa using hz))

/-- The equation in the frozen form, as stated for `[0,T]`. -/
def VlasovEqOn (c : ℝ) (u : ℝ → Phase → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x v, fderivWithin ℝ (fun p : ℝ × Phase => u p.1 p.2) (Ici 0 ×ˢ univ)
    (t, phase x v) (1, phase v (c • coulombField u t x)) = 0

theorem tderiv_eq_neg {c : ℝ} (hpde : VlasovEqOn c u T) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    tderiv u t z = -sliceDeriv u t z (phase (Phase.vel z) (c • coulombField u t (Phase.pos z))) := by
  have h0 := hpde t ht (Phase.pos z) (Phase.vel z)
  have hz : phase (Phase.pos z) (Phase.vel z) = z := rfl
  rw [hz] at h0
  have h1 : jointDeriv u (t, z) (1, phase (Phase.vel z) (c • coulombField u t (Phase.pos z))) = 0 := h0
  rw [jointDeriv_one_apply] at h1
  linarith

theorem continuous_field (h : IsC1Bounded u T R) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (coulombField u t) := by
  obtain ⟨DE, hDE, -⟩ := exists_hasFDerivAt_coulombField h hT
  exact continuous_iff_continuousAt.mpr (fun x => (hDE t ht x).continuousAt)

theorem tderiv_eq_zero_of_norm_gt {c : ℝ} (h : IsC1Bounded u T R) (hpde : VlasovEqOn c u T) {t : ℝ}
    (ht : t ∈ Icc 0 T) {z : Phase} (hz : 2 * R < ‖z‖) : tderiv u t z = 0 := by
  rw [tderiv_eq_neg hpde ht, sliceDeriv_eq_zero_of_norm_gt h ht hz]; simp

/-- **Weak form** of the Vlasov equation on `[0,T]` for `C¹` test functions `ψ`. -/
theorem weak_form {c : ℝ} (h : IsC1Bounded u T R) (hT : 0 ≤ T) (hpde : VlasovEqOn c u T)
    {ψ : Phase → ℝ} (hψ : ContDiff ℝ 1 ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ z, ψ z * tderiv u t z =
      ∫ z, fderiv ℝ ψ z (phase (Phase.vel z) (c • coulombField u t (Phase.pos z))) * u t z := by
  have hg := contDiff_slice h.contDiffOn ht.1
  have hE : Continuous (fun x => c • coulombField u t x) := (continuous_field h hT ht).const_smul c
  have key := phase_ibp (ψ := ψ) (g := u t) (E := fun x => c • coulombField u t x) hψ hg
    (hasCompactSupport_slice h ht) hE
  have e : ∀ z, ψ z * tderiv u t z =
      -(ψ z * fderiv ℝ (u t) z (phase (Phase.vel z) (c • coulombField u t (Phase.pos z)))) := by
    intro z
    rw [tderiv_eq_neg hpde ht z, fderiv_slice_eq h.contDiffOn ht.1]; ring
  simp_rw [e]
  rw [integral_neg, key, neg_neg]

end Weak

section Integrated

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

theorem exists_tderiv_bound {c : ℝ} (h : IsC1Bounded u T R) (hpde : VlasovEqOn c u T) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z, |tderiv u t z| ≤ C := by
  set K : Set (ℝ × Phase) := Icc 0 T ×ˢ closedBall (0 : Phase) (2 * R) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKs : K ⊆ halfSpace := fun p hp => ⟨hp.1.1, mem_univ _⟩
  have hc : ContinuousOn (fun p : ℝ × Phase => tderiv u p.1 p.2) K :=
    (((continuousOn_jointDeriv h.contDiffOn).mono hKs).clm_apply continuousOn_const)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hc
  refine ⟨max C 0, fun t ht z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2 * R
  · have := hC (t, z) ⟨ht, by simpa using hz⟩
    exact (by simpa [Real.norm_eq_abs] using this : |tderiv u t z| ≤ C).trans (le_max_left _ _)
  · rw [tderiv_eq_zero_of_norm_gt h hpde ht (not_le.mp hz)]; simp

theorem sub_eq_integral_tderiv (hu : ContDiffOn ℝ 1 (jointOf u) halfSpace) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (z : Phase) : u t z - u s z = ∫ τ in s..t, tderiv u τ z := by
  have hmaps : MapsTo (fun τ : ℝ => (τ, z)) (Icc s t) halfSpace :=
    fun τ hτ => ⟨le_trans hs hτ.1, mem_univ _⟩
  have hcont : ContinuousOn (fun τ => u τ z) (Icc s t) :=
    hu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  have hct : ContinuousOn (fun τ => tderiv u τ z) (Icc s t) :=
    ((continuousOn_jointDeriv hu).comp (continuous_id.prodMk continuous_const).continuousOn
      hmaps).clm_apply continuousOn_const
  have hd : ∀ τ ∈ Ioo s t, HasDerivWithinAt (fun τ => u τ z) (tderiv u τ z) (Ioi τ) τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := le_trans hs hτ.1.le
    have hdiff : DifferentiableWithinAt ℝ (jointOf u) halfSpace (τ, z) :=
      (hu.differentiableOn one_ne_zero) _ (show (τ, z) ∈ halfSpace from ⟨hτ0, mem_univ _⟩)
    have h1 := hdiff.hasFDerivWithinAt
    have h2 : HasDerivAt (fun τ' : ℝ => (τ', z)) ((1 : ℝ), (0 : Phase)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ z)
    exact h1.comp_hasDerivWithinAt τ h2.hasDerivWithinAt
      (fun τ' hτ' => (show (τ', z) ∈ halfSpace from ⟨le_trans hτ0 (le_of_lt hτ'), mem_univ _⟩))
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcont hd
    (hct.intervalIntegrable_of_Icc hst)
  rw [this]

/-- **Time-integrated weak form**: for `0 ≤ s ≤ t ≤ T` and continuous `ψ`,
`∫ ψ (u(t) - u(s)) = ∫ₛᵗ ∫ ψ ∂ₜu(τ) dτ`. -/
theorem integrated_weak_form {c : ℝ} (h : IsC1Bounded u T R) (hpde : VlasovEqOn c u T)
    {ψ : Phase → ℝ} (hψ : Continuous ψ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫ z, ψ z * (u t z - u s z) = ∫ τ in s..t, ∫ z, ψ z * tderiv u τ z := by
  have hsub : ∀ τ ∈ Icc s t, τ ∈ Icc 0 T := fun τ hτ => ⟨le_trans hs hτ.1, le_trans hτ.2 htT⟩
  have step1 : ∫ z, ψ z * (u t z - u s z) = ∫ z, ∫ τ in s..t, ψ z * tderiv u τ z := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    beta_reduce
    rw [intervalIntegral.integral_const_mul, ← sub_eq_integral_tderiv h.contDiffOn hs hst]
  rw [step1]
  symm
  refine intervalIntegral_integral_swap (f := fun τ z => ψ z * tderiv u τ z) ?_
  -- integrability on `(volume.restrict (uIoc s t)).prod volume`
  obtain ⟨C, hC⟩ := exists_tderiv_bound h hpde
  obtain ⟨Cψ, hCψ⟩ := (isCompact_closedBall (0 : Phase) (2 * R)).exists_bound_of_continuousOn
    hψ.continuousOn
  set K0 : Set Phase := closedBall (0 : Phase) (2 * R) with hK0
  set M : ℝ := |Cψ| * |C| with hM
  have hI : uIoc s t = Ioc s t := uIoc_of_le hst
  have hprod : (volume.restrict (uIoc s t)).prod (volume : Measure Phase) =
      ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict (Ioc s t ×ˢ univ) := by
    have := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure Phase))
      (Ioc s t) univ
    rw [Measure.restrict_univ] at this
    rw [hI]; exact this
  have hb : Integrable (fun p : ℝ × Phase => (1 : ℝ) * K0.indicator (fun _ => M) p.2)
      ((volume.restrict (uIoc s t)).prod (volume : Measure Phase)) := by
    refine Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := K0.indicator (fun _ => M)) ?_ ?_
    · rw [hI]; exact integrable_const _
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
  refine hb.mono' ?_ ?_
  · rw [hprod]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod MeasurableSet.univ)
    have hsub' : Ioc s t ×ˢ (univ : Set Phase) ⊆ halfSpace :=
      fun p hp => ⟨le_trans hs hp.1.1.le, mem_univ _⟩
    exact (hψ.comp continuous_snd).continuousOn.mul
      (((continuousOn_jointDeriv h.contDiffOn).mono hsub').clm_apply continuousOn_const)
  · rw [hprod]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ) (fun p hp => ?_)
    have hτ : p.1 ∈ Icc 0 T := hsub p.1 ⟨hp.1.1.le, hp.1.2⟩
    show ‖ψ p.2 * tderiv u p.1 p.2‖ ≤ 1 * K0.indicator (fun _ => M) p.2
    by_cases hz : ‖p.2‖ ≤ 2 * R
    · rw [Set.indicator_of_mem (show p.2 ∈ K0 from by rw [hK0, mem_closedBall_zero_iff]; exact hz), one_mul, norm_mul]
      have h1 : ‖ψ p.2‖ ≤ |Cψ| := by
        have := hCψ p.2 (by rw [hK0, mem_closedBall_zero_iff]; exact hz)
        exact this.trans (le_abs_self _)
      have h2 : ‖tderiv u p.1 p.2‖ ≤ |C| := by
        rw [Real.norm_eq_abs]; exact (hC p.1 hτ p.2).trans (le_abs_self _)
      exact mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
    · rw [tderiv_eq_zero_of_norm_gt h hpde hτ (not_le.mp hz)]
      simp only [mul_zero, norm_zero, one_mul]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _

end Integrated

end TerminalFieldCoulomb.Glassey.Analytic
