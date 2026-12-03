import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.SolutionRegularity

/-!
# Clamp bridge: from the field-`C¹` fact to `IsC1SpaceField` (conditional helper)

supporting estimate `g_char_measure`, the remaining piece for actual solutions: measure preservation and
the change of variables (4.5)–(4.7) along the characteristics of a solution `u` need its
time-clamped field `clampField c u T` to be an `IsC1SpaceField`.

The analytic fact (field is `C¹` in `x` with derivative jointly continuous on `[0, T] × ℝ³`) is
owned by the analytic lane. Here it is taken as the explicit hypotheses `hDE`, `hDEc` of the
conditional helpers (suffix `_of_fieldC1`), which therefore do NOT close the node.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

/-- The clamped field is `C¹`, given the field-`C¹` fact on `[0, T]`. -/
theorem IsC1Bounded.isC1SpaceField_clampField_of_fieldC1 (h : IsC1Bounded u T R) (hT : 0 ≤ T)
    (c : ℝ) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hDE : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x)
    (hDEc : ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ)) :
    IsC1SpaceField (clampField c u T) (fun s x => c • DE (max 0 (min T s)) x) := by
  refine ⟨h.isLipSpaceField_clampField hT c, fun s x => ?_, ?_⟩
  · exact (hDE _ (clamp_mem hT s) x).const_smul c
  · have hcl : Continuous fun p : ℝ × Space => (max 0 (min T p.1), p.2) :=
      (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
    exact (hDEc.comp_continuous hcl fun p => ⟨clamp_mem hT p.1, trivial⟩).const_smul c

/-- Measure preservation of a solution's characteristic flow, given the field-`C¹` fact. -/
theorem IsC1Bounded.measurePreserving_flow_of_fieldC1 (h : IsC1Bounded u T R) (hT : 0 ≤ T)
    (c : ℝ) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hDE : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x)
    (hDEc : ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ)) (t₀ t : ℝ) :
    MeasurePreserving
      (fun z => (h.isC1SpaceField_clampField_of_fieldC1 hT c hDE hDEc).isC1Field.lip.flow t₀ z t)
      volume volume :=
  (h.isC1SpaceField_clampField_of_fieldC1 hT c hDE hDEc).measurePreserving_flow t₀ t

/-- The change of variables (4.6) along a solution's own characteristics, given the field-`C¹`
fact: for `s, t ∈ [0, T]`, `∫ u(s, ·) σ = ∫ u(t, z) σ((X, V)(s, t, z)) dz`. -/
theorem IsC1Bounded.integral_transport_of_fieldC1 (h : IsC1Bounded u T R) (hT : 0 ≤ T)
    (c : ℝ) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hDE : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x)
    (hDEc : ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    (heq : ∀ t ∈ Icc 0 T, ∀ x v, fderivWithin ℝ (fun p : ℝ × Phase => u p.1 p.2)
      (Ici 0 ×ˢ univ) (t, phase x v) (1, phase v (c • coulombField u t x)) = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (σ : Phase → ℝ) :
    ∫ y, u s y * σ y = ∫ z, u t z *
      σ ((h.isC1SpaceField_clampField_of_fieldC1 hT c hDE hDEc).isC1Field.lip.flow t z s) :=
  integral_transport h.contDiffOn (h.isC1SpaceField_clampField_of_fieldC1 hT c hDE hDEc)
    (fun r hr z => by
      have := heq r hr z.pos z.vel
      simp only [charField, clampField_of_mem hr]
      exact this) hs ht σ

end TerminalFieldCoulomb.Glassey
