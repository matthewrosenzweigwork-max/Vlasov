module

public import KineticRiesz.Frozen.LaneC.EasyHyp
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.LaneC.EasyR3
public import KineticRiesz.Impl.LaneC.EasyAux

/-!
# Provider for `KineticRiesz.thm_main_easy_implies_length` (quarantined until sealed)

Exports `KineticRiesz.Impl.LaneC.thm_main_easy_implies_length`. Imported only by the frozen anchor.
Single-file gate check of the whole chain: Workers/C/impl/check/ThmMainEasyCombined.lean.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC

open MeasureTheory Filter Set KineticRiesz KineticRiesz.Impl.LaneC.EasyAux
open scoped ENNReal NNReal

/-- eq:easy ⇒ eq:length (l.856-899): provider for the frozen anchor
`KineticRiesz.thm_main_easy_implies_length`. -/
theorem thm_main_easy_implies_length {d : ℕ} (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w)
    (hf₀ : EasyHyp d w f₀) : IsLengthAdmissible w f₀ := by
  obtain ⟨hreg1, hreg2⟩ := easy_regularity hw hf₀
  have hfc : Continuous f₀ := (easy_contDiff_two hw hf₀).continuous
  obtain ⟨g, hg0, hcb, hfg, a₀, C, hC, hlip, hI, hpos, h1, h2, h3⟩ :=
    EasyR3.exists_a0_of_easyHyp hw hf₀
  refine ⟨easy_isProbDensity hw hf₀, hreg1, hreg2, a₀, C, ⟨1, hlip⟩, hI, hpos,
    fun z _ => h1 z, Eventually.of_forall fun z _ => h2 z, ?_⟩
  set S : Set (Phase d) := {z | 0 < f₀ z} with hSdef
  have hSm : MeasurableSet S := (isOpen_lt continuous_const hfc).measurableSet
  have hSg : S = {z | 0 < g z} := by
    ext z; simp only [hSdef, mem_setOf_eq, hfg z]; exact mul_pos_iff_of_pos_left (hw.1 z)
  have hac : Continuous a₀ := hlip.continuous
  have hFm : Measurable fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ)) :=
    hfc.measurable.mul (hac.measurable.pow_const _)
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  have hwm : Measurable fun z => ENNReal.ofReal (w z) := hw.2.1.continuous.measurable.ennreal_ofReal
  have hwint : ∫⁻ z, ENNReal.ofReal (w z) < ⊤ := (integrable_weight hw).lintegral_lt_top
  have hT := hess_weighted_finite hw hg0 hcb
  have hpt : ∀ z ∈ S, ‖f₀ z * a₀ z ^ (-(5 / 2 : ℝ))‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (w z) + ENNReal.ofReal (w z * g z ^ (-(1 / 4 : ℝ)) *
        ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := by
    intro z hz
    have hw0 := (hw.1 z).le
    have hX : 0 ≤ g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (hg0 z) _) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.enorm_eq_ofReal (mul_nonneg (le_of_lt hz) (Real.rpow_nonneg (hI z).1 _)),
      ← ENNReal.ofReal_add hw0 (by rw [mul_assoc]; exact mul_nonneg hw0 hX),
      ← ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    refine (h3 z hz).trans (le_of_eq ?_)
    ring
  calc ∫⁻ z in S, ‖f₀ z * a₀ z ^ (-(5 / 2 : ℝ))‖ₑ
      ≤ ∫⁻ z in S, ENNReal.ofReal C * (ENNReal.ofReal (w z) + ENNReal.ofReal (w z *
          g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) :=
        setLIntegral_mono' hSm hpt
    _ = ENNReal.ofReal C * ((∫⁻ z in S, ENNReal.ofReal (w z)) + ∫⁻ z in S, ENNReal.ofReal (w z *
          g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hwm]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hwint
        · rw [hSg]; exact hT

end KineticRiesz.Impl.LaneC
