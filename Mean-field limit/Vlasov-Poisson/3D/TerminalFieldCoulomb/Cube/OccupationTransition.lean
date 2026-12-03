import Mathlib
import TerminalFieldCoulomb.Cube.OccupationTailGen
import TerminalFieldCoulomb.Prescribed.PresBochner

/-!
# Occupation after propagation: the test function `U = P_{s,t}[θ_a(x - ·)]` (supporting estimate `cube_occupation`)

Source (the corresponding source passage--the corresponding source passage): for `U = P_{s,t}[φ_a(x - ·)]`, "positivity, the bounded spatial density of the
pushed-forward dual weight, and the unit mass of `φ_a` give `‖U‖_∞ ≤ M_a = C₀ a^{-3}` and
`‖U‖_{L¹(σ)} ≤ C`".

Transition used: `P_{s,t}` is the prescribed transition `presTransition` of the field `E` with velocity
diffusion `ν` (the corresponding source passage: "the transition operator of the prescribed process" for `E`; the corresponding source passage "the prescribed
transition operator `P_{s,t}` for `E` with velocity diffusion `ν`"; the corresponding source passage "independent prescribed-flow
expectations", with the same `E`).  It is the same `E` as in the auxiliary drift, so the later
`cube_riesz_repr` (the corresponding source passage--the corresponding source passage) uses the same transition for the terminal position `Y_t^i`.  The
Brownian motion is any independent standard Brownian motion `B'` on a separate probability space.

* `occ_transition_bounds`: `U` is measurable, `0 ≤ U ≤ C₀ a^{-3}` and `∫ U σ ≤ C` where `C` is the
  supremum of the real spatial marginal `η` of the evolved weight `σ` (`pres_flow_volume_weight_bochner`).
-/

namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey

universe v

/-- The occupation test function `U(z) = P_{s,t}[θ_a(x - ·)](z)` on the marked phase carrier. -/
noncomputable def occU {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (B' : ℝ≥0 → Ω' → Space)
    (ν : ℝ) (E : ℝ → Space → Space) (s t : ℝ) (θ : Space → ℝ) (a : ℝ) (x : Space)
    (z : Phase1) : ℝ :=
  presTransition P' B' ν E s t (fun w => mollScale θ a (x - w.pos)) (WithLp.toLp 2 z)

/-- **Bounds for `U = P_{s,t}[θ_a(x - ·)]`** (the corresponding source passage--the corresponding source passage).  `C` is the supremum of the marginal `η`
from `pres_flow_volume_weight_bochner`. -/
theorem occ_transition_bounds (T ME : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω')
      [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space), IsBrownian3 P' B' → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ ME) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ {θ : Space → ℝ}, IsRadialMollifier θ → ∀ {C0 : ℝ}, (∀ y, θ y ≤ C0) → ∀ {a : ℝ}, 0 < a →
      ∀ x : Space,
        Measurable (occU P' B' ν E s t θ a x) ∧ (∀ z, 0 ≤ occU P' B' ν E s t θ a x z) ∧
        (∀ z, occU P' B' ν E s t θ a x z ≤ C0 / a ^ 3) ∧
        ∫⁻ z, ENNReal.ofReal (occU P' B' ν E s t θ a x z) * ENNReal.ofReal (occSigma z) ≤
          ENNReal.ofReal C := by
  obtain ⟨C, hC0, h⟩ := pres_flow_volume_weight_bochner.{v} T ME
  refine ⟨C, hC0, fun {Ω'} _ P' _ B' hB ν hν E DE hE hM s t hs hst htT θ hθ C0 hθC a ha x => ?_⟩
  obtain ⟨η, hηm, hη0, hηC, hηi, -, hid, -⟩ := h P' B' hB ν hν E DE hE hM s t hs hst htT
  have hE' : IsLipSpaceField E := hE.toIsLipSpaceField
  set φ : Space → ℝ := fun y => mollScale θ a (x - y) with hφ
  have hφm : Measurable φ :=
    ((hθ.continuous_mollScale a).measurable).comp (measurable_const.sub measurable_id)
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => hθ.mollScale_nonneg ha _
  have hφi : Integrable φ := (hθ.integrable_mollScale ha).comp_sub_left x
  have hφ1 : ∫ y, φ y = 1 := by
    simp only [hφ]
    rw [integral_sub_left_eq_self (fun y => mollScale θ a y) volume x, hθ.integral_mollScale ha]
  have hηφ : Integrable (fun y => η y * φ y) := by
    refine (hφi.const_mul C).mono' (hηm.aestronglyMeasurable.mul hφm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hη0 y), abs_of_nonneg (hφ0 y)]
    exact mul_le_mul_of_nonneg_right (hηC y) (hφ0 y)
  obtain ⟨hint, heq⟩ := hid φ hφm hφ0 hηφ
  have hLm := (presTransition_pos_eq (P := P') (ν := ν) hB.1 hB.ae_continuous hE' s t hφm hφ0)
  have hC0nn : 0 ≤ C0 := (hθ.nonneg 0).trans (hθC 0)
  have hφM : ∀ y, φ y ≤ C0 / a ^ 3 := by
    intro y
    simp only [hφ, mollScale]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hθC _) (by positivity)
  have hpt0 : ∀ z : Phase, 0 ≤ presTransition P' B' ν E s t (fun w => φ w.pos) z :=
    fun z => integral_nonneg fun ω => hφ0 _
  have hptm : Measurable fun z : Phase => presTransition P' B' ν E s t (fun w => φ w.pos) z := by
    have : (fun z : Phase => presTransition P' B' ν E s t (fun w => φ w.pos) z) = fun z =>
        (∫⁻ ω, ENNReal.ofReal (φ (presFlow E (noisePath B' ν ω) s z t).pos) ∂P').toReal :=
      funext fun z => hLm.2 z
    rw [this]
    exact ENNReal.measurable_toReal.comp hLm.1
  have hUdef : ∀ z : Phase1, occU P' B' ν E s t θ a x z =
      presTransition P' B' ν E s t (fun w => φ w.pos) (WithLp.toLp 2 z) := fun z => rfl
  refine ⟨?_, fun z => ?_, fun z => ?_, ?_⟩
  · have : occU P' B' ν E s t θ a x = fun z : Phase1 =>
        presTransition P' B' ν E s t (fun w => φ w.pos) (WithLp.toLp 2 z) := funext hUdef
    rw [this]
    exact hptm.comp (WithLp.measurable_toLp 2 _)
  · rw [hUdef]; exact hpt0 _
  · rw [hUdef]
    unfold presTransition
    by_cases hi : Integrable (fun ω => φ (presFlow E (noisePath B' ν ω) s (WithLp.toLp 2 z) t).pos) P'
    · calc _ ≤ ∫ ω, C0 / a ^ 3 ∂P' := integral_mono hi (integrable_const _) fun ω => hφM _
        _ = C0 / a ^ 3 := by simp
    · rw [integral_undef hi]; positivity
  · have hF : Measurable fun z : Phase => ENNReal.ofReal (presTransition P' B' ν E s t (fun w => φ w.pos) z) *
        ENNReal.ofReal (presWeight z) :=
      (ENNReal.measurable_ofReal.comp hptm).mul
        (ENNReal.measurable_ofReal.comp continuous_presWeight.measurable)
    have hmp := WithLp.volume_preserving_toLp Space Space
    have h1 : ∫⁻ z : Phase1, ENNReal.ofReal (occU P' B' ν E s t θ a x z) * ENNReal.ofReal (occSigma z) =
        ∫⁻ z : Phase, ENNReal.ofReal (presTransition P' B' ν E s t (fun w => φ w.pos) z) *
          ENNReal.ofReal (presWeight z) := by
      rw [← hmp.lintegral_comp hF]; rfl
    rw [h1]
    have h2 : ∫⁻ z : Phase, ENNReal.ofReal (presTransition P' B' ν E s t (fun w => φ w.pos) z) *
          ENNReal.ofReal (presWeight z) =
        ENNReal.ofReal (∫ z, presWeight z * presTransition P' B' ν E s t (fun w => φ w.pos) z) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z => mul_nonneg (presWeight_nonneg z) (hpt0 z))]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul (presWeight_nonneg z), mul_comm]
    rw [h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [heq]
    calc ∫ y, η y * φ y ≤ ∫ y, C * φ y :=
          integral_mono hηφ (hφi.const_mul C) fun y => mul_le_mul_of_nonneg_right (hηC y) (hφ0 y)
      _ = C := by rw [integral_const_mul, hφ1, mul_one]

end TerminalFieldCoulomb.Cube
