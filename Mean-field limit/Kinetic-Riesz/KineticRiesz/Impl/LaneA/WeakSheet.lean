module
public import KineticRiesz.Impl.LaneA.WeakFieldCost
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

def sheet (w : Z d → ℝ) (R : ℝ) (v : E d) (z : Z d) :=
  if dist v z.2 < R then ENNReal.ofReal (w z) else 0

theorem sheet_local (hw : IsAdmissibleWeight w) {A : ℝ}
    (ha : ∀ z, f₀ z ≤ A * w z) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ R : ℝ, ∀ z : Z d, ∀ v : E d, ‖v-z.2‖ ≤ R-1 →
      ENNReal.ofReal (f₀ z) ≤ D * ∫⁻ y, sheet w R v y := by
  obtain ⟨C,hC⟩ := weight_local_comparison hw
  have : (volume : Measure (Z d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let β : ℝ≥0∞ := volume (ball (0 : Z d) 1)
  have hb : β ≠ 0 := (measure_ball_pos volume (0 : Z d) one_pos).ne'
  have ht : β ≠ ⊤ := measure_ball_lt_top.ne
  let B := ENNReal.ofReal (A * Real.exp C)
  have hB : B ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨B * β⁻¹,ENNReal.mul_ne_top hB (ENNReal.inv_ne_top.mpr hb),?_⟩
  intro R z v hv
  rw [mul_right_comm,← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl ht)).mpr
  calc
    ENNReal.ofReal (f₀ z) * β = ∫⁻ _ in ball z 1, ENNReal.ofReal (f₀ z) := by
      rw [setLIntegral_const,Measure.addHaar_ball_center]
    _ ≤ ∫⁻ y in ball z 1, B * sheet w R v y := by
      apply setLIntegral_mono' measurableSet_ball
      intro y hy
      have hzy : ‖z-y‖ < 1 := by rw [← dist_eq_norm,dist_comm];exact hy
      have hyy : ‖z.2-y.2‖ < 1 :=
        (show ‖z.2-y.2‖ ≤ ‖z-y‖ by rw [Prod.norm_def];exact le_max_right ..).trans_lt hzy
      have hdist : dist v y.2 < R := by
        apply (dist_triangle v z.2 y.2).trans_lt
        rw [dist_eq_norm,dist_eq_norm];linarith
      rw [sheet,ite_eq_left hdist]
      have hA := ha z
      by_cases h : 0 ≤ A
      · have h' := hA.trans (mul_le_mul_of_nonneg_left (hC z y hzy.le) h)
        rw [← mul_assoc] at h'
        exact (ENNReal.ofReal_le_ofReal h').trans (le_of_eq (ENNReal.ofReal_mul' (hw.1 y).le))
      · rw [ENNReal.ofReal_of_nonpos (hA.trans (mul_nonpos_of_nonpos_of_nonneg
          (not_le.mp h).le (hw.1 _).le))]
        exact bot_le
    _ ≤ ∫⁻ y, B * sheet w R v y := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ hB

theorem sheet_interchange (hw : IsAdmissibleWeight w) (he : MeasurePreserving e volume volume)
    (S : Set (E d)) (hs : MeasurableSet S) (R : ℝ) :
    (∫⁻ z in (fun z => (e z).1) ⁻¹' S, ∫⁻ y, sheet w R (e z).2 y) =
      volume S * volume (ball (0 : E d) R) * ∫⁻ y, ENNReal.ofReal (w y) := by
  have hm : Measurable (Function.uncurry (fun z y => sheet w R (e z).2 y)) := by
    have hdist : Measurable (fun u : Z d × Z d => dist (e u.1).2 u.2.2) :=
      (he.measurable.comp measurable_fst).snd.dist measurable_snd.snd
    exact Measurable.ite (measurableSet_lt hdist measurable_const)
      ((hw.2.1.continuous.measurable.comp measurable_snd).ennreal_ofReal) measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hi (y : Z d) :
      (∫⁻ z in (fun z => (e z).1) ⁻¹' S,sheet w R (e z).2 y) =
      ENNReal.ofReal (w y) * (volume S * volume (ball (0 : E d) R)) := by
    let U := (fun z => (e z).2) ⁻¹' ball y.2 R
    have hu : MeasurableSet U := he.measurable.snd measurableSet_ball
    have heq : (fun z => sheet w R (e z).2 y) =
        U.indicator (fun _ => ENNReal.ofReal (w y)) := by
      funext z; unfold sheet U; simp only [indicator,mem_preimage,mem_ball]
    rw [heq,lintegral_indicator hu,setLIntegral_const,Measure.restrict_apply hu]
    have hs' : U ∩ (fun z => (e z).1) ⁻¹' S = e ⁻¹' (S ×ˢ ball y.2 R) := by
      ext z;exact and_comm
    rw [hs',he.measure_preimage (hs.prod measurableSet_ball).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod,Measure.addHaar_ball_center]
  simp_rw [hi]
  rw [lintegral_mul_const _ (hw.2.1.continuous.measurable.ennreal_ofReal),mul_comm]

end KineticRiesz.Impl.LaneA.WeakEnvelope
