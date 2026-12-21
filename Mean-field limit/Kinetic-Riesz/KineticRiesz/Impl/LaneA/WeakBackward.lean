module
public import KineticRiesz.Impl.LaneA.WeakGlue
public import KineticRiesz.Impl.LaneA.WeakLengthDeriv
public import KineticRiesz.Impl.LaneA.WeakTimeRoll
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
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

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

variable {N : ℝ}

theorem backward_speed 
    {v : ℝ → Z d}
    (hv : DifferentiableOn ℝ v (Icc 0 S))
    (hb : IntegrableOn b (Ioo 0 S))
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖deriv v t‖ ≤ b t)
    (ht : t ∈ Icc 0 S) :
    ‖v S-v t‖ ≤ ∫ u in t..S,b u := by
  have hi : IntegrableOn (deriv v) (Ioo 0 S) := hb.mono' (measurable_deriv v).aestronglyMeasurable he
  have ho : Ioo t S ⊆ Ioo 0 S := Ioo_subset_Ioo ht.1 le_rfl
  have ht' : IntervalIntegrable (deriv v) volume t S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo (f := deriv v) (b := S) (by finiteness)).mpr
        (hi.mono_set ho))
  have hd (u) (hu : u ∈ Ioo t S) : HasDerivAt v (deriv v u) u :=
    ((hv u (mem_Icc_of_Ioo (ho hu))).differentiableAt (Icc_mem_nhds (ho hu).1 hu.2)).hasDerivAt
  have hc : ContinuousOn v (Icc t S) := hv.continuousOn.mono (Icc_subset_Icc ht.1 le_rfl)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hc hd ht',
    intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hi.mono_set ho).norm
    (hb.mono_set ho) (ae_mono (Measure.restrict_mono ho le_rfl) he))

theorem backward_bound {v : ℝ → Z d} (hs : 0 ≤ S) (hne : v S ≠ 0)
    (hv : DifferentiableOn ℝ v (Icc 0 S))
    (ha : IntegrableOn a₁ (Ioo 0 S)) (ha' : ∀ t,0 ≤ a₁ t)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖deriv v t‖ ≤ a₁ t * ‖v t‖) :
    ‖v 0‖ ≤ Real.exp (∫ t in (0:ℝ)..S,a₁ t) * ‖v S‖ := by
  let b := fun t => a₁ t * ‖v t‖
  have hb : IntervalIntegrable b volume 0 S :=
    (int_oo hs ha).mul_continuousOn (by rw [uIcc_of_le hs];exact hv.continuousOn.norm)
  have hr : IntegrableOn b (Ioo 0 S) := hb.1.mono_set Ioo_subset_Ioc_self
  have ha2 : IntervalIntegrable (fun t => a₁ (S-t)) volume 0 S := by
    simpa only [sub_zero,sub_self] using ((int_oo hs ha).comp_sub_left S).symm
  have hb2 : IntervalIntegrable (fun t => b (S-t)/‖v S‖) volume 0 S := by
    simpa only [sub_zero,sub_self] using ((hb.comp_sub_left S).symm.div_const ‖v S‖)
  have hp := norm_pos_iff.mpr hne
  have h1 : ∀ t ∈ Icc 0 S,0 ≤ b (S-t)/‖v S‖ := fun t _ =>
    div_nonneg (mul_nonneg (ha' _) (norm_nonneg _)) hp.le
  have h2 (t) (ht : t ∈ Icc 0 S) : b (S-t)/‖v S‖ ≤
      a₁ (S-t) * (1 + ∫ u in (0:ℝ)..t,b (S-u)/‖v S‖) := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left,sub_zero]
    have h3 := backward_speed hv hr he
      (show S-t ∈ Icc 0 S from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
    have h4 : ‖v (S-t)‖ ≤ ‖v S‖ + ∫ u in S-t..S,b u := by
      rw [norm_sub_rev] at h3
      linarith [norm_sub_norm_le (v (S-t)) (v S)]
    unfold b
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (ha' _)
    apply (div_le_div_of_nonneg_right h4 hp.le).trans
    rw [add_div,div_self hp.ne']
  have h5 := primitive_bound hs ha2 hb2 h1 h2
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_left,sub_zero,sub_self] at h5
  have h3 := backward_speed hv hr he (left_mem_Icc.mpr hs)
  rw [norm_sub_rev] at h3
  have h4 := mul_le_mul_of_nonneg_right h5 hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h4
  linarith [norm_sub_norm_le (v 0) (v S)]

end KineticRiesz.Impl.LaneA.WeakEnvelope
