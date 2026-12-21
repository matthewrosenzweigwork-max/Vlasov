module
public import KineticRiesz.Impl.LaneA.WeakAmplitude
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

theorem int_oo {X : Type*} [NormedAddCommGroup X] {g : ℝ → X}
    (hT : 0 ≤ T) (hg : IntegrableOn g (Ioo 0 T)) :
    IntervalIntegrable g volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo (f := g) (b := T) (by finiteness)).mpr hg)

theorem ab_inc (hx : 0 ≤ t) (hy : 0 ≤ T) : Real.log (1+t) - Real.log (1+T) ≤ max 0 (t-T) := by
  rcases le_total t T with ht|ht
  · exact (sub_nonpos.mpr (Real.log_le_log (by positivity) (by linarith))).trans (le_max_left _ _)
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  apply le_trans _ (le_max_right _ _)
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  nlinarith

theorem ac_log : LipschitzOnWith 1 (fun x : ℝ => Real.log (1+x)) (Ici 0) := by
  intro t ht y hy
  rw [ENNReal.coe_one,one_mul,edist_dist,edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact (ab_inc hy ht).trans (max_le (abs_nonneg _) (by rw [abs_sub_comm];exact le_abs_self _))
  · exact (ab_inc ht hy).trans (max_le (abs_nonneg _) (le_abs_self _))

theorem primitive_bound (hT : 0 ≤ T) (ha : IntervalIntegrable a₁ volume 0 T)
    (hb : IntervalIntegrable b volume 0 T) (hb' : ∀ u ∈ Icc 0 T,0 ≤ b u)
    (he : ∀ t ∈ Icc 0 T, b t ≤ a₁ t * (1 + ∫ u in (0:ℝ)..t,b u)) :
    1 + (∫ t in (0:ℝ)..T, b t) ≤ Real.exp (∫ t in (0:ℝ)..T, a₁ t) := by
  let U := fun t => ∫ u in (0:ℝ)..t,b u
  have hn (t) (ht : t ∈ Icc 0 T) : 0 ≤ U t :=
    intervalIntegral.integral_nonneg ht.1 (fun u hu => hb' _ ⟨hu.1,hu.2.trans ht.2⟩)
  have hu : AbsolutelyContinuousOnInterval U 0 T :=
    hb.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hw := ac_log.comp_absolutelyContinuousOnInterval
    (show MapsTo U (uIcc 0 T) (Ici 0) by rw [uIcc_of_le hT];exact fun t ht => hn t ht) hu
  have hm : deriv (fun t => Real.log (1 + U t)) ≤ᵐ[volume.restrict (Icc 0 T)] a₁ := by
    filter_upwards [ae_restrict_of_ae hb.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Icc]
      with t h ht
    have hh : HasDerivAt U (b t) t := h (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
    have h₀ : 0 < 1 + U t := by linarith [hn t ht]
    rw [((hh.const_add 1).log h₀.ne').deriv]
    exact (div_le_iff₀ h₀).mpr (he t ht)
  have hi := intervalIntegral.integral_mono_ae_restrict hT hw.intervalIntegrable_deriv ha hm
  rw [hw.integral_deriv_eq_sub] at hi
  simp only [Function.comp_apply,U,intervalIntegral.integral_same,add_zero,Real.log_one,sub_zero] at hi
  have h₀ : 0 < 1 + U T := by linarith [hn T (right_mem_Icc.mpr hT)]
  exact (Real.log_le_iff_le_exp h₀).mp hi

end KineticRiesz.Impl.LaneA.WeakEnvelope
