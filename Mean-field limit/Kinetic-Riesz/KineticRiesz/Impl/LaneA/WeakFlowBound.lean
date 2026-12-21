module
public import KineticRiesz.Impl.LaneA.WeakBackward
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

theorem flow_inverse_gap (hs : 0 ≤ S) (h : IsWeightedCharSol K w f₀ S f Φ)
    (hi : Function.Injective (Φ S)) (ha : IntegrableOn a₁ (Ioo 0 S)) (ha' : ∀ t,0 ≤ a₁ t)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 S),
      LipschitzWith (Real.toNNReal (a₁ t)) (vlasovForce K (f t))) (x y : Z d) :
    ‖x-y‖ ≤ Real.exp (∫ t in (0:ℝ)..S,1+a₁ t) * ‖Φ S x-Φ S y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  let v := fun t => Φ t x-Φ t y
  have hn : v S ≠ 0 := sub_ne_zero.mpr (hi.ne hxy)
  have hd : DifferentiableOn ℝ v (Icc 0 S) :=
    fun t ht => ((h.flow_ode x t ht).sub (h.flow_ode y t ht)).differentiableWithinAt
  have hb : IntegrableOn (fun t => 1+a₁ t) (Ioo 0 S) :=
    (integrableOn_const measure_Ioo_lt_top.ne).add ha
  have hh : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖deriv v t‖ ≤ (1+a₁ t) * ‖v t‖ := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht hu
    have hu' := mem_Icc_of_Ioo hu
    have hl := phaseField_lipschitz (F:=fun t => vlasovForce K (f t)) (t:=t) ht
    have hc : ((max 1 (Real.toNNReal (a₁ t)) : ℝ≥0) : ℝ) ≤ 1+a₁ t := by
      rw [NNReal.coe_max,NNReal.coe_one,Real.coe_toNNReal _ (ha' t)]
      exact max_le (le_add_of_nonneg_right (ha' _)) (le_add_of_nonneg_left zero_le_one)
    change ‖deriv ((fun u => Φ u x) - (fun u => Φ u y)) t‖ ≤ (1+a₁ t)*‖Φ t x - Φ t y‖
    rw [(((h.flow_ode x t hu').sub (h.flow_ode y t hu')).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv]
    exact (hl.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  simpa only [v,h.flow_zero] using backward_bound hs hn hd hb
    (fun t => add_nonneg zero_le_one (ha' t)) hh

theorem flow_displacement (hs : 0 ≤ S) (h : IsWeightedCharSol K w f₀ S f Φ)
    (ha : IntegrableOn a₁ (Ioo 0 S)) (ha' : ∀ t,0 ≤ a₁ t)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ∀ x, ‖vlasovForce K (f t) x‖ ≤ a₁ t)
    (z : Z d) :
    ‖((Φ S z).1-S • (Φ S z).2,(Φ S z).2)-z‖ ≤ (1+S)*(∫ t in (0:ℝ)..S,a₁ t) := by
  let X := fun t => (Φ t z).1-t • (Φ t z).2
  have h1 := fun t ht => charFlow_hasDeriv_fst h.flow_ode z (t:=t) ht
  have h2 := fun t ht => charFlow_hasDeriv_snd h.flow_ode z (t:=t) ht
  have h3 : ∀ t ∈ Icc 0 S,HasDerivWithinAt X (-(t • vlasovForce K (f t) (Φ t z).1)) (Icc 0 S) t := by
    intro t ht
    have hq := (h1 t ht).sub (((hasDerivAt_id' t).hasDerivWithinAt).smul (h2 t ht))
    rw [one_smul, add_comm (t • _), sub_add_eq_sub_sub, sub_self,zero_sub] at hq
    exact hq
  have hh := right_mem_Icc.mpr hs
  have h4 : ‖(Φ S z).2-z.2‖ ≤ ∫ t in (0:ℝ)..S,a₁ t := by
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖deriv (fun u => (Φ u z).2) t‖ ≤ a₁ t := by
      filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht hu
      rw [((h2 t (mem_Icc_of_Ioo hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv]
      exact ht _
    simpa only [h.flow_zero] using speed_trajectory (v:=fun t => (Φ t z).2)
      (fun t ht => (h2 t ht).differentiableWithinAt) ha hbound hh
  have h5 : ‖X S-z.1‖ ≤ S*(∫ t in (0:ℝ)..S,a₁ t) := by
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖deriv X t‖ ≤ S*a₁ t := by
      filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht hu
      rw [((h3 t (mem_Icc_of_Ioo hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv,
        norm_neg,norm_smul,Real.norm_of_nonneg hu.1.le]
      exact mul_le_mul hu.2.le (ht _) (norm_nonneg _) hs
    simpa only [X,h.flow_zero,zero_smul,sub_zero,intervalIntegral.integral_const_mul] using
      speed_trajectory (v:=X) (fun t ht => (h3 t ht).differentiableWithinAt) (ha.const_mul S) hbound hh
  rw [Prod.norm_def,max_le_iff,add_mul,one_mul]
  have hi : 0 ≤ ∫ t in (0:ℝ)..S,a₁ t := intervalIntegral.integral_nonneg hs (fun t _ => ha' t)
  exact ⟨h5.trans (le_add_of_nonneg_left hi),h4.trans (le_add_of_nonneg_right (mul_nonneg hs hi))⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
