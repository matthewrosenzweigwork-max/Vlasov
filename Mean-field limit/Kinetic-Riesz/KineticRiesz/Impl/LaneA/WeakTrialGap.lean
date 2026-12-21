module
public import KineticRiesz.Impl.LaneA.WeakTrialFlow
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

theorem trial_gap {δ : ℝ} (hδ : 0 ≤ δ) (hB : 1 ≤ B) (hT : B*T ≤ 1/2)
    (hF : Trial T B M F) (he : ∀ u ∈ Icc 0 T,∀ x,‖F u x-G u x‖ ≤ δ)
    {γ η : ℝ → Z d}
    (hγ : ∀ u ∈ Icc 0 T,HasDerivWithinAt γ ((γ u).2,F u (γ u).1) (Icc 0 T) u)
    (hη : ∀ u ∈ Icc 0 T,HasDerivWithinAt η ((η u).2,G u (η u).1) (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) (h0 : γ t = η t) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖γ u - η u‖ ≤ 2*T*δ := by
  have hb := zero_le_one.trans hB
  let d₁ := fun r => γ r - η r
  let d₂ := fun r => ((γ r).2,F r (γ r).1) - ((η r).2,G r (η r).1)
  have hder (r) (hr : r ∈ Icc 0 T) : HasDerivWithinAt d₁ (d₂ r) (Icc 0 T) r :=
    (hγ r hr).sub (hη r hr)
  have hc : ContinuousOn (fun r => ‖d₁ r‖) (Icc 0 T) :=
    (show ContinuousOn d₁ _ from fun r hr => (hder r hr).continuousWithinAt).norm
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hc
  have hbound (r) (hr : r ∈ Icc 0 T) : ‖d₂ r‖ ≤ B * ‖d₁ v‖ + δ := by
    have hl := (phaseField_lipschitz (hF.lipschitz r)).dist_le_mul (γ r) (η r)
    rw [dist_eq_norm_sub,dist_eq_norm_sub,NNReal.coe_max,Real.coe_toNNReal _ hb,
      NNReal.coe_one,max_eq_right hB] at hl
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((η r).2,F r (η r).1) _).trans
      (add_le_add (hl.trans (mul_le_mul_of_nonneg_left (hmax hr) hb))
        (by simpa [Prod.norm_def] using he r hr (η r).1))
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound ht hv
  rw [show d₁ t = 0 from sub_eq_zero.mpr h0,sub_zero] at h
  have hm : ‖v-t‖ ≤ T := by rw [Real.norm_eq_abs,abs_le];constructor <;> linarith [hv.1,hv.2,ht.1,ht.2]
  have he' := h.trans (mul_le_mul_of_nonneg_left hm (add_nonneg (mul_nonneg hb (norm_nonneg _)) hδ))
  apply le_trans (hmax hu)
  nlinarith [mul_le_mul_of_nonneg_right hT (norm_nonneg (d₁ v))]

theorem TrialFlow.gap {δ : ℝ} (h : TrialFlow T F Y) (h' : TrialFlow T G Y')
    (hδ : 0 ≤ δ) (hB : 1 ≤ B) (hT : B*T ≤ 1/2) (hF : Trial T B M F)
    (he : ∀ u ∈ Icc 0 T,∀ x,‖F u x-G u x‖ ≤ δ)
    (ht : t ∈ Icc 0 T) (z : Z d) :
    ‖Y t 0 z - Y' t 0 z‖ ≤ 2*T*δ :=
  trial_gap hδ hB hT hF he (γ:=fun r => Y t r z) (η:=fun r => Y' t r z)
    (h.deriv z t ht) (h'.deriv z t ht) ht (by rw [h.refl t ht,h'.refl t ht])
    (left_mem_Icc.mpr (ht.1.trans ht.2))

theorem TrialFlow.free (h : TrialFlow T F Y)
    (hB : 1 ≤ B) (hT : B*T ≤ 1/2) (hF : Trial T B M F)
    (ht : t ∈ Icc 0 T) (z : Z d) :
    ‖Y t 0 z - ((z.1-t • z.2,z.2) : Z d)‖ ≤ 1 := by
  let η : ℝ → Z d := fun r => (z.1+(r-t) • z.2,z.2)
  have hη (r : ℝ) (_ : r ∈ Icc 0 T) : HasDerivWithinAt η ((η r).2,(0:E d)) (Icc 0 T) r := by
    have h' := (((hasDerivAt_id' r).sub_const t).smul_const z.2).const_add z.1
    simpa [η] using (h'.prodMk (hasDerivAt_const r z.2)).hasDerivWithinAt (s:=Icc 0 T)
  have hzero : η 0 = (z.1-t • z.2,z.2) := by simp [η, sub_eq_add_neg]
  rw [← hzero]
  apply le_trans _ (show 2*T*B ≤ 1 by linarith)
  exact trial_gap (γ:=fun r => Y t r z) (η:=η) (G:=fun _ _ => 0) (zero_le_one.trans hB)
    hB hT hF (fun u _ x => by simpa using hF.size u x) (h.deriv z t ht) hη ht
    (by simp [h.refl t ht,η]) (left_mem_Icc.mpr (ht.1.trans ht.2))

end KineticRiesz.Impl.LaneA.WeakEnvelope
