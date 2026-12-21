module
public import KineticRiesz.Impl.LaneA.WeakForceRoll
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

theorem TrialFlow.delivered_gap {δ : ℝ} (h : TrialFlow T F Y) (h' : TrialFlow T G Y')
    (hδ : 0 ≤ δ) (hB : 1 ≤ B) (hT : B*T ≤ 1/2) (hF : Trial T B M F) (hG : Trial T B M G)
    (he : ∀ u ∈ Icc 0 T,∀ x,‖F u x-G u x‖ ≤ δ)
    (hw : IsAdmissibleWeight w) (hj : ShearWindow w H J) (hJ : 1 ≤ J) (hs : S ∈ Icc 0 H)
    (hC : 0 ≤ C) (hg : Seed S C D w g) (ht : t ∈ Icc 0 T) (z : Z d) :
    |delivered Y g t z-delivered Y' g t z| ≤
      C * (J * shearWeight w (S+t) z) * (2*T*δ) := by
  let a : Z d := (z.1-t • z.2,z.2)
  have hmem : segment ℝ (Y' t 0 z) (Y t 0 z) ⊆ closedBall a 1 :=
    (convex_closedBall a (1:ℝ)).segment_subset
      (mem_closedBall.mpr (by rw [dist_eq_norm];exact h'.free hB hT hG ht z))
      (mem_closedBall.mpr (by rw [dist_eq_norm];exact h.free hB hT hF ht z))
  have h2 (v) (hv : v ∈ segment ℝ (Y' t 0 z) (Y t 0 z)) :
      ‖fderiv ℝ g v‖ ≤ C * (J * shearWeight w (S+t) z) := by
    apply (hg.grad v).trans
    rw [← shear_free]
    exact mul_le_mul_of_nonneg_left (hj S hs (by
      rw [← dist_eq_norm];exact (mem_closedBall.mp (hmem hv)).trans (by norm_num))) hC
  have h1 := (convex_segment (Y' t 0 z) (Y t 0 z)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => hg.reg.differentiable one_ne_zero v) h2
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h.gap h' hδ hB hT hF he ht z)
    (mul_nonneg hC (mul_nonneg (zero_le_one.trans hJ) (hw.1 _).le)))


theorem force_diff {A : ℝ} {g' : Z d → ℝ}
    (hMint : Budget N w K) (hA : 0 ≤ A)
    (hi : ∀ x, Integrable (fun p : Phase d => g p • K (x - p.1)))
    (hi' : ∀ x, Integrable (fun p : Phase d => g' p • K (x - p.1)))
    (hd : ∀ z,|g z-g' z| ≤ A * shearWeight w S z) (x : E d) :
    ‖vlasovForce K g x - vlasovForce K g' x‖ ≤ A * N := by
  have hmp : MeasurePreserving (fun q : Phase d => ((x - q.1,q.2) : Phase d)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)
  have hemb : MeasurableEmbedding (fun q : Phase d => ((x - q.1,q.2) : Phase d)) :=
    ((Homeomorph.subLeft x).prodCongr (Homeomorph.refl (Pos d))).measurableEmbedding
  rw [vlasovForce,vlasovForce,← integral_sub (hi x) (hi' x),← hmp.integral_comp hemb]
  apply le_trans (norm_integral_le_of_norm_le ((hMint S x).1.const_mul A) ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hMint S x).2 hA
  · filter_upwards with q
    simp only [sub_sub_cancel,← sub_smul,norm_smul,Real.norm_eq_abs,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)

end KineticRiesz.Impl.LaneA.WeakEnvelope
