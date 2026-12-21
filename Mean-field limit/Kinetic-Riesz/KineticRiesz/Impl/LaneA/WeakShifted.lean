module
public import KineticRiesz.Impl.LaneA.WeakTrialContract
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

theorem shifted_picard_estimates (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : 1 ≤ J)
    (hN : 0 ≤ N) (hb : 8*J*C*N ≤ B) (ht : B*T ≤ 1/2) :
    ∃ M : ℝ, 0 ≤ M ∧ (2*C*J)*N ≤ B ∧
      (J*(4*D+8*C*M*T))*N+2*(2*C*J)*N ≤ M ∧
      ∀ δ : ℝ, 0 ≤ δ → C*J*(2*T*δ)*N ≤ δ/2 := by
  let M := 2*(J*4*D*N+2*(2*C*J)*N)
  have hj : 0 ≤ J := by linarith
  have hm : 0 ≤ M := by unfold M; positivity
  have hc := (mul_le_mul_of_nonneg_right hb hT).trans ht
  refine ⟨M,hm,?_,?_,?_⟩
  · apply le_trans _ hb
    nlinarith [show 0 ≤ J*C*N by positivity]
  · have h := mul_le_mul_of_nonneg_left hc hm
    unfold M at h ⊢
    linear_combination h
  · intro δ hδ
    have h := mul_le_mul_of_nonneg_right hc hδ
    nlinarith [show 0 ≤ J*C*N*T*δ by positivity]

theorem shifted_trial (hd : 2 ≤ d) (hr : ContDiffOn ℝ 2 K {0}ᶜ)
    (hk : KernelBounds s CK K) (hsd : s < (d : ℝ)-1) (hw : IsAdmissibleWeight w)
    (hN : 0 ≤ N) (hn : Budget N w K)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : 1 ≤ J) (hj : ShearWindow w H J)
    (hs : S ∈ Icc 0 H) (hg : Seed S C D w g) (hfin : IsFiniteMeasure (density g))
    (hB : 1 ≤ B) (hb : 8*J*C*N ≤ B) (ht : B*T ≤ 1/2) :
    ∃ (F : ℝ → E d → E d) (Y : ℝ → ℝ → Z d → Z d) (D' : ℝ),
      0 ≤ D' ∧ TrialFlow T F Y ∧
      ∀ t ∈ Icc 0 T, (density g).map (Y 0 t) = density (delivered Y g t) ∧
        Roll (S+t) (2*C*J) D' w (delivered Y g t) ∧
        (∀ x, Integrable (fun p : Phase d => delivered Y g t p • K (x - p.1))) ∧
        vlasovForce K (delivered Y g t) = F t := by
  classical
  obtain ⟨M,hm,hb',hm',hc⟩ := shifted_picard_estimates hT hC hD hJ hN hb ht
  let Y := fun (F : ℝ → E d → E d) => if hf : Trial T B M F then (hf.exists_flow hT).choose else fun _ _ => id
  have hy : ∀ F, Trial T B M F → TrialFlow T F (Y F) := by
    intro F hf
    simp only [Y,dite_eq_left hf]
    exact (hf.exists_flow hT).choose_spec
  have hj0 : 0 ≤ J := by linarith
  have hcp : 0 ≤ 2*C*J := by positivity
  have hdp : 0 ≤ J*(4*D+8*C*M*T) := by positivity
  have hr' := fun F (hf : Trial T B M F) t (hu : t ∈ Icc 0 T) =>
    (hy F hf).roll hf hB hm ht hw hj hJ hs hC hD hg hu
  have hforce := fun F (hf : Trial T B M F) t (hu : t ∈ Icc 0 T) =>
    force_roll hd hr hw hN hn hcp hdp (hr' F hf t hu)
  let A := fun (F : ℝ → E d → E d) t => vlasovForce K (delivered (Y F) g (clampT T t))
  have ha : ∀ F, Trial T B M F → Trial T B M (A F) := by
    intro F hf
    refine ⟨fun x => ?_, fun t => (hforce F hf _ (clampT_mem hT t)).2.1,
      fun t x => ((hforce F hf _ (clampT_mem hT t)).2.2.1 x).trans hb',
      fun t x => ((hforce F hf _ (clampT_mem hT t)).2.2.2.1 x).trans hb',
      fun t x y => ((hforce F hf _ (clampT_mem hT t)).2.2.2.2 x y).trans
        (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))⟩
    apply (force_time hd hr hk hsd hw (hy F hf) hf hT hg.reg.continuous.measurable
      hfin hcp (hr' F hf) x).congr
    intro t hu
    simp only [A,clampT_of_mem hu]
  have hh : ∀ F,Trial T B M F → ∀ G,Trial T B M G → ∀ δ : ℝ, 0 ≤ δ →
      (∀ t ∈ Icc 0 T, ∀ x, ‖F t x-G t x‖ ≤ δ) →
      ∀ t ∈ Icc 0 T, ∀ x, ‖A F t x - A G t x‖ ≤ δ/2 := by
    intro F hf G hG δ hδ he t hu x
    simp only [A,clampT_of_mem hu]
    refine le_trans (force_diff (S:=S+t) (A:=C*J*(2*T*δ)) hn (by positivity)
      (hforce F hf t hu).1 (hforce G hG t hu).1 ?_ x) (hc δ hδ)
    intro z
    apply ((hy F hf).delivered_gap (hy G hG) hδ hB ht hf hG he hw hj hJ hs hC hg hu z).trans
    exact le_of_eq (by ring)
  obtain ⟨F,hf,hfix⟩ := trial_fixed hT (by linarith) hm A ha hh
  refine ⟨F,Y F,_,hdp,hy F hf,fun t hu => ⟨(hy F hf).push hf hg.reg.continuous.measurable hu,
    hr' F hf t hu,(hforce F hf t hu).1,?_⟩⟩
  simpa only [A,clampT_of_mem hu] using funext (hfix t hu)

end KineticRiesz.Impl.LaneA.WeakEnvelope
