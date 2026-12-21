module
public import KineticRiesz.Impl.LaneA.GlobalMeas
public import KineticRiesz.Impl.LaneA.GlobalPairFTC
public import KineticRiesz.Impl.LaneD.X7gCut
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

variable {c r : ℝ}

variable {μ₀ : Measure (Z d)} {A P : ℝ}

open KineticRiesz.Impl.LaneE.SingIBP
open KineticRiesz.Impl.LaneD.X7g

variable {q : ℝ}

theorem FlowData.pair_path (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (ht : T ∈ Icc 0 S) (p : PZ d)
    (i₁ : IntegrableOn (fun t => sizePair s Φ t p) (Icc 0 T))
    (i₂ : IntegrableOn (fun t => sizePair s Φ t p.swap) (Icc 0 T)) :
    pot s Φ T p - pot s Φ 0 p = -(∫ t in Icc 0 T, work s Φ t p) -
      ∫ t in Icc 0 T, work s Φ t p.swap := by
  have hj (z) := (h.motion z).mono (Icc_subset_Icc le_rfl ht.2)
  have hx : ContinuousOn (fun t => sep Φ t p) (Icc 0 T) := (hj p.1).fst.sub (hj p.2).fst
  have hu (q : PZ d) : ContinuousOn (fun t => V Φ t q.1) (Icc 0 T) := (hj q.1).snd
  have hv : ContinuousOn (fun t => V Φ t p.1-V Φ t p.2) (Icc 0 T) :=
    (hu p).sub (hu p.swap)
  have hk : Measurable (rieszForce (d:=d) s) := by unfold rieszForce;fun_prop
  have hf (q : PZ d) : AEMeasurable (fun t => rieszForce s (sep Φ t q)) (volume.restrict (Icc 0 T)) :=
    hk.comp_aemeasurable (((hj q.1).fst.sub (hj q.2).fst).aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hw (q : PZ d) (hi : IntegrableOn (fun t => sizePair s Φ t q) (Icc 0 T) volume) :
      IntegrableOn (fun t => work s Φ t q) (Icc 0 T) :=
    Integrable.mono' (show Integrable (fun t => sizePair s Φ t q) (volume.restrict (Icc 0 T)) from hi) (((hu q).aestronglyMeasurable measurableSet_Icc).aemeasurable.inner
      (hf q)).aestronglyMeasurable (ae_of_all _ fun t => work_le _ _ _ _)
  have hi : IntegrableOn (fun t => ‖rieszForce s (sep Φ t p)‖ * ‖V Φ t p.1-V Φ t p.2‖)
      (Icc 0 T) := by
    apply Integrable.mono' (Integrable.add i₁ i₂)
    · exact ((hf p).norm.mul (hv.aestronglyMeasurable measurableSet_Icc).aemeasurable.norm).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity)]
    exact (pair_motion _ _ _ _).1
  have hd (t) (ht' : t ∈ Ioo (0:ℝ) T) :
      HasDerivAt (fun t => sep Φ t p) (V Φ t p.1-V Φ t p.2) t := by
    have hh (z : Z d) : HasDerivAt (fun t => X Φ t z) (V Φ t z) t :=
      (hasFDerivAt_fst (𝕜:=ℝ) (E:=Pos d) (F:=Pos d)).comp_hasDerivAt t
        ((h.ode z t ⟨ht'.1.le,ht'.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds ht'.1 (ht'.2.trans_le ht.2)))
    exact (hh p.1).sub (hh p.2)
  have H := pair_ftc hs ht.1 hx hv hd hi
  simp_rw [(pair_motion s Φ _ p).2] at H
  rw [integral_neg, integral_add (hw p i₁) (hw p.swap i₂)] at H
  unfold pot
  linarith

def fullWork (s : ℝ) (Φ : ℝ → Z d → Z d) (T : ℝ) (μ₀ : Measure (Z d)) : ℝ :=
  ∫ p, ∫ t in Icc 0 T,work s Φ t p ∂volume ∂μ₀.prod μ₀

theorem FlowData.potential_change (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (ht : T ∈ Icc 0 S) :
    (∫ p, pot s Φ T p ∂μ₀.prod μ₀) - (∫ p,pot s Φ 0 p ∂μ₀.prod μ₀) =
      -2 * fullWork s Φ T μ₀ := by
  let _ := h.prob
  obtain ⟨ha,hb⟩ := h.pair_int hs hd ht
  let W (p : PZ d) := ∫ t in Icc 0 T,work s Φ t p
  have hi : Integrable W (μ₀.prod μ₀) := hb.integral_prod_right
  have hp := ha.prod_left_ae
  have hp' := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  have hh : (fun p => pot s Φ T p-pot s Φ 0 p) =ᵐ[μ₀.prod μ₀] (fun p => -W p - W p.swap) := by
    filter_upwards [hp,hp'] with p h₁ h₂
    exact h.pair_path hs ht p h₁ h₂
  have hq : s < (d:ℝ) := by linarith
  rw [← integral_sub (h.pot_int hs hq ht) (h.pot_int hs hq (left_mem_Icc.mpr (ht.1.trans ht.2))),
    integral_congr_ae hh,integral_sub (f:=fun p => -W p) (g:=fun p => W p.swap) hi.neg hi.swap,integral_neg,integral_prod_swap W]
  change -(∫ p, W p ∂μ₀.prod μ₀) - (∫ p,W p ∂μ₀.prod μ₀) = -2 * ∫ p, W p ∂μ₀.prod μ₀
  ring

end KineticRiesz.Impl.LaneA.WeakEnvelope
