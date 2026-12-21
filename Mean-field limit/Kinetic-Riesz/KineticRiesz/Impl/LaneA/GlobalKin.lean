module
public import KineticRiesz.Impl.LaneA.GlobalPot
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

def labelWork (s : ℝ) (Φ : ℝ → Z d → Z d) (μ₀ : Measure (Z d)) (q : ℝ × Z d) : ℝ :=
  ∫ y, work s Φ q.1 (q.2,y) ∂μ₀

theorem FlowData.work_time (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (ht : T ∈ Icc 0 S) :
    Integrable (labelWork s Φ μ₀) ((volume.restrict (Icc 0 T)).prod μ₀) ∧
    (∫ z, ∫ t in Icc 0 T,labelWork s Φ μ₀ (t,z) ∂volume ∂μ₀) = fullWork s Φ T μ₀ := by
  let _ := h.prob
  let m := volume.restrict (Icc 0 T)
  let H (p : ℝ × PZ d) := work s Φ p.1 p.2
  let J (q : (ℝ × Z d) × Z d) := work s Φ q.1.1 (q.1.2,q.2)
  have hh : Integrable H (m.prod (μ₀.prod μ₀)) := (h.pair_int hs hd ht).2
  have hj : Integrable J ((m.prod μ₀).prod μ₀) :=
    (measurePreserving_prodAssoc m μ₀ μ₀).integrable_comp_of_integrable hh
  have hl : Integrable (labelWork s Φ μ₀) (m.prod μ₀) := hj.integral_prod_left
  refine ⟨hl,?_⟩
  calc
    _ = ∫ q,labelWork s Φ μ₀ q ∂m.prod μ₀ := (integral_prod_symm _ hl).symm
    _ = ∫ q,J q ∂(m.prod μ₀).prod μ₀ := (integral_prod _ hj).symm
    _ = ∫ p,H p ∂m.prod (μ₀.prod μ₀) := (measurePreserving_prodAssoc m μ₀ μ₀).integral_comp' H
    _ = _ := integral_prod_symm _ hh

theorem FlowData.kinetic_path (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (ht : T ∈ Icc 0 S) (z : Z d)
    (hi : IntegrableOn (fun t => labelWork s Φ μ₀ (t,z)) (Icc 0 T) volume) :
    ‖V Φ T z‖ ^ 2 - ‖z.2‖ ^ 2 = 2*c * ∫ t in Icc 0 T,labelWork s Φ μ₀ (t,z) := by
  obtain ⟨B,_,hf⟩ := h.force_each hs hd
  have hd' (u) (hu : u ∈ Ioo (0:ℝ) T) : HasDerivWithinAt (fun u => ‖V Φ u z‖ ^ 2)
      (2*c*labelWork s Φ μ₀ (u,z)) (Ioi u) u := by
    have hu' : u ∈ Icc (0:ℝ) S := ⟨hu.1.le,hu.2.le.trans ht.2⟩
    have hx : HasDerivAt (fun u => V Φ u z) (∫ y,kScale s c (sep Φ u (z,y)) ∂μ₀) u :=
      (hasFDerivAt_snd (𝕜:=ℝ) (E:=Pos d) (F:=Pos d)).comp_hasDerivAt u
        ((h.ode z u hu').hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
    have hh : 2*c*labelWork s Φ μ₀ (u,z) =
        2 * inner ℝ (V Φ u z) (∫ y, kScale s c (sep Φ u (z,y)) ∂μ₀) := by
      simp only [labelWork,work,kScale,integral_smul,real_inner_smul_right]
      rw [integral_inner (hf u hu' z).1, mul_assoc]
    rw [hh]
    exact hx.norm_sq.hasDerivWithinAt
  have hc : ContinuousOn (fun u => ‖V Φ u z‖ ^ 2) (Icc 0 T) :=
    ((h.motion z).snd.norm.pow 2).mono (Icc_subset_Icc le_rfl ht.2)
  rw [← integral_const_mul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hc hd'
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (Integrable.const_mul hi _))]
  simp [V,h.init]

theorem FlowData.kinetic_change (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (ht : T ∈ Icc 0 S) :
    (∫ z,‖V Φ T z‖ ^ 2 ∂μ₀) - (∫ z,‖z.2‖ ^ 2 ∂μ₀) = 2*c * fullWork s Φ T μ₀ := by
  let _ := h.prob
  obtain ⟨hi,hh⟩ := h.work_time hs hd ht
  obtain ⟨_,hv⟩ := h.vmom
  rw [← integral_sub (hv T ht).1 h.second,← hh, ← integral_const_mul]
  exact integral_congr_ae (hi.prod_left_ae.mono fun z hz => h.kinetic_path hs hd ht z hz)

end KineticRiesz.Impl.LaneA.WeakEnvelope
