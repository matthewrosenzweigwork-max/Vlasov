module

public import KineticRiesz.Pro.ThMainReg
public import KineticRiesz.Pro.ThMainGridTails
public import KineticRiesz.Impl.LaneG.FailureParamSmooth
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

abbrev cutE (d N : ℕ) : Config d (N+1) ≃ᵐ Phase d × Config d N :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Phase d) 0

theorem cutE_inv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutE d N).symm := by
  refine contDiff_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [cutE,MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact contDiff_fst
  | succ i =>
    simpa [cutE,MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_def] using
      ((contDiff_apply ℝ (fun _ : Fin N => Phase d) i).comp
        (contDiff_snd (E:=Phase d) (n:=((⊤ : ℕ∞) : WithTop ℕ∞))))

theorem cutE_sub (z : Phase d) (w : Config d N) :
    (cutE d N).symm (z, 0) - (-(cutE d N).symm (0,w)) = (cutE d N).symm (z,w) := by
  funext i
  cases i using Fin.cases <;> simp [cutE,MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem cutE_tail : Continuous (fun Z : Config d (N+1) => (cutE d N Z).2) := by
  exact continuous_pi fun i => continuous_apply _


variable {A : Config d (N+1) → ℝ}

def marginal0 (A : Config d (N+1) → ℝ) (z : Phase d) :=
  ∫ w, A ((cutE d N).symm (z,w))

def tailSet (A : Config d (N+1) → ℝ) :=
  (fun Z => (cutE d N Z).2) '' tsupport A

theorem tailSet_zero (z : Phase d) (w : Config d N) (hw : w ∉ tailSet A) :
    A ((cutE d N).symm (z,w)) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hp
  exact hw ⟨_,hp,by simp⟩

theorem marginal0_smooth (hc : HasCompactSupport A)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (marginal0 A) := by
  have hC : IsCompact (tailSet A) := hc.image cutE_tail
  let μ := (volume : Measure (Config d N)).restrict (tailSet A)
  have : IsFiniteMeasureOnCompacts (volume : Measure (Config d N)) := by
    rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  have : IsFiniteMeasure μ := ⟨by simp [μ,hC.measure_lt_top]⟩
  have hw := integrable_const (μ:=μ) (1 : ℝ)
  have hu : AEStronglyMeasurable (fun w : Config d N => -(cutE d N).symm (0,w)) μ :=
    (cutE_inv.continuous.comp (continuous_const.prodMk continuous_id)).neg.aestronglyMeasurable
  rw [contDiff_infty]
  intro n
  have hn := Impl.LaneG.ParamSmooth.contDiff_integral_smul_sub hw hu n hs (fun j => by
    obtain ⟨C, -, hC⟩ := hc.exists_bound_iteratedFDeriv hs j
    exact ⟨C, hC j le_rfl⟩)

  have hv : ContDiff ℝ (n : WithTop ℕ∞) (fun z : Phase d => (cutE d N).symm (z,0)) :=
    ((contDiff_infty.mp cutE_inv) n).comp (contDiff_id.prodMk contDiff_const)
  have hnh := hn.comp hv
  convert hnh using 1
  symm
  funext z
  simp only [Function.comp_apply,cutE_sub,one_smul,μ]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun w => tailSet_zero z w)


theorem marginal0_law (hc : HasCompactSupport A)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (ha : ∀ Z, 0 ≤ A Z) :
    (configMeas A).map (fun Z => Z 0) = densMeas (marginal0 A) := by
  have : IsFiniteMeasureOnCompacts (volume : Measure (Config d N)) := by
    rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  have hC : IsCompact (tailSet A) := hc.image cutE_tail
  have hfi (z : Phase d) : Integrable (fun w => A ((cutE d N).symm (z,w))) := by
    have h : Continuous (fun w => A ((cutE d N).symm (z,w))) :=
      hs.continuous.comp (cutE_inv.continuous.comp (continuous_const.prodMk continuous_id))
    exact h.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hC (tailSet_zero z))
  let e := cutE d N
  have mp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => Phase d) 0).symm
  ext U hU
  have hU' := (measurable_pi_apply (X:=fun _ : Fin (N+1) => Phase d) 0) hU
  rw [Measure.map_apply (measurable_pi_apply (X:=fun _ : Fin (N+1) => Phase d) 0) hU, configMeas,densMeas,
    withDensity_apply _ hU', withDensity_apply _ hU, ← lintegral_indicator hU',
    ← mp.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod]
  rw [lintegral_prod _ (by
    exact (((hs.continuous.measurable.ennreal_ofReal).indicator hU').comp
      e.symm.measurable).aemeasurable), ← lintegral_indicator hU]
  refine lintegral_congr fun z => ?_
  have he (w : Config d N) : e.symm (z,w) 0 = z := by
    simp [e,cutE,MeasurableEquiv.piFinSuccAbove_symm_apply]
  by_cases hz : z ∈ U
  · simp only [Set.indicator,Set.mem_preimage,he,hz,ite_true]
    exact (ofReal_integral_eq_lintegral_ofReal (hfi z) (Eventually.of_forall fun _ => ha _)).symm
  · simp only [Set.indicator, Set.mem_preimage, he, hz,ite_false,lintegral_zero]


theorem marginal0_prob (hc : HasCompactSupport A)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (ha : ∀ Z, 0 ≤ A Z)
    [IsProbabilityMeasure (configMeas A)] :
    IsProbDensity (marginal0 A) ∧ HasCompactSupport (marginal0 A) := by
  have hm : HasCompactSupport (marginal0 A) := by
    refine HasCompactSupport.intro (hc.image (continuous_apply 0)) ?_
    intro z hz
    have he : ∀ w : Config d N, A ((cutE d N).symm (z,w)) = 0 := by
      intro w
      apply image_eq_zero_of_notMem_tsupport
      intro hu
      exact hz ⟨_,hu, by simp [cutE,MeasurableEquiv.piFinSuccAbove_symm_apply]⟩
    simp only [marginal0,he,integral_zero]
  have hm0 : ∀ z, 0 ≤ marginal0 A z := fun _ => integral_nonneg fun _ => ha _
  have hi : Integrable (marginal0 A) := (marginal0_smooth hc hs).continuous.integrable_of_hasCompactSupport hm
  refine ⟨⟨hm0,hi,?_⟩,hm⟩
  have h := congrArg (fun P : Measure (Phase d) => P univ) (marginal0_law hc hs ha)
  rw [Measure.map_apply (measurable_pi_apply (X:=fun _ : Fin (N+1) => Phase d) 0) MeasurableSet.univ,preimage_univ,
    measure_univ,densMeas,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hm0)] at h
  exact ENNReal.ofReal_eq_one.mp h.symm

#print axioms marginal0_prob

