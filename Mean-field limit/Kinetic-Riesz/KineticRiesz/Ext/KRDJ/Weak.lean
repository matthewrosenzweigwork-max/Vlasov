module
public import KineticRiesz.Ext.KRDJ.Approx
public import KineticRiesz.Frozen.LaneE.IsBackwardWeakSol
public import KineticRiesz.Impl.LaneE.CriterionChain
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config

theorem memLp_integrableOn {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {u : Y → ℂ} (hu : MemLp u ∞ μ) {S : Set Y} (hS : μ S ≠ ∞) :
    IntegrableOn u S μ := by
  have : IsFiniteMeasure (μ.restrict S) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hS
  exact (hu.mono_measure Measure.restrict_le_self).integrable (by simp)

theorem test_converges {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {u : Y → ℂ} (hu : MemLp u ∞ μ) {S : Set Y} (hm : MeasurableSet S) (hS : μ S ≠ ∞)
    {v : ℕ → Y → ℝ} {g : Y → ℝ} {C : ℝ}
    (hi : ∀ k, AEStronglyMeasurable (fun y => (v k y : ℂ) * u y) μ)
    (hb : ∀ k y, y ∈ S → ‖v k y‖ ≤ C) (hz : ∀ k y, y ∉ S → v k y = 0)
    (hl : ∀ y, Tendsto (fun k => v k y) atTop (𝓝 (g y))) :
    Tendsto (fun k => ∫ y, (v k y : ℂ) * u y ∂μ) atTop (𝓝 (∫ y, (g y : ℂ) * u y ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun y => C * ‖S.indicator u y‖) hi
    (((memLp_integrableOn hu hS).integrable_indicator hm).norm.const_mul C)
    (fun k => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y =>
      ((Complex.continuous_ofReal.tendsto _).comp (hl y)).mul tendsto_const_nhds)
  by_cases h : y ∈ S
  · rw [indicator_of_mem h, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hb k y h) (norm_nonneg _)
  simp [h,hz _ _ h]

variable {d N : ℕ} {K : Pos d → Pos d} {T : ℝ}
  {uT : Config d N → ℂ} {u : ℝ → Config d N → ℂ}
local notation "Y" => Config d N
local notation "Z" => ℝ × Config d N

theorem spacetime_lp (hu : IsBackwardWeakSol K T uT u) :
    MemLp (Function.uncurry u) ∞ ((volume.restrict (Iic T)).prod volume) :=
  hu.2.2.1.trans_lt hu.1.2

theorem weak_c1 (hu : IsBackwardWeakSol K T uT u)
    {U : Set Y} (hU : IsOpen U) (hV : ContinuousOn (newtonField (N := N) K) U)
    {G : Z → ℝ} (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hs : ∀ p ∈ tsupport G, p.2 ∈ U) :
    (∫ p : Z, (fderiv ℝ G p (1, newtonField K p.2) : ℂ) * u p.1 p.2
        ∂((volume.restrict (Iic T)).prod volume)) = ∫ z, (G (T,z) : ℂ) * uT z := by
  let μ : Measure Z := (volume.restrict (Iic T)).prod volume
  let V (p : Z) : Z := (1,newtonField K p.2)
  obtain ⟨v,L,C,D,hL,hsub,_,hD,hv,hsupp,hb,he,hvlim,hdlim⟩ :=
    approximate_test hg hc (hU.preimage (continuous_snd : Continuous (@Prod.snd ℝ Y))) (fun _ h => hs _ h)
  have hvl : ContinuousOn V L :=
    continuousOn_const.prodMk (hV.comp continuous_snd.continuousOn (fun _ h => hsub h))
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn hvl
  have hvc (k) : HasCompactSupport (v k) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (hsupp k)
  have H := fun k => hu.2.2.2.2.2.2 (v k) (hv k) (hvc k)
  have hμ : μ L ≠ ∞ := ne_of_lt (lt_of_le_of_lt
    (Measure.prod_mono (Measure.restrict_le_self (s:=Iic T) (μ:=volume))
      (le_refl (volume : Measure Y)) L) hL.measure_lt_top)
  have h1 := test_converges (spacetime_lp hu) hL.measurableSet hμ
    (v := fun k p => fderiv ℝ (v k) p (V p)) (g := fun p => fderiv ℝ G p (V p))
    (C := D*B) (fun k => (H k).1.aestronglyMeasurable)
    (fun k p hp => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (he k p) (hB p hp) (norm_nonneg _) hD))
    (fun k p hp => by
      have hz : fderiv ℝ (v k) p = 0 := by
        by_contra hn
        exact hp (hsupp k (tsupport_fderiv_subset ℝ (subset_tsupport _ hn)))
      rw [hz]; rfl)
    (fun p => ((ContinuousLinearMap.apply ℝ ℝ (V p)).continuous.tendsto _).comp (hdlim p))
  have hL' := hL.image (continuous_snd : Continuous (@Prod.snd ℝ Y))
  have h2 := test_converges (show MemLp uT ∞ volume from hu.1.2) hL'.measurableSet
    hL'.measure_ne_top (v := fun k z => v k (T,z)) (g := fun z => G (T,z))
    (C := C) (fun k => (Complex.continuous_ofReal.comp
      ((hv k).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.mul hu.1.1)
    (fun k z _ => hb k _) (fun k z hz => by
      by_contra hn
      exact hz ⟨(T,z),hsupp k (subset_tsupport _ hn),rfl⟩)
    (fun z => hvlim (T,z))
  exact tendsto_nhds_unique (h1.congr (fun k => sub_eq_zero.mp (H k).2)) h2
#print axioms weak_c1
end KineticRiesz.Pro.DJ
