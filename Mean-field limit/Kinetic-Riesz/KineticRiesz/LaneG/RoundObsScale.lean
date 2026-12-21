module

public import KineticRiesz.LaneG.FailureScale
public import KineticRiesz.Frozen.LaneH.RoundX
public import KineticRiesz.Frozen.LaneH.RoundV
public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Function.Floor

/-!
# th:round, node TR1: observed entropy under the rescaling eq:scale (source l.7277-7278)

"Finally choose `C_x, C_v` by pulling the indicated meshes back under eq:scale." For `c > 0` the
rounding maps commute with the phase scaling `(x,v) ↦ (c x, c v)` up to the mesh change `u ↦ u / c`,
so the observed relative entropy of the rescaled law with mesh `u` equals that of the unscaled law
with mesh `u / c`. Consumer: TR4b (`round_assembly_generic`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG.Scaling
open scoped ENNReal

variable {d : ℕ}

theorem lastCoord_smul (c : ℝ) (v : Pos d) : lastCoord (c • v) = c * lastCoord v := by
  simp only [lastCoord, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_zero]

theorem roundedIndex_smul {c : ℝ} (hc : 0 < c) (Iplus : Finset (Fin d)) (v : Pos d) (j : Fin d) :
    roundedIndex Iplus (c • v) j ↔ roundedIndex Iplus v j := by
  simp only [roundedIndex, lastCoord_smul]
  have : 0 ≤ c * lastCoord v ↔ 0 ≤ lastCoord v := by
    constructor
    · intro h; exact nonneg_of_mul_nonneg_right (by linarith) hc
    · intro h; exact mul_nonneg hc.le h
  rw [this]

theorem round_smul_floor {c : ℝ} (hc : 0 < c) (u x : ℝ) :
    u * (⌊(c * x) / u⌋ : ℝ) = c * (u / c * (⌊x / (u / c)⌋ : ℝ)) := by
  have hc0 : c ≠ 0 := hc.ne'
  have h1 : x / (u / c) = c * x / u := by
    rcases eq_or_ne u 0 with hu | hu
    · simp [hu]
    · field_simp
  rw [h1, ← mul_assoc, mul_div_cancel₀ _ hc0]

theorem roundX_phaseScale {c : ℝ} (hc : 0 < c) (Iplus : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    roundX Iplus u (phaseScale d hc.ne' hc.ne' z) =
      phaseScale d hc.ne' hc.ne' (roundX Iplus (u / c) z) := by
  classical
  rw [phaseScale_apply, phaseScale_apply]
  simp only [roundX]
  refine Prod.ext ?_ rfl
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hj : roundedIndex Iplus z.2 j
  · have hj' : roundedIndex Iplus (c • z.2) j := (roundedIndex_smul hc Iplus z.2 j).2 hj
    simp only [hj, hj', ↓reduceIte]
    exact round_smul_floor hc u (z.1 j)
  · have hj' : ¬ roundedIndex Iplus (c • z.2) j := fun h => hj ((roundedIndex_smul hc Iplus z.2 j).1 h)
    simp only [hj, hj', ↓reduceIte]

theorem roundV_phaseScale {c : ℝ} (hc : 0 < c) (Iplus : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    roundV Iplus u (phaseScale d hc.ne' hc.ne' z) =
      phaseScale d hc.ne' hc.ne' (roundV Iplus (u / c) z) := by
  classical
  rw [phaseScale_apply, phaseScale_apply]
  simp only [roundV]
  refine Prod.ext rfl ?_
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hj : roundedIndex Iplus z.2 j
  · have hj' : roundedIndex Iplus (c • z.2) j := (roundedIndex_smul hc Iplus z.2 j).2 hj
    simp only [hj, hj', ↓reduceIte]
    exact round_smul_floor hc u (z.2 j)
  · have hj' : ¬ roundedIndex Iplus (c • z.2) j := fun h => hj ((roundedIndex_smul hc Iplus z.2 j).1 h)
    simp only [hj, hj', ↓reduceIte]

theorem measurable_lastCoord' : Measurable (lastCoord (d := d)) := by
  unfold lastCoord
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact (EuclideanSpace.proj j).continuous.measurable
  · exact measurable_const

theorem measurableSet_roundedIndex' (Iplus : Finset (Fin d)) (j : Fin d) :
    MeasurableSet {z : Phase d | roundedIndex Iplus z.2 j} := by
  classical
  have hm : MeasurableSet {z : Phase d | 0 ≤ lastCoord z.2} :=
    measurableSet_le measurable_const (measurable_lastCoord'.comp measurable_snd)
  by_cases h1 : j.val ≠ d - 1
  · by_cases h2 : j ∈ Iplus
    · convert hm using 1
      ext z; simp [roundedIndex, h1, h2]
    · convert hm.compl using 1
      ext z; simp [roundedIndex, h1, h2]
  · convert MeasurableSet.empty using 1
    ext z; simp [roundedIndex, h1]

theorem measurable_roundX' (Iplus : Finset (Fin d)) (u : ℝ) : Measurable (roundX (d := d) Iplus u) := by
  classical
  unfold roundX
  refine Measurable.prodMk ?_ measurable_snd
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j => ?_)
  refine Measurable.ite (measurableSet_roundedIndex' Iplus j) ?_ ?_
  · exact measurable_const.mul ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp
      (((EuclideanSpace.proj j).continuous.measurable.comp measurable_fst).div_const u).floor)
  · exact (EuclideanSpace.proj j).continuous.measurable.comp measurable_fst

theorem measurable_roundV' (Iplus : Finset (Fin d)) (u : ℝ) : Measurable (roundV (d := d) Iplus u) := by
  classical
  unfold roundV
  refine Measurable.prodMk measurable_fst ?_
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j => ?_)
  refine Measurable.ite (measurableSet_roundedIndex' Iplus j) ?_ ?_
  · exact measurable_const.mul ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp
      (((EuclideanSpace.proj j).continuous.measurable.comp measurable_snd).div_const u).floor)
  · exact (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd

/-- KL is invariant under a measurable equivalence applied to both arguments. -/
theorem klDiv_map_equiv {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (ρ ν : Measure α)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (ρ.map e) (ν.map e) = InformationTheory.klDiv ρ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le ρ ν e.measurable) ?_
  have h1 : (ρ.map e).map e.symm = ρ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  calc InformationTheory.klDiv ρ ν
      = InformationTheory.klDiv ((ρ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ InformationTheory.klDiv (ρ.map e) (ν.map e) :=
        InformationTheory.klDiv_map_le _ _ e.symm.measurable

/-- TR1 (generic form): if `D ∘ L = L ∘ Dc` for the phase scaling `L`, the observed entropy of the
rescaled law with respect to the rescaled density equals the unscaled one with `Dc`. -/
theorem observedEntropy_map_scale {N : ℕ} {c : ℝ} (hc : 0 < c) {D Dc : Phase d → Phase d}
    (hD : Measurable D) (hDc : Measurable Dc)
    (hcomm : ∀ z, D (phaseScale d hc.ne' hc.ne' z) = phaseScale d hc.ne' hc.ne' (Dc z))
    (μ : Measure (Config d N)) [IsFiniteMeasure μ] {f : Phase d → ℝ} (hfm : Measurable f)
    [IsProbabilityMeasure (densMeas f)] :
    observedEntropy D (μ.map (scaleMap c c)) (pushDens (phaseScale d hc.ne' hc.ne') f) =
      observedEntropy Dc μ f := by
  set L := phaseScale d hc.ne' hc.ne'
  have hLm : Measurable L := L.continuous.measurable
  have hS : Measurable (scaleMap (d := d) (N := N) c c) := measurable_scaleMap c c
  have hDpi : Measurable fun (Z : Config d N) (i : Fin N) => D (Z i) :=
    measurable_pi_iff.2 fun i => hD.comp (measurable_pi_apply i)
  have hDcpi : Measurable fun (Z : Config d N) (i : Fin N) => Dc (Z i) :=
    measurable_pi_iff.2 fun i => hDc.comp (measurable_pi_apply i)
  -- the scaling as a measurable equivalence of configurations
  let e : Config d N ≃ᵐ Config d N := (configScale d N hc.ne' hc.ne').toHomeomorph.toMeasurableEquiv
  have he : (e : Config d N → Config d N) = scaleMap c c := rfl
  -- law side
  have hlaw : (μ.map (scaleMap c c)).map (fun Z i => D (Z i)) =
      (μ.map fun Z i => Dc (Z i)).map e := by
    rw [Measure.map_map hDpi hS, he, Measure.map_map hS hDcpi]
    congr 1
    funext Z i
    exact hcomm (Z i)
  -- reference side
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hd : densMeas (pushDens L f) = (densMeas f).map L := densLaw_pushDens L hfm
  have href1 : (densMeas (pushDens L f)).map D = ((densMeas f).map Dc).map L := by
    rw [hd, Measure.map_map hD hLm, Measure.map_map hLm hDc]
    congr 1
    funext z
    exact hcomm z
  have : IsProbabilityMeasure ((densMeas f).map Dc) := inferInstance
  have : IsProbabilityMeasure (((densMeas f).map Dc).map L) :=
    inferInstance
  have href : (Measure.pi fun _ : Fin N => (densMeas (pushDens L f)).map D) =
      (Measure.pi fun _ : Fin N => (densMeas f).map Dc).map e := by
    rw [href1, he, scaleMap_eq_pi hc.ne' hc.ne',
      Measure.pi_map_pi fun _ => hLm.aemeasurable]
  have : IsFiniteMeasure (μ.map fun Z i => Dc (Z i)) := Measure.isFiniteMeasure_map _ _
  unfold observedEntropy
  rw [hlaw, href, klDiv_map_equiv]

/-- TR1, position rounding: `obsEnt(D^x_u)` of the rescaled law = `obsEnt(D^x_{u/c})` unscaled. -/
theorem observedEntropy_roundX_scale {N : ℕ} {c : ℝ} (hc : 0 < c) (Iplus : Finset (Fin d)) (u : ℝ)
    (μ : Measure (Config d N)) [IsFiniteMeasure μ] {f : Phase d → ℝ} (hfm : Measurable f)
    [IsProbabilityMeasure (densMeas f)] :
    observedEntropy (roundX Iplus u) (μ.map (scaleMap c c)) (pushDens (phaseScale d hc.ne' hc.ne') f) =
      observedEntropy (roundX Iplus (u / c)) μ f :=
  observedEntropy_map_scale hc (measurable_roundX' Iplus u) (measurable_roundX' Iplus (u / c))
    (roundX_phaseScale hc Iplus u) μ hfm

/-- TR1, velocity rounding. -/
theorem observedEntropy_roundV_scale {N : ℕ} {c : ℝ} (hc : 0 < c) (Iplus : Finset (Fin d)) (u : ℝ)
    (μ : Measure (Config d N)) [IsFiniteMeasure μ] {f : Phase d → ℝ} (hfm : Measurable f)
    [IsProbabilityMeasure (densMeas f)] :
    observedEntropy (roundV Iplus u) (μ.map (scaleMap c c)) (pushDens (phaseScale d hc.ne' hc.ne') f) =
      observedEntropy (roundV Iplus (u / c)) μ f :=
  observedEntropy_map_scale hc (measurable_roundV' Iplus u) (measurable_roundV' Iplus (u / c))
    (roundV_phaseScale hc Iplus u) μ hfm

end KineticRiesz.Impl.LaneG.Round
