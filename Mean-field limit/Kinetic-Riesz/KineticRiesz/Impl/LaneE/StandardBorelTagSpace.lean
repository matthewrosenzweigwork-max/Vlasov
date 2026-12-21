module

public import KineticRiesz.Frozen.LaneE.LpOneMeasurableSpace
public import KineticRiesz.Frozen.LaneE.VelSpace
public import KineticRiesz.Frozen.LaneE.TagSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Provider for `KineticRiesz.Fluct.standardBorel_tagSpace` (Lane E; from TagSpaceInstances 76bec33a…)
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KineticRiesz.Impl.LaneE.Fluct

open KineticRiesz.Fluct

theorem standardBorel_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) :
    StandardBorelSpace (TagSpace d T m) := by
  haveI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  haveI : BorelSpace (Lp (Pos d) 1 (volume.restrict (Icc (0 : ℝ) T))) := ⟨rfl⟩
  have : MeasurableSpace.CountablyGenerated (Pos d) := inferInstance
  exact @StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance

end KineticRiesz.Impl.LaneE.Fluct
