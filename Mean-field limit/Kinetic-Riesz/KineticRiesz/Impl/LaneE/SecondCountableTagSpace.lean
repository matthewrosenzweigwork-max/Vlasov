module

public import KineticRiesz.Frozen.LaneE.LpOneMeasurableSpace
public import KineticRiesz.Frozen.LaneE.VelSpace
public import KineticRiesz.Frozen.LaneE.TagSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Provider for `KineticRiesz.Fluct.secondCountable_tagSpace` (Lane E; from TagSpaceInstances 76bec33a…)
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KineticRiesz.Impl.LaneE.Fluct

open KineticRiesz.Fluct

theorem secondCountable_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) :
    SecondCountableTopology (TagSpace d T m) := by
  haveI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : MeasurableSpace.CountablyGenerated (Pos d) := inferInstance
  infer_instance

end KineticRiesz.Impl.LaneE.Fluct
