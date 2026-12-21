module
public import KineticRiesz.Ext.KRTag.Velocity
public import KineticRiesz.LaneE.FlowCont
public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.Frozen.Shared.newtonField
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {d m : ℕ}

def centeredForce (K Kt : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) {N : ℕ} (Z : Config d N) (i : Fin N) (u : ℝ) : Pos d :=
  Real.sqrt N • ((newtonField Kt (particlePath (newtonField K) T Z (clampT T u)) i).2 -
    vlasovForce Kt (f (clampT T u)) (particlePath (newtonField K) T Z (clampT T u) i).1)

def J (K Kt : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) {N : ℕ} (Z : Config d N) (i : Fin N) (t : ℝ) : Pos d :=
  open Classical in
  if SurvivesUniquelyOn (newtonField K) T Z then
    ∫ u in (0:ℝ)..t, centeredForce K Kt f T Z i u
  else 0

def JPath (K Kt : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) {N : ℕ} (Z : Config d N) (i : Fin N) :
    C(Icc (0:ℝ) T,Pos d) :=
  open Classical in
  if h : ContinuousOn (J K Kt f T Z i) (Icc (0:ℝ) T) then
    ⟨fun t => J K Kt f T Z i t,continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

def JN (K Kt : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) (tν : Fin m → ℝ) {N : ℕ} (Z : Config d N) (i : Fin N) :
    VelSpace d T m :=
  velRecord tν (JPath K Kt f T Z i)

#print axioms JN
end KineticRiesz.Pro.Tagged
