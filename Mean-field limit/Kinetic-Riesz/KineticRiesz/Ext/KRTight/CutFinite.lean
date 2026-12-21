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

def cutKernel (Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ) (x : Pos d) (z : Phase d) :=
  ψ (R⁻¹ • z) • Kt (x-z.1)

def cutCentered (Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ)
    (ρ : Phase d → ℝ) {N : ℕ} (Z : Config d N) (i : Fin N) : Pos d :=
  Real.sqrt N • ((((N:ℝ)-1)⁻¹) • ∑ j ∈ Finset.univ.filter (· ≠ i),
    cutKernel Kt ψ R (Z i).1 (Z j) -
    ∫ y, ρ y • cutKernel Kt ψ R (Z i).1 y)

def cutForce (K Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ)
    (f : ℝ → Phase d → ℝ) (T : ℝ≥0) {N : ℕ} (Z : Config d N) (i : Fin N) (u : ℝ) : Pos d :=
  cutCentered Kt ψ R (f (clampT T u)) (particlePath (newtonField K) T Z (clampT T u)) i

def JCut (K Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) {N : ℕ} (Z : Config d N) (i : Fin N) (t : ℝ) : Pos d :=
  open Classical in
  if SurvivesUniquelyOn (newtonField K) T Z then
    ∫ u in (0:ℝ)..t, cutForce K Kt ψ R f T Z i u
  else 0

def JCutPath (K Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) {N : ℕ} (Z : Config d N) (i : Fin N) :
    C(Icc (0:ℝ) T,Pos d) :=
  open Classical in
  if h : ContinuousOn (JCut K Kt ψ R f T Z i) (Icc (0:ℝ) T) then
    ⟨fun t => JCut K Kt ψ R f T Z i t,continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

def JCutN (K Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) (tν : Fin m → ℝ) {N : ℕ} (Z : Config d N) (i : Fin N) :
    VelSpace d T m :=
  velRecord tν (JCutPath K Kt ψ R f T Z i)

#print axioms JCutN
end KineticRiesz.Pro.Tagged

