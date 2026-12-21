module
public import KineticRiesz.Ext.KRTag.Response
public import KineticRiesz.Ext.KRTag.RawMeas
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Impl.Holtsmark
variable {d m : ℕ} {T : ℝ≥0} {L : ℝ}
local notation "I" => Icc (0:ℝ) T
local notation "μ" => (volume.restrict I : Measure ℝ)
local notation "V" => VelSpace d T m
local notation "P" => TagSpace d T m

theorem measurable_response (tν : Fin m → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → ℝ → Pos d →L[ℝ] Pos d} (hA : Measurable (Function.uncurry A))
    (hm : ∀ ω, Measurable (A ω)) (hb : ∀ ω s, ‖A ω s‖ ≤ L)
    {J : Ω → V} (hJ : Measurable J) :
    Measurable fun ω => response tν (hm ω) (hb ω) (J ω) := by
  have hp : Measurable fun ω => ((0,J ω) : P) := measurable_const.prodMk hJ
  have hu : Continuous fun p : P => impulsePrimL d m T p.2 :=
    (impulsePrimL d m T).continuous.comp continuous_snd
  have hx := measurable_raw hA (hu.measurable.comp hp) hm hb
  exact hp.add ((observeL d T tν).continuous.measurable.comp hx)

#print axioms measurable_response
end KineticRiesz.Pro.Tagged
