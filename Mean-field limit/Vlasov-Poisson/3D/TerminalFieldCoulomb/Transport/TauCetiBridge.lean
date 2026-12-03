import Mathlib
import TerminalFieldCoulomb.Frozen.Wasserstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Bridge from the frozen `wasserstein` to `TauCeti.wassersteinEDist`

The frozen `IsCoupling` is the `∧`-form of `TauCeti.IsCoupling`; `wasserstein` is therefore
literally `TauCeti.wassersteinEDist`.  The triangle inequality (d) is transferred from
`TauCeti.wassersteinEDist_triangle` (gluing on standard Borel spaces).
-/

namespace TerminalFieldCoulomb.Transport

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The frozen `∧`-form coupling relation is the Tau Ceti structure. -/
theorem isCoupling_iff_tauCeti {π : Measure (X × X)} {μ ν : Measure X} :
    IsCoupling π μ ν ↔ TauCeti.IsCoupling π μ ν :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.fst_eq, h.snd_eq⟩⟩

/-- Bridge: the frozen `wasserstein` equals `TauCeti.wassersteinEDist`. -/
theorem wasserstein_eq_tauCeti [EDist X] (p : ℝ≥0∞) (μ ν : Measure X) :
    wasserstein p μ ν = TauCeti.wassersteinEDist p μ ν := by
  unfold wasserstein TauCeti.wassersteinEDist
  refine iInf_congr fun π => ?_
  exact iInf_congr_Prop isCoupling_iff_tauCeti fun _ => rfl

/-- (d) Triangle inequality for `wasserstein`, `1 ≤ p`, on a Polish space with its Borel
σ-algebra; the middle measure is finite. -/
theorem wasserstein_triangle [PseudoEMetricSpace X] [BorelSpace X] [PolishSpace X]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ν ρ : Measure X) [IsFiniteMeasure ν] :
    wasserstein p μ ρ ≤ wasserstein p μ ν + wasserstein p ν ρ := by
  simp only [wasserstein_eq_tauCeti]
  exact TauCeti.wassersteinEDist_triangle measurable_edist hp μ ν ρ

end TerminalFieldCoulomb.Transport
