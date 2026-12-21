module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
public import KineticRiesz.Frozen.LaneH.SwapFirstTwo
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Pro.PacketAssembly
public import KineticRiesz.Pro.GlobalConformal
public import KineticRiesz.Pro.BootTerminal

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH
open KineticRiesz.LaneH MeasureTheory Filter Topology InformationTheory KineticRiesz
open scoped ENNReal NNReal ContDiff

theorem lem_packet (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, by omega⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, by omega⟩) ^ 2 ∂(densMeas (G 0)) :=
  by
    apply Packet.packet_from_estimates hd hs hsd
    intro g hp hsm hc
    have hδ : 0 < s/2 := half_pos hs
    have hδs : s/2 < s := half_lt_self hs
    exact KineticRiesz.Pro.Packet.conformal_of_average ⟨hs,hsd⟩ hδ hδs (m := 8) le_rfl hp hsm hc
      (KineticRiesz.Pro.Packet.terminal_average hd le_rfl ⟨hs,hsd⟩ hδ hδs hsm hc)

end KineticRiesz.Impl.LaneH
