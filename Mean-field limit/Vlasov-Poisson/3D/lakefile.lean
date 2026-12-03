import Lake
open Lake DSL
package terminalFieldCoulomb where
  leanOptions := #[⟨`autoImplicit, false⟩]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "d13f23b723b8a846827a245b89c10fc7d3f11612"
@[default_target]
lean_lib TerminalFieldCoulomb

/-- Vendored, byte-identical HRS stochastic core (see `THIRD-PARTY.md`). -/
lean_lib HRS where
  srcDir := "Vendor/HRS"
  roots := #[`HRS.Stochastic.Filtration, `HRS.Stochastic.Brownian, `HRS.Stochastic.Simple,
    `HRS.Stochastic.Integral, `HRS.Stochastic.QuadraticVariation, `HRS.Stochastic.Ito,
    `HRS.Stochastic.BDG, `HRS.Stochastic.SDE, `HRS.Stochastic.DDS, `HRS.Stochastic.TimeChange,
    `HRS.Prob.Metrics, `HRS.Prob.CLT, `HRS.Prob.YurinskiiLindeberg, `HRS.Prob.YurinskiiStrassen]
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩]

/-- Backported Tau Ceti optimal-transport subset, Apache-2.0 (see `THIRD-PARTY.md`). -/
lean_lib TauCeti where
  srcDir := "Vendor/TauCeti"
  -- Upstream TauCeti relies on Lean's default `autoImplicit true`; the package default here is false.
  leanOptions := #[⟨`autoImplicit, true⟩]
  roots := #[`TauCeti.MeasureTheory.Function.Lp.LIntegralRpow,
    `TauCeti.MeasureTheory.Function.LpSeminorm.EDist,
    `TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral, `TauCeti.MeasureTheory.Function.Lusin,
    `TauCeti.MeasureTheory.Measure.Dirac,
    `TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral,
    `TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map, `TauCeti.MeasureTheory.Measure.Prod,
    `TauCeti.MeasureTheory.Measure.ProductKernel, `TauCeti.MeasureTheory.Measure.Real,
    `TauCeti.MeasureTheory.Measure.Typeclasses.Finite,
    `TauCeti.MeasureTheory.OptimalTransport.Compactness,
    `TauCeti.MeasureTheory.OptimalTransport.Cost.Basic,
    `TauCeti.MeasureTheory.OptimalTransport.Coupling,
    `TauCeti.MeasureTheory.OptimalTransport.Existence.Basic,
    `TauCeti.MeasureTheory.OptimalTransport.Gluing,
    `TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic,
    `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic,
    `TauCeti.Probability.Kernel.Composition.MeasureCompProd,
    `TauCeti.Probability.Kernel.Disintegration.Countable, `TauCeti.Topology.EMetricSpace.Rpow,
    `TauCeti.Topology.Semicontinuity.Approximation]
