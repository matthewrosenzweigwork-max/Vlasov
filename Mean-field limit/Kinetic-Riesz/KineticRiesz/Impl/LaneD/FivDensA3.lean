module

public import KineticRiesz.Impl.LaneD.FivDensA2
public import KineticRiesz.Impl.LaneJ.FivRepB1
public import KineticRiesz.Impl.LaneT.FivRepB2
public import KineticRiesz.Impl.LaneS.B3Main
public import KineticRiesz.Impl.LaneV.FlowCD
public import KineticRiesz.Impl.LaneG.FailFiv5LowerFinal
public import KineticRiesz.Impl.LaneG.FailureProviderCond2
public import KineticRiesz.Impl.LaneC.FailIII.I3Dk

/-!
# th:failure (iv), Fiv5 node [DENS_A]: the unconditional statement (lane D)

`densA` is the `[DENS_A]` body of FIV5_IFACES v3.1 (db58df44; block 6433c1bac29de3f5; byte-copied by
`Workers/D/tools/gen_densA_final.py` from the staged `densA_of_split` and byte-checked against the interface block and
the `hDens` premise of the RC-1 provider `th_failure_of_Fiii5_Fiv5g_v2`), in the LANES 76 export shape
`(d) (δ) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ) (hρ4 : 2 * δ.ρ₄ < δ.r)`. No extra hypothesis. It is the composition
`densA_of_split` (D, R305) applied to
* [B1] `KineticRiesz.Impl.LaneJ.FivRepB1.B1_holds` (lane J),
* [B2] `rep_B2` (lane T),
* [B3] `KineticRiesz.Impl.LaneS.B3.B3Main` (lane S),
* [CHART-PKG] `ChartPkgSplit.chartPkg_of_flowCD_lower` applied to [FLOW-CD] `KineticRiesz.Impl.LaneV.FlowCD.flowCDP_holds`
  (lane V) and [CHART-LOWER] `chartLowerP_holds` (lane F, from L5 lane U, L3b/L3c lane W, [5e-TIDE] `fiv5eTide` lane D, [GLOG] lane U).
The closing `example` fits `densA` against the `hDens` premise of the RC-1 provider with no adapter; together with
C's `i3dk_v2` (the `hDk` premise) it yields the whole `th_failure` statement.
Author D; reviewer G.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

/-- **[DENS_A]** (FIV5_IFACES v3.1 block 6433c1bac29de3f5), unconditional. -/
theorem densA (d : ℕ) (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ) (hρ4 : 2 * δ.ρ₄ < δ.r) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ᶠ j : ℕ in atTop, ∃ C : ℝ, ∃ a : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        onePairMargA δ j lam n k hk pat ≤ ENNReal.ofReal (C * (n : ℝ) ^ a) • (volume : Measure (Config d k)) :=
  densA_of_split d δ hd hδ hρ4 (KineticRiesz.Impl.LaneJ.FivRepB1.B1_holds d) (rep_B2 d δ)
    (KineticRiesz.Impl.LaneS.B3.B3Main d δ)
    (ChartPkgSplit.chartPkg_of_flowCD_lower d (KineticRiesz.Impl.LaneV.FlowCD.flowCDP_holds d) (chartLowerP_holds d))

/-- Fit: `densA` is, with no adapter, the `hDens` premise of the RC-1 provider; with C's `i3dk_v2` as `hDk` the
provider gives the whole `th_failure` statement (REVIEW_R_RC1: its type is the frozen `th_failure`). -/
example := KineticRiesz.Impl.LaneG.FailureSplit.th_failure_of_Fiii5_Fiv5g_v2
  KineticRiesz.Impl.LaneC.FailIII.i3dk_v2 densA

end KineticRiesz.Impl.LaneD.Fiv5
