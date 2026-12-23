module

public import KineticRiesz.Impl.LaneG.FailFiv5LowerAsmD
public import KineticRiesz.Impl.LaneU.RelVarMain

/-!
# th:failure (iv), Fiv5 [CHART-LOWER]: unconditional closure (lane F)

L5 is lane U's `chartRelVar_holds`; with L3b/L3c (lane W), [5e-TIDE] (lane D, `fiv5eTide`), [GLOG] (lane U) and
L1/L2/L4 (lane F) this closes F's node of CHARTPKG_SPLIT 766ba064 unconditionally:
* `chartLowerAsm_holds : ChartLowerAsmP d` (= `GlogP d → ChartTideP d → ChartLowerP d`);
* `chartLowerP_holds : ChartLowerP d`.
Author F; reviewer R.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

/-- **L6 (`ChartLowerAsmP`)**, unconditional. -/
theorem chartLowerAsm_holds (d : ℕ) : ChartLowerSplit.ChartLowerAsmP d :=
  chartLowerAsm_of_relVar d (KineticRiesz.Impl.LaneU.RelVar.chartRelVar_holds d)

/-- **[CHART-LOWER] (`ChartLowerP`)**, unconditional. -/
theorem chartLowerP_holds (d : ℕ) : ChartPkgSplit.ChartLowerP d :=
  chartLower_of_relVar d (KineticRiesz.Impl.LaneU.RelVar.chartRelVar_holds d)

end KineticRiesz.Impl.LaneG.FailEnt
