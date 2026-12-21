module

public import KineticRiesz.Impl.LaneG.FailFiv5LowerAsm
public import KineticRiesz.Impl.LaneD.FivTideVar5
public import KineticRiesz.Impl.LaneW.IsoVarOde
public import KineticRiesz.Impl.LaneW.IsoALower

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] L6 with the landed premises discharged (lane F)

* `chartE1Gen_holds`: L4 unconditional (`chart_e1_gen_of_ode` with W's `isoVarOde_holds`);
* `chartTideP_holds`: `ChartTideP d` is exactly lane D's `fiv5eTide` (byte-fit to the [5e-TIDE] v3.1 body);
* `chartLowerAsm_of_relVar`, `chartLower_of_relVar`: L6 with L3b (`isoVarOde_holds`), L3c (`isoALower_holds`, lane W)
  and the tide premise discharged; the only remaining premise is L5 `ChartRelVarP` (lane U).
When L5 lands: `theorem chartLowerAsm_holds (d : ℕ) : ChartLowerSplit.ChartLowerAsmP d := chartLowerAsm_of_relVar d (L5 d)`.
Author F; reviewer R.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

/-- L4 (`ChartE1GenP`), unconditional: `chart_e1_gen_of_ode` with W's L3b. -/
theorem chartE1Gen_holds (d : ℕ) : ChartLowerSplit.ChartE1GenP d :=
  chart_e1_gen_of_ode d (KineticRiesz.Impl.LaneW.isoVarOde_holds d)

/-- [5e-TIDE] is lane D's `fiv5eTide`. -/
theorem chartTideP_holds (d : ℕ) : ChartPkgSplit.ChartTideP d :=
  KineticRiesz.Impl.LaneD.Fiv5.fiv5eTide d

/-- L6 (`ChartLowerAsmP`) conditional on L5 only. -/
theorem chartLowerAsm_of_relVar (d : ℕ) (hRel : ChartLowerSplit.ChartRelVarP d) :
    ChartLowerSplit.ChartLowerAsmP d :=
  chartLowerAsm_of_premises d (KineticRiesz.Impl.LaneW.isoVarOde_holds d)
    (KineticRiesz.Impl.LaneW.isoALower_holds d) hRel

/-- [CHART-LOWER] conditional on L5 only. -/
theorem chartLower_of_relVar (d : ℕ) (hRel : ChartLowerSplit.ChartRelVarP d) : ChartPkgSplit.ChartLowerP d :=
  chartLower_of_tide_of_premises d (KineticRiesz.Impl.LaneW.isoVarOde_holds d)
    (KineticRiesz.Impl.LaneW.isoALower_holds d) hRel (chartTideP_holds d)

end KineticRiesz.Impl.LaneG.FailEnt
