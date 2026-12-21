module

public import KineticRiesz.Pro.ThMainSingleRow
public import KineticRiesz.Pro.ThMainSingleTrajectory
public import KineticRiesz.Impl.LaneF.LemEst
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class

/-- The singleton-grid case uses the exact same comparison estimates with one
representative per particle. The initial law on a bump row is exactly the product. -/
theorem rows_zero (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (horb : orbitExcess d 0 s < 1/4) : rows (d:=d) s 0 (by omega) := by
  intro f hb T hT hT'
  obtain ⟨Φ,hΦ⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hT'
  obtain ⟨c,h,hb⟩ := hb
  have hbump : BumpWith (d:=d) 0 (by omega) c h f := hb
  obtain ⟨Tst,hTT,hTst,ζ,hζ⟩ := (Impl.LaneF.lem_est d 0 s hd hs0 hs (by omega) hd
    horb (by omega) 4 0 (1/2) 3 2 (3/2) (2/3) (3/4) id singleSide (by omega)
    (fun _ _ => rfl) f c h hbump T hT').1
  have hstop := survival_bound_singleton hd hs0 hs rfl (nG:=id) (fun _ => rfl)
    hd horb (by omega) (singlePowers hd) singleFamily hbump hT.le hTT hTst hζ
  have htr := single_trajectory hd hs0 hs horb hbump hT hΦ hTT hTst hζ hstop
  exact ⟨Φ,hΦ,_,single_row hd hs0 hs hbump hT hΦ hTT hTst hζ hstop htr⟩

#print axioms rows_zero

end KineticRiesz.Pro.ThMain
