module
public import KineticRiesz.Ext.KRFinal.Density
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
variable {n : ℕ}

def coords (o : Bool) (u : Fin n → Param d) : (Fin n → KRObs.Active d) × (Fin n → Extra d) :=
  (fun i => (coord o (u i)).1, fun i => (coord o (u i)).2)

theorem active_prob {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) (j : ℕ) (o : Bool) :
    IsProbabilityMeasure (activeLaw δ j o) := by
  have hcp := Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  rw [cpLaw_eq_densLaw hδ j] at hcp
  have := cap_prob hd hδ
  let C : Measure (Pos d) := densLaw (restrDens δ.rC (radIn j δ.ρC))
  let P : Measure (Pos d) := densLaw (restrDens δ.rP (radIn j δ.ρP))
  have hC : SFinite C := by unfold C densLaw; infer_instance
  have hP : SFinite P := by unfold P densLaw; infer_instance
  let WT := (capLawPlus δ.π δ.g).prod (tauLaw o)
  change IsProbabilityMeasure (C.prod (P.prod WT))
  rw [← (measurePreserving_prodAssoc C P WT).map_eq]
  have : IsProbabilityMeasure (C.prod P) := hcp
  infer_instance

theorem coords_preserving {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (j n : ℕ) (o : Bool) :
    MeasurePreserving (coords (d := d) (n := n) o) (Measure.pi fun _ => params δ j)
      ((Measure.pi fun _ => activeLaw δ j o).prod (Measure.pi fun _ => remLaw δ)) := by
  have := active_prob hd hδ j o
  have := rem_prob hd hδ
  have := params_prob hd hδ j
  exact (measurePreserving_arrowProdEquivProdArrow (KRObs.Active d) (Extra d) (Fin n)
    (fun _ => activeLaw δ j o) (fun _ => remLaw δ)).comp
      (measurePreserving_pi (fun _ => params δ j) (fun _ => (activeLaw δ j o).prod (remLaw δ))
        fun _ => coord_preserving hd hδ j o)

def decode (o : Bool) (x : KRObs.Active d) (u : Extra d) : Param d :=
  ((turned o x.1, turned o x.2.1),
    (‖x.2.2.1‖, if o then u.1 else ‖x.2.2.1‖⁻¹ • x.2.2.1,
      srcS d (if o then ‖x.2.2.1‖⁻¹ • x.2.2.1 else u.1),u.2),side o - x.2.2.2)

theorem decode_coord (o : Bool) (q : Param d) (hp : 0 < q.2.1.1) (hm : ‖q.2.1.2.1‖ = 1)
    (hplus : ‖q.2.1.2.2.1‖ = 1) : decode o (coord o q).1 (coord o q).2 = q := by
  cases o <;> simp [decode,coord,pick,turned,srcS_srcS,norm_smul,Real.norm_eq_abs,abs_of_pos hp,
    hm,hplus, inv_smul_smul₀ hp.ne']

end KineticRiesz.Pro.Round
