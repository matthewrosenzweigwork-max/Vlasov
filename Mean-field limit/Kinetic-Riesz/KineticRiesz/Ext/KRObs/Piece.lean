module
public import KineticRiesz.Ext.KRRec.Admissible
public import KineticRiesz.Ext.KRFinal.Cells
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round
open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round KRCycles
variable {d n : ℕ} {s lam a b c η R r U V K h : ℝ} {D : FailData d}

def piece (o : Bool) (h : ℝ) (q : Param d) (k : Fin 2) (z : Phase d) : Phase d :=
  (h⁻¹ • turned o (z.1 - broken h q k (side o*h)), turned o (z.2 - velocity q k o))

theorem piece_norm (o : Bool) (hh : 0 < h) {q : Param d} {k : Fin 2} {z : Phase d}
    {T : ℝ} (hp : ‖z.1 - broken h q k (side o*h)‖ ≤ h*T) (hv : ‖z.2 - velocity q k o‖ ≤ T) :
    ‖piece o h q k z‖ ≤ T := by
  rw [piece, Prod.norm_def, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  refine max_le ((inv_mul_le_iff₀ hh).mpr ?_) ?_
  · cases o <;> simpa [turned,← map_sub] using hp
  · cases o <;> simpa [turned,← map_sub] using hv

theorem piece_var (o : Bool) (hh : 0 < h) {q q' : Param d} {k : Fin 2} {z z' : Phase d}
    {T : ℝ}
    (hp : ‖(z.1 - broken h q k (side o*h)) - (z'.1 - broken h q' k (side o*h))‖ ≤ h*T)
    (hv : ‖(z.2 - velocity q k o) - (z'.2 - velocity q' k o)‖ ≤ T) :
    dist (piece o h q k z) (piece o h q' k z') ≤ T := by
  simp only [dist_eq_norm,piece,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,←smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  refine max_le ((inv_mul_le_iff₀ hh).mpr ?_) ?_
  · cases o <;> simpa [turned,← map_sub] using hp
  · cases o <;> simpa [turned,← map_sub] using hv

theorem side_abs (hh : 0 < h) (o : Bool) : |side o * h| = h := by
  cases o <;> simp [side,abs_of_pos hh]

theorem side_dec (hh : 0 < h) (o : Bool) : decide (0 ≤ side o * h) = o := by
  cases o <;> simp [side,hh.le,not_le.mpr hh]

theorem exact_piece (hs : 0 < s) (hh : 0 < stepH a (2*n))
    {X : (Fin n → Param d) → Config d (2*n)} {Q : Fin n → Param d}
    {x : ℝ → Config d (2*n)} (hx : IsCFSolutionIcc (odeField s lam) (-(stepH a (2*n)))
      (stepH a (2*n)) (x 0) x) (he : X Q = x 0) (o : Bool) (i : Fin n)
    (hq : |(Q i).2.2| ≤ 1/4) :
    KRObs.err (stepH a (2*n)) (coord o (Q i)).1 (output s lam a o X Q i) =
      (piece o (stepH a (2*n)) (Q i) 0 (x (side o*stepH a (2*n)) (finProdFinEquiv (0,i))),
       piece o (stepH a (2*n)) (Q i) 1 (x (side o*stepH a (2*n)) (finProdFinEquiv (1,i)))) := by
  set h := stepH a (2*n)
  have hb : KRObs.broken 1 (KRObs.scaleA h⁻¹ (coord o (Q i)).1) =
      KRObs.scaleZ h⁻¹ (KRObs.broken h (coord o (Q i)).1) := by
    rw [← show KRObs.scaleZ h (KRObs.broken 1 (KRObs.scaleA h⁻¹ (coord o (Q i)).1)) =
        KRObs.broken h (coord o (Q i)).1 by rw [KRObs.scale_broken,KRObs.scaleA_inv hh.ne']]
    simp [KRObs.scaleZ,KRObs.scaleP,inv_smul_smul₀ hh.ne']
  have hm := exactFlowAt_eq_of_icc hs.le hh.le hx (show -h ∈ Icc (-h) h from
    ⟨le_rfl,neg_le_self hh.le⟩)
  have hp := exactFlowAt_eq_of_icc hs.le hh.le hx (show h ∈ Icc (-h) h from
    ⟨neg_le_self hh.le,le_rfl⟩)
  rw [KRObs.err,hb,approx_phase hh hq,output,he]
  cases o <;> simp [endpoint,piece,approxPhase,KRObs.scaleZ,KRObs.scaleP,phaseMap,turned,
    side,hm,hp,h,map_sub,smul_sub,Prod.mk_sub_mk]
end KineticRiesz.Pro.Round
