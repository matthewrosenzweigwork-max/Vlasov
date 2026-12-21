module
public import KineticRiesz.Ext.KRLaw.Geo
public import KineticRiesz.Ext.KRFinal.Branch
public import KineticRiesz.Ext.KRObs.Piece
public import KineticRiesz.Ext.KRRec.Setup
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open Metric KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped NNReal
variable {s : ℝ} {δ : FailData d} {j k : ℕ}

open KRCycles Recovery
variable {lam a b c u V W η R r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → Tuple d n → Config d (2*n)}
    {σ : ℕ → ℝ}
    {Q Q' : Tuple d n} {o : Bool}


@[expose] def rawAt (s lam a : ℝ) (o : Bool) (Z : Tuple d n → Config d (2*n)) (Q : Tuple d n) :
    Config d (2*n) :=
  let h := stepH a (2*n)
  exactFlowAt (odeField s lam) (-h) h (if o then h else -h) (Z Q)

theorem rawAt_meas (hs : 0 < s ∧ s < d) (hlam : 0 < lam) (a : ℝ) (o : Bool)
    {Z : Tuple d n → Config d (2*n)} (hm : Measurable Z) :
    Measurable (rawAt s lam a o Z) := by
  have hh : 0 ≤ stepH a (2*n) := by unfold stepH; positivity
  exact (measurable_exactFlowAt (Or.inl hs) hlam hh
    (by split <;> constructor <;> linarith)).comp hm

theorem dev_pair (s lam : ℝ) (hh : 0 < stepH a (2*n)) (o : Bool)
    (Z : Tuple d n → Config d (2*n)) (Q : Tuple d n) (i : Fin n) (hq : |(Q i).2.2| ≤ 1/4) :
    deviation s lam a o Z Q i =
      (piece o (stepH a (2*n)) (Q i) 0 (rawAt s lam a o Z Q (finProdFinEquiv (0,i))),
       piece o (stepH a (2*n)) (Q i) 1 (rawAt s lam a o Z Q (finProdFinEquiv (1,i)))) := by
  set h := stepH a (2*n)
  have hb : KRObs.broken 1 (KRObs.scaleA h⁻¹ (coord o (Q i)).1) =
      KRObs.scaleZ h⁻¹ (KRObs.broken h (coord o (Q i)).1) := by
    rw [← show KRObs.scaleZ h (KRObs.broken 1 (KRObs.scaleA h⁻¹ (coord o (Q i)).1)) =
        KRObs.broken h (coord o (Q i)).1 by rw [KRObs.scale_broken,KRObs.scaleA_inv hh.ne']]
    simp [KRObs.scaleZ,KRObs.scaleP,inv_smul_smul₀ hh.ne']
  rw [deviation,KRObs.err,hb,approx_phase hh hq,output]
  cases o <;> simp [endpoint,piece,rawAt,approxPhase,KRObs.scaleZ,KRObs.scaleP,phaseMap,turned,
    side,h,map_sub,smul_sub,Prod.mk_sub_mk]

theorem dev_le {h : ℝ} (hh : 0 < h) (o : Bool) (q : Param d) (k : Fin 2) (z : Phase d) {T : ℝ}
    (ht : ‖piece o h q k z‖ ≤ T) :
    ‖z.1 - broken h q k (side o*h)‖ ≤ h*T ∧ ‖z.2 - velocity q k o‖ ≤ T := by
  rw [piece, Prod.norm_def, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    max_le_iff,inv_mul_le_iff₀ hh] at ht
  cases o <;> simpa [turned,← map_sub] using ht

theorem dev_diff_le {h : ℝ} (hh : 0 < h) (o : Bool) (q q' : Param d) (k : Fin 2)
    (z z' : Phase d) {T : ℝ} (ht : dist (piece o h q k z) (piece o h q' k z') ≤ T) :
    ‖(z.1 - broken h q k (side o*h)) - (z'.1 - broken h q' k (side o*h))‖ ≤ h*T ∧
    ‖(z.2 - velocity q k o) - (z'.2 - velocity q' k o)‖ ≤ T := by
  simp only [dist_eq_norm,piece,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,←smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),max_le_iff,inv_mul_le_iff₀ hh] at ht
  cases o <;> simpa [turned,← map_sub] using ht

end KineticRiesz.Pro.Round
