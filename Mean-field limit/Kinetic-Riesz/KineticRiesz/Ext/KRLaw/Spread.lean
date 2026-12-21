module
public import KineticRiesz.Ext.KRLaw.Dev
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


theorem spread_center {D : ℝ} (hh : 0 < stepH a (2*n)) (hD : 0 ≤ D) (o : Bool)
    (hfix : ∀ i, (Q i).2 = (Q' i).2)
    (hc : ∀ i, ‖(Q i).1.1 - (Q' i).1.1‖ ≤ stepH a (2*n) * D)
    (hp : ∀ i, ‖(Q i).1.2 - (Q' i).1.2‖ ≤ D) :
    (coords o Q).2 = (coords o Q').2 ∧ spread a o Q Q' ≤ D := by
  have he (i : Fin n) : (Q i).2.1 = (Q' i).2.1 := congrArg Prod.fst (hfix i)
  have ht (i : Fin n) : (Q i).2.2 = (Q' i).2.2 := congrArg Prod.snd (hfix i)
  constructor
  · funext i
    simp only [coords,coord,he i]
  unfold spread
  refine (dist_pi_le_iff hD).2 fun i => ?_
  simp only [KRObs.normalize,KRObs.scaleA,coords,coord,he i,ht i,Prod.dist_eq,dist_self,
    max_self,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    max_le_iff,inv_mul_le_iff₀ hh]
  cases o <;> simp [turned,← map_sub,hp i,hD] <;>
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh]
  · exact hc i
  simpa [← map_sub] using hc i

theorem shift_of_core {q : Param d} (hq : q ∈ core δ j) :
    |q.2.2| ≤ 1/4 := by
  have h : |q.2.2| ≤ 1/4 - 1/((j:ℝ)+8) := hq.2.2
  exact h.trans (sub_le_self _ (by positivity))

theorem vel_eq (q : Param d) (o : Bool) (a : Fin 2) :
    velocity q a o = q.1.2 + speed o a q.2 := rfl

theorem broken_eq {h : ℝ} (hh : 0 < h) (q : Param d) (o : Bool) (a : Fin 2)
    (hq : |q.2.2| ≤ 1/4) :
    broken h q a (side o*h) =
      q.1.1 + (side o*h-h*q.2.2) • velocity q a o := by
  have e : decide (h*q.2.2 ≤ side o*h) = o := by
    cases o
    · exact decide_eq_false (not_le.mpr (by simp only [side, Bool.false_eq_true, ↓reduceIte];
                                             nlinarith [(abs_le.mp hq).1]))
    exact decide_eq_true (by simp only [side,↓reduceIte]; nlinarith [(abs_le.mp hq).2])
  rw [broken,e]

theorem broken_center {h : ℝ} (hh : 0 < h) (q : Param d) (o : Bool) (a : Fin 2)
    (hq : |q.2.2| ≤ 1/4) (hw : within q o h W) :
    ‖broken h q a (side o*h) - q.1.1‖ ≤ 2*h*W := by
  rw [broken_eq hh q o a hq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have he : |side o*h-h*q.2.2| ≤ 2*h := by
    refine (abs_sub _ _).trans ?_
    rw [side_abs hh,abs_mul,abs_of_pos hh]
    nlinarith
  gcongr
  exact (hw a).2

end KineticRiesz.Pro.Round
