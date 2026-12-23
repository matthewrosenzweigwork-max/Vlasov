module
public import KineticRiesz.Ext.KRLaw.Geo
public import KineticRiesz.Ext.KRLaw.Ratio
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

variable {h ε : ℝ} {o : Bool} {Y : Tuple d n → Config d (2*n)}
    {A : Set (Tuple d n)}

@[expose] def coef (o : Bool) (u : Inside d) : ℝ := (side o - u.2)/2

theorem coef_le (o : Bool) (u : Inside d) (hu : |u.2| ≤ 1/4) : |coef o u| ≤ 1 := by
  have h : |side o| = 1 := by cases o <;> simp [side]
  rw [coef,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (side o) u.2]

@[expose] def secPiece (Y : Tuple d n → Config d (2*n)) (g : Fin k → Fin n)
    (hg : Function.Injective g) (a : Fin k → Fin 2)
    (r : RestAt d g) (t : Fin k → Inside d) (z : Config d k) : Config d k :=
  fun i => Y (plug g hg r t z) (secIdx g a i)

theorem secPiece_meas (hY : Measurable Y) (g : Fin k → Fin n)
    (hg : Function.Injective g) (a : Fin k → Fin 2) (r : RestAt d g) (t : Fin k → Inside d) :
    Measurable (secPiece Y g hg a r t) :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (secIdx g a i)).comp (hY.comp (plug_meas g hg r t))

@[expose] def deform (Y : Tuple d n → Config d (2*n)) (g : Fin k → Fin n)
    (hg : Function.Injective g) (a : Fin k → Fin 2)
    (r : RestAt d g) (t : Fin k → Inside d) (hh : 0 < h) (o : Bool) (z : Config d k) :
    Config d k :=
  let D := scaleC (d := d) (k := k) (2*h) (by positivity)
  D.symm (secPiece Y g hg a r t (D z)) - shearK (fun i => coef o (t i)) z

theorem deform_apply (Y : Tuple d n → Config d (2*n)) (g : Fin k → Fin n)
    (hg : Function.Injective g) (a : Fin k → Fin 2)
    (r : RestAt d g) (t : Fin k → Inside d) (hh : 0 < h) (o : Bool)
    (z : Config d k) (i : Fin k) :
    let Q := plug g hg r t (scaleC (2*h) (by positivity) z)
    deform Y g hg a r t hh o z i =
      ((2*h)⁻¹ • residual h o Y Q (g i) (a i),
      (Y Q (secIdx g a i)).2 - (Q (g i)).1.2) := by
  dsimp only [deform]
  rw [Pi.sub_apply,scaleC_symm_apply,residual,plug_g,scaleC_apply]
  simp only [secPiece,shearK,secIdx,Prod.mk_sub_mk,Prod.mk.injEq,and_true]
  rw [smul_sub,smul_add,inv_smul_smul₀ (by positivity : 2*h ≠ 0),smul_smul]
  congr 3
  unfold coef
  field_simp


theorem deform_lip {τ : ℝ≥0} (hh : 0 < h) (H : SectionEst h ε (τ/2 : ℝ) o Y A)
    (g : Fin k → Fin n) (hg : Function.Injective g) (a : Fin k → Fin 2)
    (r : RestAt d g) (t : Fin k → Inside d)
    {S : Set (Config d k)} (hS : ∀ z ∈ S, plug g hg r t z ∈ A) :
    LipschitzOnWith τ (deform Y g hg a r t hh o) ((scaleC (2*h) (by positivity)) ⁻¹' S) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have hp := plug_bound hh g hg r t z z'
  have hm := H.flip _ (hS _ hz) _ (hS _ hz') _ (by positivity)
    (fun i => (hp i).1) (fun i => (hp i).2.1) (fun i => (hp i).2.2) (g i) (a i)
  rw [deform_apply,deform_apply]
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos (by positivity : 0 < 2*h)]
  refine max_le ?_ ?_
  · rw [inv_mul_le_iff₀ (by positivity : 0 < 2*h)]
    exact hm.1.trans (by nlinarith [show 0 ≤ h * (τ:ℝ) * dist z z' by positivity])
  exact hm.2.trans (by linarith)

end KineticRiesz.Pro.Round
