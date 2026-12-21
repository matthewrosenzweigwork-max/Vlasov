module
public import KineticRiesz.Ext.KRLaw.Kernel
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


abbrev Tuple (d n : ℕ) := Fin n → Param d
abbrev RestAt (d : ℕ) (g : Fin k → Fin n) := {i // ¬ ∃ l, g l = i} → Param d

@[expose] def plug (g : Fin k → Fin n) (hg : Function.Injective g)
    (r : RestAt d g) (t : Fin k → Inside d) (z : Config d k) : Tuple d n :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) (fun i => ∃ l, g l = i)).symm
    (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => Param d) (selEquiv g hg)
       (fun l => (z l, t l)), r)

theorem plug_meas (g : Fin k → Fin n) (hg : Function.Injective g) (r : RestAt d g)
    (t : Fin k → Inside d) : Measurable (plug g hg r t) := by
  exact (MeasurableEquiv.piEquivPiSubtypeProd _ _).symm.measurable.comp
    (((MeasurableEquiv.piCongrLeft _ (selEquiv g hg)).measurable.comp
      (Measurable.of_eval fun i => (measurable_pi_apply i).prodMk measurable_const)).prodMk measurable_const)

theorem plug_g (g : Fin k → Fin n) (hg : Function.Injective g) (r : RestAt d g)
    (t : Fin k → Inside d) (z : Config d k) (i : Fin k) : plug g hg r t z (g i) = (z i,t i) :=
  fill_apply_g g hg _ r i

theorem plug_rest (g : Fin k → Fin n) (hg : Function.Injective g) (r : RestAt d g)
    (t : Fin k → Inside d) (z : Config d k) (i : Fin n) (hi : ¬ ∃ l, g l = i) :
    plug g hg r t z i = r ⟨i,hi⟩ := fill_apply_not g hg _ r hi

@[expose] def residual (h : ℝ) (o : Bool) (Y : Tuple d n → Config d (2*n))
    (Q : Tuple d n) (i : Fin n) (a : Fin 2) : Pos d :=
  (Y Q (finProdFinEquiv (a,i))).1 - ((Q i).1.1 + (side o*h - h*(Q i).2.2) • (Q i).1.2)

structure SectionEst (h ε τ : ℝ) (o : Bool) (Y : Tuple d n → Config d (2*n))
    (A : Set (Tuple d n)) : Prop where
  hm : Measurable Y
  hshift : ∀ Q ∈ A, ∀ i, |(Q i).2.2| ≤ 1/4
  hnear : ∀ Q ∈ A, ∀ i a,
    ‖(Y Q (finProdFinEquiv (a,i))).1 - (Q i).1.1‖ < ε ∧
    ‖(Y Q (finProdFinEquiv (a,i))).2 - speed o a (Q i).2 - (Q i).1.2‖ < ε
  flip : ∀ Q ∈ A, ∀ Q' ∈ A, ∀ D : ℝ, 0 ≤ D →
    (∀ i, (Q i).2 = (Q' i).2) → (∀ i, ‖(Q i).1.1 - (Q' i).1.1‖ ≤ h*D) →
    (∀ i, ‖(Q i).1.2 - (Q' i).1.2‖ ≤ D) →
    ∀ i a, ‖residual h o Y Q i a - residual h o Y Q' i a‖ ≤ h*τ*D ∧
      ‖((Y Q (finProdFinEquiv (a,i))).2 - (Q i).1.2) -
         ((Y Q' (finProdFinEquiv (a,i))).2 - (Q' i).1.2)‖ ≤ τ*D


theorem plug_bound {h : ℝ} (hh : 0 < h) (g : Fin k → Fin n) (hg : Function.Injective g)
    (r : RestAt d g) (t : Fin k → Inside d) (z z' : Config d k)
    (i : Fin n) :
    let Q := plug g hg r t (scaleC (2*h) (by positivity) z)
    let Q' := plug g hg r t (scaleC (2*h) (by positivity) z')
    (Q i).2 = (Q' i).2 ∧ ‖(Q i).1.1 - (Q' i).1.1‖ ≤ h*(2*dist z z') ∧
      ‖(Q i).1.2 - (Q' i).1.2‖ ≤ 2*dist z z' := by
  dsimp only
  by_cases hi : ∃ l, g l = i
  · obtain ⟨l,rfl⟩ := hi
    rw [plug_g,plug_g,scaleC_apply,scaleC_apply]
    have hb := dist_le_pi_dist z z' l
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hb
    have ha := max_le_iff.mp hb
    dsimp only
    refine ⟨rfl,?_,by linarith [ha.2,dist_nonneg (x := z) (y := z')]⟩
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    nlinarith [ha.1]
  rw [plug_rest _ _ _ _ _ _ hi,plug_rest _ _ _ _ _ _ hi]
  simp only [sub_self,norm_zero]
  exact ⟨trivial,by positivity,by positivity⟩

end KineticRiesz.Pro.Round
