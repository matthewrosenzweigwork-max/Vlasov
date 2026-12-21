module
public import KineticRiesz.Ext.KRRec.Small
public import KineticRiesz.Ext.KRRec.Lift
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


@[expose] def Realized (D : FailData d) (j : ℕ) (s lam h B R r K ℓ F U V : ℝ)
    (X : (Fin n → Param d) → Config d (2*n)) (Q : Fin n → Param d) : Prop :=
  (∀ i, Q i ∈ core D j) ∧
  ∃ W x, Traj.Admissible s lam h B R r ℓ U V Q W ∧
    Traj.Motion s lam h B R r K ℓ F (Traj.shift h Q) (Traj.reference h Q W) x ∧
    X Q = x 0

theorem admissible_KL (H : Powers d s a b c η) (hlam : 0 < lam) (hr : 0 < r) (hR : 0 < R)
    (hD : IsFailData d s D) (j : ℕ) (K U V : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set (Fin n → Param d)) (X : (Fin n → Param d) → Config d (2*n)),
    Traj.Params d n s lam (stepH a (2*n)) (sepB c (2*n)) R η r K (stepH (1/s) (2*n))
      (acc d s η lam R c (2*n)) (grad d s η lam R c (2*n)) →
    MeasurableSet A → ENNReal.ofReal (Real.exp (-((2*n:ℕ):ℝ))) ≤ iid D j n A →
    Measurable X → (∀ᵐ w ∂iid D j n, w ∈ A →
      Realized D j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
        (acc d s η lam R c (2*n)) U V X w) →
    IsProbabilityMeasure (mixed D s lam (stepH a (2*n)) j A X) ∧
    (∃ g : Config d (2*n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
      roundLawGen s lam a (params D j) (fun w => w ∈ A) X =
        (prodLaw (failF D s) (2*n)).withDensity fun Z => ENNReal.ofReal (g Z)) ∧
    klDiv (roundLawGen s lam a (params D j) (fun w => w ∈ A) X) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) ∧
    klDiv (mixed D s lam (stepH a (2*n)) j A X) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) := by

  obtain ⟨ε,β,hε,hβ,hlo⟩ := uniform_lower H.hd hD j
  filter_upwards [fullKL H hlam hr hR hD j hβ,eventual_small H lam R r U K V hε]
    with n HK hev A X ht hA hA' hm hx
  obtain ⟨hloss,hpos,hvel⟩ := hev
  refine HK A X hA hA' hm ?_ ?_
  · filter_upwards [hx] with w hw hw'
    obtain ⟨_,W,x,hq,hz,he⟩ := hw hw'
    exact motion_feasible ht hq hz he
  · rw [roundLawGen_eq]
    refine ae_lower H.hs H.hsd hlam ht.hh (isCcProbDensity_failF H.hd hD).1.continuous hA hm ?_
    filter_upwards [hx] with w hw hw'
    obtain ⟨hcore,W,x,hq,hz,he⟩ := hw hw'
    exact ⟨x,he.symm ▸ hz.hsol,motion_end ht hq hz hcore hloss hpos hvel hlo⟩

#check admissible_KL
#print axioms admissible_KL

end KineticRiesz.Pro.Round.Recovery
