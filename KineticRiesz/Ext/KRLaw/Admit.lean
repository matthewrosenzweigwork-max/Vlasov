module
public import KineticRiesz.Ext.KRLaw.Data
public import KineticRiesz.LaneG.RoundSep
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.Round

@[expose] def times (h B V : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊h*(2*V)/B+1⌋) ⌊h*(2*V)/B+1⌋

@[expose] def compat (h B V : ℝ) (x y : Param d) : Prop :=
  ∀ i l : Fin 2, ∀ k ∈ times h B V,
    9*B ≤ ‖broken h x i (k*(B/(2*V))) - broken h y l (k*(B/(2*V)))‖

@[expose] def admitR (h B V : ℝ) (G : Set (Param d)) (ω : Fin n → Param d) : Prop :=
  (∀ i, ω i ∈ G) ∧ ω ∈ relSepSet (compat h B V) (Fin n)

theorem velocity_meas (i : Fin 2) (o : Bool) :
    Measurable (fun q : Param d => velocity q i o) := by
  cases o <;> simp only [velocity, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem broken_meas (h : ℝ) (i : Fin 2) (t : ℝ) :
    Measurable (fun q : Param d => broken h q i t) := by
  have hv : Measurable (fun q : Param d => velocity q i (decide (h * q.2.2 ≤ t))) := by
    rw [show (fun q : Param d => velocity q i (decide (h * q.2.2 ≤ t))) =
      (fun q => if h * q.2.2 ≤ t then velocity q i true else velocity q i false) from by
        funext q; by_cases hq : h * q.2.2 ≤ t <;> simp [hq]]
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (velocity_meas _ _) (velocity_meas _ _)
  unfold broken
  exact (measurable_fst.comp measurable_fst).add (Measurable.smul (show Measurable (fun q : Param d => t - h * q.2.2) from by fun_prop) hv)

theorem compat_meas (h B V : ℝ) :
    MeasurableSet {p : Param d × Param d | compat h B V p.1 p.2} := by
  simp only [compat, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (((broken_meas _ _ _).comp measurable_fst).sub
        ((broken_meas _ _ _).comp measurable_snd)).norm

theorem compat_symm {h B V : ℝ} (x y : Param d) (hxy : compat h B V x y) : compat h B V y x := by
  intro i l k hk
  rw [norm_sub_rev]
  exact hxy l i k hk

theorem admit_meas (h B V : ℝ) {G : Set (Param d)} (hG : MeasurableSet G) :
    MeasurableSet {ω : Fin n → Param d | admitR h B V G ω} := by
  simp only [admitR, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurable_pi_apply i hG).inter
    (measurableSet_relSepSet (compat_meas h B V) _)

theorem broken_lip {V : ℝ} (h : ℝ) (x : Param d) (i : Fin 2) (hv : ∀ o, ‖velocity x i o‖ ≤ V)
    (t u : ℝ) : ‖broken h x i t - broken h x i u‖ ≤ V * |t-u| := by
  have h1 : ∀ a : ℝ, ∀ o : Bool, ‖a • velocity x i o‖ ≤ |a| * V := fun a o => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv o) (abs_nonneg _)
  unfold broken
  rw [add_sub_add_left_eq_sub]
  by_cases ht : h * x.2.2 ≤ t <;> by_cases hu : h * x.2.2 ≤ u <;> simp only [ht,hu,
    decide_true,decide_false]
  · rw [← sub_smul, sub_sub_sub_cancel_right, mul_comm]
    exact h1 _ _
  · refine (norm_sub_le _ _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_of_neg (sub_neg.mpr (lt_of_not_ge hu)),
      abs_of_nonneg (by linarith : 0 ≤ t-u)]
    ring
  · refine (norm_sub_le _ _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans_eq ?_)
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ht)), abs_of_nonneg (sub_nonneg.mpr hu),
      abs_of_nonpos (by linarith : t-u ≤ 0)]
    ring
  · rw [← sub_smul, sub_sub_sub_cancel_right, mul_comm]
    exact h1 _ _

theorem compat_separation {h B V : ℝ} (hV : 0 < V) (hB : 0 < B)
    {x y : Param d} (hc : compat h B V x y) (i l : Fin 2)
    (hv : ∀ o, ‖velocity x i o‖ ≤ V) (hw : ∀ o, ‖velocity y l o‖ ≤ V)
    {t : ℝ} (ht : t ∈ Icc (-h) h) :
    8*B ≤ ‖broken h x i t - broken h y l t‖ := by
  by_contra! hbad
  obtain ⟨k,hk,hk'⟩ := exists_mesh_close (fun t => broken h x i t - broken h y l t)
    (show 0 < 2*V by positivity) hB (by
      intro u v
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      linarith [broken_lip h x i hv u v,broken_lip h y l hw u v]) ht hbad
  have hk1 : k ∈ times h B V := by
    have hl := Int.le_floor.mpr (show ((-k : ℤ) : ℝ) ≤ h*(2*V)/B+1 from by
      rw [Int.cast_neg]; exact (neg_le_abs _).trans hk)
    exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr ((le_abs_self _).trans hk)⟩
  exact (hc i l k hk1).not_gt hk'

end KineticRiesz.Pro.Round
