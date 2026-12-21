module

public import KineticRiesz.Impl.LaneC.RegularRemainder
public import KineticRiesz.Impl.LaneC.SquareRows
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Integral

/-! A uniform row estimate: the phase probability projects to a spatial
measure dominated by M dx. Compact support is not required here. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Radial
open MeasureTheory Real Set Metric
open KineticRiesz.Impl.LaneC.Elimination
open scoped ENNReal

variable {d : ℕ} {α s δ : ℝ} {ρ : Measure (Space d)} [IsProbabilityMeasure ρ]
  {M : ℝ≥0∞}

theorem inverse_rows (hα0 : 0 < α) (hα : α < d) (hρ : ρ ≤ M • volume) (hM : M ≠ ∞) :
    ∃ C : ℝ, ∀ x : Space d,
      Integrable (fun y => ‖x-y‖^(-α)) ρ ∧ (∫ y, ‖x-y‖^(-α) ∂ρ) ≤ C := by
  let g := fun u : Space d => ‖u‖^(-α)
  let k := (ball (0 : Space d) 1).indicator g
  have hfin : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hd : 0 < d := by exact_mod_cast hα0.trans hα
  have hgi : IntegrableOn g (ball (0 : Space d) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := α) (by rw [hfin]; exact hd)
      (by rw [hfin]; exact hα) (ae_of_all _ fun u => ?_)
        (measurable_norm.pow_const (-α)).aestronglyMeasurable
    rw [Real.norm_of_nonneg (show 0 ≤ g u by unfold g; positivity),one_mul]
  have hk : Integrable k volume := hgi.integrable_indicator measurableSet_ball
  have hk0 (u : Space d) : 0 ≤ k u := by
    by_cases hu : u ∈ ball (0 : Space d) 1 <;> simp [k,hu,g]; positivity
  refine ⟨1 + M.toReal * ∫ u, k u,fun x => ?_⟩
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space d)) x
  have hi : Integrable (fun y => k (x-y)) volume := hmp.integrable_comp_of_integrable hk
  have hj : Integrable (fun y => k (x-y)) (M • volume) := hi.smul_measure hM
  have he : (∫ y, k (x-y) ∂ρ) ≤ M.toReal * ∫ u, k u := by
    refine (integral_mono_measure hρ (ae_of_all _ fun y => hk0 (x-y)) hj).trans_eq ?_
    rw [integral_smul_measure,smul_eq_mul,mp_mean hmp hk]
  have ht (y : Space d) : ‖x-y‖^(-α) ≤ 1 + k (x-y) := by
    by_cases hu : (x-y) ∈ ball (0 : Space d) 1
    · rw [show k (x-y) = ‖x-y‖^(-α) from indicator_of_mem hu g]
      exact le_add_of_nonneg_left zero_le_one
    · rw [show k (x-y) = 0 from indicator_of_notMem hu g,add_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by simpa using hu) (by linarith)
  have hi' : Integrable (fun y => k (x-y)) ρ := hj.mono_measure hρ
  have hj' : Integrable (fun y => 1 + k (x-y)) ρ := (integrable_const (μ := ρ) (1 : ℝ)).add hi'
  have hf : Integrable (fun y => ‖x-y‖^(-α)) ρ := by
    refine hj'.mono' ((((measurable_const (a := x)).sub measurable_id).norm.pow_const (-α)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact ht y
  refine ⟨hf,(integral_mono hf hj' ht).trans ?_⟩
  change (∫ y, 1 + k (x-y) ∂ρ) ≤ _
  rw [integral_add (integrable_const _) hi',integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl he

theorem gap_meas (s δ : ℝ) : Measurable (gap s δ) := by
  unfold gap val reg
  by_cases hs : s = 0 <;> simp only [hs, ite_true, ite_false]
  all_goals
    apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    fun_prop

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem gap_rows (posMap : X → Space d) (hm : Measurable posMap) (hposMap : μ.map posMap = ρ)
    (hρ : ρ ≤ M • volume) (hM : M ≠ ∞)
    (hs0 : 0 ≤ s) (hs : s < (d : ℝ) / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Rows μ (fun x y => gap s δ ‖posMap x - posMap y‖) ε := by
  let θ := min 1 (((d : ℝ) - 2*s)/8)
  have hθ : 0 < θ := lt_min one_pos (by linarith)
  have ht : θ ≤ 1 := min_le_left _ _
  let a := 2*s + 4*θ
  have ha : 0 < a := by unfold a; positivity
  have had : a < d := by
    have h : θ ≤ ((d : ℝ)-2*s)/8 := min_le_right _ _
    unfold a; linarith
  obtain ⟨C,hC⟩ := inverse_rows ha had hρ hM
  obtain ⟨δ,hδ,hδ'⟩ := choose_scale (C := C) hθ hε
  have hg : Measurable (fun p : X × X => gap s δ ‖posMap p.1 - posMap p.2‖) :=
    (gap_meas _ _).comp (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).norm)
  have hmp : MeasurePreserving posMap μ ρ := ⟨hm,hposMap⟩
  have aux (x : X) : Integrable (fun y => gap s δ ‖posMap x - posMap y‖ ^ 2) μ ∧
      (∫ y, gap s δ ‖posMap x - posMap y‖ ^ 2 ∂μ) ≤ ε ^ 2 := by
    let F := fun y : Space d => ‖posMap x - y‖ ^ (-a)
    have hi : Integrable F ρ := (hC (posMap x)).1
    have hj : Integrable (fun y => scale θ δ ^ 2 * F (posMap y)) μ :=
      (hmp.integrable_comp_of_integrable hi).const_mul _
    have hpt (y : X) : gap s δ ‖posMap x - posMap y‖ ^ 2 ≤ scale θ δ ^ 2 * F (posMap y) :=
      gap_rate_square hs0 hδ hθ ht (norm_nonneg (posMap x - posMap y))
    have hx : Measurable (fun y => gap s δ ‖posMap x - posMap y‖) :=
      (gap_meas _ _).comp (((measurable_const (a := posMap x)).sub hm).norm)
    have hk : Integrable (fun y => gap s δ ‖posMap x - posMap y‖ ^ 2) μ := by
      refine hj.mono' (hx.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt y
    refine ⟨hk,(integral_mono hk hj hpt).trans ?_⟩
    rw [integral_const_mul,mp_mean hmp hi]
    exact (mul_le_mul_of_nonneg_left (hC (posMap x)).2 (sq_nonneg _)).trans hδ'
  refine ⟨δ,hδ,hε,hg,?_,fun x => (aux x).1,fun x => (aux x).2⟩
  intro x y
  rw [norm_sub_rev]

end KineticRiesz.Impl.LaneC.Radial
