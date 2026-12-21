module
public import KineticRiesz.Ext.KRLaw.Admit
public import KineticRiesz.LaneG.FailureNearFieldMean
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two-group deletion estimate controls the near field at a broken endpoint.
Here the two groups may use independent macroscopic encounter times. -/

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}


@[expose] def crossCost (s r : ℝ) (x : Pos d) : ℝ :=
  (ball (0 : Pos d) (2 * r)).indicator (fun y => 2 ^ s * rieszPotential s y) x

theorem crossCost_meas (s r : ℝ) : Measurable (crossCost (d := d) s r) :=
  (measurable_const.mul ((measurable_gRad s).comp measurable_norm)).indicator measurableSet_ball

theorem crossCost_nonneg {s : ℝ} (hs : 0 < s) (r : ℝ) (x : Pos d) :
    0 ≤ crossCost s r x := by
  refine indicator_nonneg (fun z _ => ?_) _
  rw [rieszPotential_eq_gRad, gRad, ite_eq_right hs.ne']
  positivity

theorem crossCost_eq {s r : ℝ} (hs : 0 < s) {x : Pos d} (hx : 0 < ‖x‖) :
    (if ‖x‖ < 2*r then gRad s (‖x‖ / 2) else 0) = crossCost s r x := by
  simp only [crossCost, indicator, mem_ball_zero_iff]
  split_ifs
  · rw [gRad_half_eq hs hx, rieszPotential_eq_gRad, gRad, ite_eq_right hs.ne']
    ring
  · rfl

theorem small_crossCost (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {C ε : ℝ≥0∞} (hC : C ≠ ∞) (hε : 0 < ε) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      C * (∫⁻ x : Pos d, ENNReal.ofReal (crossCost s r x)) ≤ ε := by
  let a : ℕ → ℝ := fun k => ((k:ℝ)+2)⁻¹
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  let g := (ball (0 : Pos d) 1).indicator (fun x => ENNReal.ofReal ((2:ℝ)^s) *
    ENNReal.ofReal (rieszPotential s x))
  have hg : (∫⁻ x, g x) ≠ ∞ := by
    dsimp [g]
    rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _
      (show Measurable (fun x : Pos d => ENNReal.ofReal (rieszPotential s x)) from
        ENNReal.measurable_ofReal.comp ((measurable_gRad s).comp measurable_norm))]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (rieszPotential_ball_ne_top (Or.inl ⟨hs,hsd⟩))
  have hm : ∀ k, ∀ᵐ x : Pos d, ENNReal.ofReal (crossCost s (a k) x) ≤ g x := by
    intro k
    apply Eventually.of_forall
    intro x
    have ha' : 2 * a k ≤ 1 := by
      simp only [a, ← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    by_cases hx : x ∈ ball (0 : Pos d) (2*a k)
    · simp only [crossCost,g,indicator_of_mem hx,indicator_of_mem (ball_subset_ball ha' hx),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^s), le_refl]
    · simp [crossCost,indicator_of_notMem hx]
  have hl : ∀ᵐ x : Pos d, Tendsto (fun k => ENNReal.ofReal (crossCost s (a k) x))
      atTop (𝓝 0) := by
    have : Nontrivial (Pos d) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    have hz : ∀ᵐ x : Pos d, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually (ge_mem_nhds (half_pos (norm_pos_iff.mpr hx)))] with k hk
    have hx' : x ∉ ball (0 : Pos d) (2*a k) := by rw [mem_ball_zero_iff]; linarith
    simp [crossCost,indicator_of_notMem hx']
  have ht : Tendsto (fun k => ∫⁻ x : Pos d, ENNReal.ofReal (crossCost s (a k) x)) atTop
      (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure (Pos d)))
      (F := fun k x => ENNReal.ofReal (crossCost s (a k) x)) (f := fun _ => 0)
      g (fun k => ENNReal.measurable_ofReal.comp (crossCost_meas _ _)) hm hg hl
  have ht' := ENNReal.Tendsto.const_mul ht (Or.inr hC)
  rw [mul_zero] at ht'
  obtain ⟨k,hk,hk'⟩ := ((ha.eventually (ge_mem_nhds hR)).and
    (ht'.eventually (ge_mem_nhds hε))).exists
  exact ⟨a k, by unfold a; positivity, hk, hk'⟩

end KineticRiesz.Pro.Round

