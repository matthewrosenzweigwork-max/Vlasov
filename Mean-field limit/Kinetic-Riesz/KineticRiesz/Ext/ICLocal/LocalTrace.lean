module
public import KineticRiesz.Ext.ICLocal.Integration
public import KineticRiesz.Ext.ICLocal.Lower

/-! Local trace bound for the finite supporting slopes of IC.1.
No differentiability of the matrix field is used here. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.IC
open MeasureTheory Filter Set Metric Topology
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem local_trace (F : X → X) (hF : ContDiff ℝ 1 F)
    (hD : ∀ x i, 0 ≤ fderiv ℝ (fun z => F z i) x (EuclideanSpace.single i 1))
    (p q : X) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ x ∈ ball (0:X) 1, inner ℝ p x - ε ≤ inner ℝ (F x) x)
    (hq : ∀ x ∈ ball (0:X) 1, inner ℝ q x - ε ≤ inner ℝ (F x) x) :
    (volume.real (ball (0:X) (1/8)) / 4) * ‖p-q‖ -
      4 * volume.real (ball (0:X) 1) * ε ≤
    ∫ x in ball (0:X) 1, ∑ i, fderiv ℝ (fun z => F z i) x (EuclideanSpace.single i 1) := by
  refine le_trans ?_ (weighted_trace F hF hD q)
  obtain ⟨a,ha,hu⟩ := cone_center (p-q)
  let S := ball a (1/8)
  let B := ball (0:X) 1
  have hsub : S ⊆ B := fun x hx => (cone_bound _ _ ha hu x hx).1
  have hm : MeasurableSet S := measurableSet_ball
  let U := fun x : X => 4 * traceWeight x * inner ℝ (F x - q) x
  have hU : IntegrableOn U B :=
    integrableOn_unit_ball ((continuous_const.mul traceWeight_continuous).mul
      ((hF.continuous.sub continuous_const).inner continuous_id))
  have hc (c : ℝ) : IntegrableOn (fun _ : X => c) B :=
    integrableOn_unit_ball continuous_const
  have he : (∫ x in B, S.indicator (fun _ : X => ‖p-q‖ / 4) x) ≤
      ∫ x in B, U x + 4 * ε := by
    refine setIntegral_mono_on ((hc _).indicator hm) (hU.add (hc _)) measurableSet_ball ?_
    intro x hx
    have hw : 0 ≤ traceWeight x := le_max_right _ _
    have hw1 := weight_le_one x
    have hbase : 4 * traceWeight x * inner ℝ (F x - q) x + 4 * ε ≥
        4 * traceWeight x * (inner ℝ (F x - q) x + ε) := by
      nlinarith [mul_le_mul_of_nonneg_right hw1 hε]
    refine le_trans ?_ hbase
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs]
      obtain ⟨_,hb,hd⟩ := cone_bound _ _ ha hu x hs
      rw [inner_sub_left] at hd
      have h₁ : ‖p-q‖ / 4 ≤ inner ℝ (F x - q) x + ε := by
        rw [inner_sub_left]
        linarith [hp x hx]
      exact h₁.trans (le_mul_of_one_le_left (le_trans (by positivity) h₁) (by linarith))
    · rw [indicator_of_notMem hs]
      refine mul_nonneg (by positivity) ?_
      rw [inner_sub_left]
      linarith [hq x hx]
  rw [setIntegral_indicator hm, inter_eq_self_of_subset_right hsub, setIntegral_const,
    integral_add hU (hc _), setIntegral_const, smul_eq_mul, smul_eq_mul] at he
  have hvol : volume.real S = volume.real (ball (0:X) (1/8)) := by
    simp only [S, Measure.real, Measure.addHaar_ball_center volume a]
  rw [hvol] at he
  change volume.real (ball (0:X) (1/8)) / 4 * ‖p-q‖ - 4 * volume.real B * ε ≤ ∫ x in B, U x
  linarith

#print axioms local_trace
end KineticRiesz.Pro.IC
