module

public import KineticRiesz.Pro.ClassPairMoment
public import KineticRiesz.Pro.ClassPairData
public import KineticRiesz.Pro.ClassExitScore

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open ProbabilityTheory KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {n : ℕ}


/-- The two bounds of lem:mom, with a common rate parameter. -/
structure PairTail {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (Q : Ω → ℝ)
    (c C R : ℝ) : Prop where
  meas : Measurable Q
  tail : ∀ u : ℝ, 1 ≤ u → u ≤ R →
    ν {x | u < |Q x|} ≤ ENNReal.ofReal (C * Real.exp (-(2*c)*u))
  cost : ∫⁻ x, ENNReal.ofReal (Real.exp (c * |Q x|)) *
      {x | |Q x| ≤ R}.indicator 1 x ∂ν ≤ ENNReal.ofReal C

theorem pair_tails.{u} (E : Type u) [MeasurableSpace E] :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 < B → ∀ L ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (μ : Fin n → Measure E)
      [∀ i, IsProbabilityMeasure (μ i)] (b : Fin n → Fin n → E → E → ℝ),
      PairData μ b B (L * (1 + Real.log n) ^ L) ((n : ℝ) ^ (1 - ε)) →
      PairTail (Measure.pi μ) (ustatNonident b (fun i x => x i))
        (c/B) C (Real.log n ^ 2) := by
  obtain ⟨A,hA,_,c,hc,ht⟩ := KineticRiesz.Impl.lem_mom.{u,u,u,u}
  refine ⟨c/2, by positivity, ?_⟩
  intro B hB L ε hε
  obtain ⟨N,K,hK⟩ := ht B hB L ε hε
  refine ⟨max A K, lt_max_of_lt_left hA, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro μ _ b hb
  obtain ⟨h1,h2⟩ := hK (Measure.pi μ) n (fun i x => x i) μ b hn
    (fun i => measurable_pi_apply i) (Triple.ind_coords μ)
    (fun i => (measurePreserving_eval μ i).map_eq) hb.centered hb.normB hb.normL hb.normM
  refine ⟨hb.stat_meas, ?_, ?_⟩
  · intro u hu hu'
    refine (h1 u hu hu').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -c * u / B = -(2 * (c / 2 / B)) * u by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · rw [show c / 2 / B = c / (2 * B) by ring]
    exact h2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem PairTail.correction {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Q : Ω → ℝ} {c C R K r : ℝ} (h : PairTail ν Q c C R)
    (hc : 2 ≤ c) (hk : K ≤ 2*c) (hr : 1 ≤ r/2) (hr' : r ≤ R) :
    (∫⁻ x, scoreCost r Q x ∂ν) ≤ ENNReal.ofReal C ∧
    ν {x | r/2 < |Q x|} ≤ ENNReal.ofReal (C * Real.exp (-K*(r/2))) := by
  refine ⟨(correction_cost hr' hc).trans h.cost, ?_⟩
  refine (h.tail _ hr (by linarith)).trans ?_
  by_cases hC : 0 ≤ C
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk) (by linarith))) hC)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hC).le (Real.exp_pos _).le)]
    exact bot_le

end KineticRiesz.Pro.Class
