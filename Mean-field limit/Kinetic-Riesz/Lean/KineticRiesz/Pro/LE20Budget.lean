module

public import KineticRiesz.Pro.LE20Time

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

theorem le20_budget {R T Tst r b1 : ℝ} (hR : 0 ≤ R) (hT : T < Tst) (hr : 0 < r) (hb1 : 0 < b1) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ b1 ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      b ≤ 1/2 ∧ Real.sqrt b ≤ r ∧ T + Real.sqrt b ≤ Tst ∧
      ∀ u ∈ Ioc 0 (Real.sqrt b), 2*b + 4*R*u ≤ 1 := by
  have hD : 0 < Tst - T := sub_pos.2 hT
  have hR1 : 0 < 8*(1+R) := by positivity
  let r' := min r (min (Tst - T) (1 / (8*(1+R))))
  have hr' : 0 < r' := lt_min hr (lt_min hD (by positivity))
  refine ⟨min b1 (min (1/4) (r'^2)), lt_min hb1 (lt_min (by norm_num) (by positivity)),
    min_le_left _ _, ?_⟩
  intro b _ hb
  have hb' := hb.trans (min_le_right _ _)
  have hb4 : b ≤ 1/4 := hb'.trans (min_le_left _ _)
  have hs : Real.sqrt b ≤ r' := by
    refine (Real.sqrt_le_sqrt (hb'.trans (min_le_right _ _))).trans ?_
    rw [Real.sqrt_sq hr'.le]
  have hs' := hs.trans (min_le_right _ _)
  have hsT := hs'.trans (min_le_left _ _)
  refine ⟨by linarith, hs.trans (min_le_left _ _), by linarith, ?_⟩
  intro u hu
  have hu' := (le_div_iff₀ hR1).1 (hu.2.trans (hs'.trans (min_le_right _ _)))
  nlinarith [hu.1]

end

end KineticRiesz.Impl.LaneP.LemEst
