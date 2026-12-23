module

public import KineticRiesz.Pro.ClassExitYoung

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

variable {X : Type*} [MeasurableSpace X]

def weightLaw (μ : Measure X) (G : X → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (G x))

def scoreCost (r : ℝ) (Q : X → ℝ) (z : X) :=
  ENNReal.ofReal (Real.exp (2*|Q z|)) * {z | |Q z| ≤ r}.indicator (1 : X → ℝ≥0∞) z

theorem scoreCost_meas {r : ℝ} {Q : X → ℝ} (hm : Measurable Q) : Measurable (scoreCost r Q) :=
  (measurable_const.mul hm.abs).exp.ennreal_ofReal.mul
    (measurable_one.indicator (measurableSet_le hm.abs measurable_const))

/-- At a fixed time, integrate the sharp ratio estimate against Lebesgue
measure and use the Jacobian bound on the surviving trajectories. -/
theorem residual_lintegral (μ : Measure X) (Y : X → X) (S : Set X)
    {G₀ Gt Q₀ Q P E I D : X → ℝ} {r k c C L : ℝ}
    (hS : MeasurableSet S) (hY : AEMeasurable Y (μ.restrict S)) (hvol : (μ.restrict S).map Y ≤ μ)
    (hG₀ : Measurable G₀) (hGt : Measurable Gt) (hQ₀ : Measurable Q₀) (hQ : Measurable Q)
    (hP : Measurable P) (hE : Measurable E) (hc : 0 < c) (hk : 0 ≤ k)
    (hzero : ∀ z ∉ S, residual c C L (I z) (D z) = 0)
    (hs : ∀ z ∈ S, 0 < G₀ z ∧ 0 < Gt (Y z) ∧ G₀ z ≤ k * Gt (Y z) ∧
      0 ≤ E (Y z) ∧ D z ≤ C + P (Y z) + E (Y z) ∧
      |Q₀ z| ≤ r ∧ |Q (Y z)| ≤ r ∧
      ∃ A, Real.log (G₀ z / Gt (Y z)) = Q (Y z) - Q₀ z - A ∧ |A| ≤ I z) :
    (∫⁻ z, ENNReal.ofReal (residual c C L (I z) (D z)) ∂weightLaw μ G₀) ≤
    ENNReal.ofReal (Real.exp (-L)) * (∫⁻ z, scoreCost r Q₀ z ∂weightLaw μ G₀) +
    (ENNReal.ofReal (Real.exp (-L)) * ((∫⁻ z, ENNReal.ofReal (Real.exp (c * P z)) ∂weightLaw μ Gt) +
      (∫⁻ z, scoreCost r Q z ∂weightLaw μ Gt)) +
      ENNReal.ofReal (c*k) * ∫⁻ z, ENNReal.ofReal (E z) ∂weightLaw μ Gt) := by
  let B := ENNReal.ofReal (Real.exp (-L))
  let H₀ := fun z => B * scoreCost r Q₀ z
  let H := fun z => B * (ENNReal.ofReal (Real.exp (c * P z)) + scoreCost r Q z) +
    ENNReal.ofReal (c*k) * ENNReal.ofReal (E z)
  have h0 : Measurable H₀ := (scoreCost_meas hQ₀).const_mul _
  have hP' : Measurable (fun z => ENNReal.ofReal (Real.exp (c * P z))) :=
    (hP.const_mul _).exp.ennreal_ofReal
  have hm : Measurable H := ((hP'.add (scoreCost_meas hQ)).const_mul _).add (hE.ennreal_ofReal.const_mul _)
  let J := fun z => ENNReal.ofReal (Gt z) * H z
  have hJ : Measurable J := hGt.ennreal_ofReal.mul hm
  let J₀ := fun z => ENNReal.ofReal (G₀ z) * H₀ z
  have hJ₀ : Measurable J₀ := hG₀.ennreal_ofReal.mul h0
  have hpt : ∀ z, ENNReal.ofReal (G₀ z) * ENNReal.ofReal (residual c C L (I z) (D z)) ≤
      J₀ z + S.indicator (J ∘ Y) z := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨hg, hg', hr, he, hd, hq₀, hq, A, ha, hi⟩ := hs z hz
      have h := ENNReal.ofReal_le_ofReal (residual_change (L := L) hg hg' hc he hk hr hd ha hi)
      rw [indicator_of_mem hz]
      unfold J₀ J H₀ H B scoreCost
      simp only [Function.comp_apply, indicator_of_mem (show z ∈ {x | |Q₀ x| ≤ r} from hq₀),
        indicator_of_mem (show Y z ∈ {x | |Q x| ≤ r} from hq), Pi.one_apply, mul_one]
      rw [ENNReal.ofReal_mul hg.le, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hg.le, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hg'.le,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (mul_nonneg hc.le hk)] at h
      exact h
    · rw [hzero z hz, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
  unfold weightLaw
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hG₀.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hJ₀, lintegral_indicator hS, Function.comp_def,
    ← lintegral_map' hJ.aemeasurable hY]
  refine add_le_add ?_ ((lintegral_mono' hvol le_rfl).trans ?_)
  · unfold J₀
    erw [← lintegral_withDensity_eq_lintegral_mul _ hG₀.ennreal_ofReal h0]
    exact (lintegral_const_mul B (scoreCost_meas hQ₀)).le
  · unfold J
    erw [← lintegral_withDensity_eq_lintegral_mul _ hGt.ennreal_ofReal hm]
    unfold H
    erw [lintegral_add_left ((hP'.add (scoreCost_meas hQ)).const_mul _), lintegral_const_mul _ (hP'.add
      (scoreCost_meas hQ)), lintegral_add_left hP', lintegral_const_mul _ hE.ennreal_ofReal]

end KineticRiesz.Pro.Class
