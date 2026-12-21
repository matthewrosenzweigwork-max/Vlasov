module

public import KineticRiesz.Pro.ClassExitMesh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz.Impl.LaneA.ThClass

theorem moving_exit_rate_real {n H K l γ T B C : ℝ} (hn : 1 ≤ n)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (hH : 1 + 3*l + B + γ ≤ H/2) (hK : 3*l + B + γ ≤ K*l/2) :
    (n * (C * n ^ (-H/2)) + C * n ^ (-(K*l/2))) +
      (⌈T / n ^ (-B)⌉₊ : ℝ) * (n ^ (3*l) * (n * (C*n ^ (-H/2)) + C * n ^ (-(K*l/2)))) ≤
    ((T+2) * (2*C)) * n ^ (-γ) := by
  have hn0 := zero_lt_one.trans_le hn
  let p := 3*l + B
  have hp0 : 0 ≤ p := by unfold p; positivity
  let D := n * (C*n ^ (-H/2)) + C * n ^ (-(K*l/2))
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hD : D ≤ (2*C)*n ^ (-γ-p) := by
    have h1 : n * n ^ (-H/2) ≤ n ^ (-γ-p) := by
      calc _ = n ^ (1 + -H/2) := by rw [Real.rpow_add hn0, Real.rpow_one]
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by unfold p; linarith)
    have h2 : n ^ (-(K*l/2)) ≤ n ^ (-γ-p) := Real.rpow_le_rpow_of_exponent_le hn
      (by unfold p; linarith)
    unfold D
    linarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hC]
  have hnb : 1 ≤ n ^ B := Real.one_le_rpow hn hB
  have hnp : 1 ≤ n ^ p := Real.one_le_rpow hn hp0
  have hJ : (⌈T / n ^ (-B)⌉₊ : ℝ) ≤ (T+1)*n^B := by
    have h := (Nat.ceil_lt_add_one (div_nonneg hT (Real.rpow_nonneg hn0.le (-B)))).le
    rw [Real.rpow_neg hn0.le, div_inv_eq_mul] at h ⊢
    linarith
  have hcost : 1 + (⌈T / n ^ (-B)⌉₊ : ℝ) * n^(3*l) ≤ (T+2)*n^p := by
    refine (add_le_add hnp (mul_le_mul_of_nonneg_right hJ (by positivity))).trans ?_
    have he : n^B * n^(3*l) = n^p := by rw [← Real.rpow_add hn0, add_comm]
    rw [mul_assoc, he]; exact le_of_eq (by ring)
  calc D + (⌈T / n ^ (-B)⌉₊ : ℝ) * (n ^ (3*l) * D) = (1 + (⌈T / n ^ (-B)⌉₊ : ℝ)* n^(3*l))*D := by ring
       _ ≤ (T+2)*n^p * ((2*C)*n ^ (-γ-p)) := mul_le_mul hcost hD hD0 (by positivity)
       _ = _ := by
          have he : n^p * n ^ (-γ-p) = n ^ (-γ) := by rw [← Real.rpow_add hn0]; congr 1; ring
          rw [← he]; ring

theorem moving_exit_rate {n : ℕ} {H K l γ T B C : ℝ} (hn : 1 ≤ (n : ℝ))
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (hH : 1 + 3*l + B + γ ≤ H/2) (hK : 3*l + B + γ ≤ K*l/2) :
    ((n : ℝ≥0∞) * ENNReal.ofReal (C * (n : ℝ) ^ (-H/2)) + ENNReal.ofReal (C * (n : ℝ) ^ (-(K*l/2)))) +
      (⌈T / (n : ℝ) ^ (-B)⌉₊ : ℝ≥0∞) * (ENNReal.ofReal ((n : ℝ) ^ (3*l)) *
        ((n : ℝ≥0∞) * ENNReal.ofReal (C * (n : ℝ) ^ (-H/2)) + ENNReal.ofReal (C * (n : ℝ) ^ (-(K*l/2))))) ≤
    ENNReal.ofReal (((T+2) * (2*C)) * (n : ℝ) ^ (-γ)) := by
  rw [natCast_mul_ofReal n (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), natCast_mul_ofReal _ (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (moving_exit_rate_real hn hT hB hl hC hH hK)

/-- Choose the integral-exit exponent only after the constants of the
exponential moment have been fixed. -/
theorem choose_exit_rate {T c C ξ l m : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hl : 0 < l)
    (hξ : 3*l < ξ) (hm : 0 < m) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ m ∧ 3*l + γ ≤ ξ ∧
      ∀ᶠ n : ℕ in atTop, ((C + 3*(γ * Real.log n)/c)*T + 1/c) * Real.exp ((2/c)*T) < l * Real.log n := by
  let a := (3*T/c) * Real.exp ((2/c)*T)
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : 0 < 1 + a := by positivity
  set γ := min m (min (ξ-3*l) (l / (1 + a))) with hγ
  have hγ0 : 0 < γ := lt_min hm (lt_min (sub_pos.mpr hξ) (by positivity))
  have hγ1 := (le_div_iff₀ h1).mp (show γ ≤ l/(1+a) from
    (min_le_right _ _).trans (min_le_right _ _))
  have hden : 0 < l - γ*a := by linarith
  have hγξ : γ ≤ ξ - 3*l := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨γ, hγ0, min_le_left _ _, by linarith, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (((C*T + 1/c) * Real.exp ((2/c)*T)) /
      (l - γ*a)))] with n hn
  have h := (div_lt_iff₀ hden).mp hn
  unfold a at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end KineticRiesz.Pro.Class
