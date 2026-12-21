module

public import KineticRiesz.Pro.ClassDyadicSum
public import KineticRiesz.Pro.ClassLogBudget

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


theorem force_excess {n K L ξ : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hL : L ≤ n^(1/32:ℝ))
    (hξ : ξ ≤ 1/32) : K*L ≤ n^(1/4:ℝ) + n^(-ξ)*K^(8/5:ℝ) := by
  have hn0 : 0 < n := by linarith
  refine (mul_le_mul_of_nonneg_left hL hK).trans ?_
  by_cases h : K ≤ n^(1/8:ℝ)
  · refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_add_of_le_of_nonneg ?_
      (by positivity))
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  · have hK' : 0 < K := by linarith [show 0 < n^(1/8:ℝ) by positivity]
    have h' := Real.rpow_le_rpow (by positivity) (le_of_not_ge h) (show 0 ≤ (3/5:ℝ) by norm_num)
    rw [← Real.rpow_mul hn0.le] at h'
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ K * n^(-ξ+(1/8)*(3/5)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hK
      _ ≤ K * (n^(-ξ) * K^(3/5:ℝ)) := by rw [Real.rpow_add hn0]; gcongr
      _ = _ := by
        rw [show (8/5:ℝ) = 1 + 3/5 by norm_num,Real.rpow_add hK',Real.rpow_one]
        ring

theorem scale_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : X → ℝ} {L : ℕ → X → ℝ} (hm : Measurable K) (hm' : ∀ k, Measurable (L k))
    (h0 : ∀ x, 0 ≤ K x) (h0' : ∀ k x, 0 ≤ L k x)
    {C b p : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hs : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (K x * L k x) ∂μ ≤ ENNReal.ofReal (C * (b / 2^k)^p))
    (S : Finset ℕ) :
    ∫⁻ x, ENNReal.ofReal (K x * ∑ k ∈ S, L k x) ∂μ ≤
      ENNReal.ofReal (C * ∑ k ∈ S, (b/2^k)^p) := by
  have he (x : X) : ENNReal.ofReal (K x * ∑ k ∈ S, L k x) =
      ∑ k ∈ S, ENNReal.ofReal (K x * L k x) := by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (h0 x) (h0' k x))]
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun k _ => (show Measurable (fun x => ENNReal.ofReal (K x * L k x)) from (hm.mul (hm' k)).ennreal_ofReal)),
    Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  exact Finset.sum_le_sum fun k _ => hs k

theorem scale_sup {a b C r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C)
    (hr : r*(a+1) < 1/32) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ → ℝ) (S : Finset ℕ),
    (∀ k : ℕ, L k ≤ C * (1+Real.log n)^C * (b/2^k)^(-a)) →
    (∀ k ∈ S, (n:ℝ)^(-r) ≤ b/2^k) → ∑ k ∈ S, L k ≤ (n:ℝ)^(1/32:ℝ) := by
  obtain ⟨B,hB,h⟩ := dyad_large hb (show 0 < (1:ℝ) by norm_num) ha
  filter_upwards [log_power_budget (mul_pos hC hB) hC hr,eventually_ge_atTop 1] with n hlog hn
  intro L S hL hS
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_nonneg hn'
  refine (Finset.sum_le_sum (fun k _ => hL k)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h _ _ (by positivity) hS) (by positivity)).trans ?_
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ)),neg_mul_neg]
  exact le_trans (by ring_nf; exact le_rfl) hlog

end KineticRiesz.Pro.Class
