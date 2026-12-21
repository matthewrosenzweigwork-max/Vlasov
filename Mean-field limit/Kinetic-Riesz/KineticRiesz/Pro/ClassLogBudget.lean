module

public import KineticRiesz.Impl.LemMom

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


theorem log_power_budget {A C r t : ℝ} (hA : 0 < A) (hC : 0 < C) (hrt : r < t) :
    ∀ᶠ n : ℕ in atTop, A * (1 + Real.log n)^C * (n:ℝ)^r ≤ (n:ℝ)^t := by
  let δ := (t-r)/(2*C)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrt) (by positivity)
  have hδC : δ*C = (t-r)/2 := by unfold δ; field_simp
  have hε : 0 < t-(δ*C+r) := by linarith
  obtain ⟨N,hN⟩ := KineticRiesz.Impl.LemMom.eventually_rpow_neg_le _ (A * (1+1/δ)^C) 1 hε zero_lt_one
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn'
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hx
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hx
  calc
    _ ≤ A * ((1 + 1/δ) * (n:ℝ)^δ)^C * (n:ℝ)^r := by
      gcongr
      exact KineticRiesz.Impl.LemMom.one_add_log_le _ _ hδ hx
    _ = (A * (1 + 1/δ)^C * (n:ℝ)^(-(t-(δ*C+r)))) * (n:ℝ)^t := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]
      rw [mul_assoc (A * (1 + 1/δ)^C), ← Real.rpow_add hn0, show -(t-(δ*C+r))+t = δ*C+r by ring]
      rw [Real.rpow_add hn0]
      ring
    _ ≤ (n:ℝ)^t := mul_le_of_le_one_left (by positivity) (hN n hn)

theorem squarelog_exp_small {c ξ : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ^ 2 ∧
      Real.exp (-(2*c)*(Real.log n ^ 2)) ≤ ((n:ℝ)^(-ξ))^2 := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (max 1 (ξ/c))),
    eventually_gt_atTop 0] with n hn hn0
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have h3 := (div_le_iff₀ hc).mp h2
  refine ⟨by nlinarith, ?_⟩
  rw [Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)), ← Real.exp_nat_mul, Real.exp_le_exp]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.log n by linarith)]

end KineticRiesz.Pro.Class
