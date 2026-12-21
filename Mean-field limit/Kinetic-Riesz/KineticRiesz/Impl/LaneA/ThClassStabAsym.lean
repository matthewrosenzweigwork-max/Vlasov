module

public import KineticRiesz.Impl.LaneA.ThClassFbAsym
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# th:class TC-19 layer 5 (author A): large-`n` thresholds (source l.4851-4860, eq:powers)

With `X = n^θ`, `Y = n^{β-A'}`, `Z = n^R` and `R < θ < β - A'` (eq:powers):
`(3 n^{1+R} e^{-X} + T e^{-cY}) exp((T + C) Z + T C₀) ≤ e^{-X/2} n^{-A-3}` eventually (`stab_bound_ev`;
the source's `(3n^{1+R}e^{-n^θ} + T e^{-cn^{β-A'}}) exp(C_T n^R) ≤ e^{-n^θ/2}`), and `4 e^{-X/2} ≤ n^{-A}`.
`eps2_le_ev`: for `m ∈ [n^β/2, 2n^β]` and `β (s-q)_+ < 1`, `ε_n² = (1 + log m) m^{(s-q)_+}/n ≤ (n^{-γ})²` with
`γ = (1 - β(s-q)_+)/4`; the proof uses `ε = n^{-γ}` in place of `ε_n` (any `ε ≥ ε_n` with `ε → 0` works).
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology Real

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz.Impl.LaneA.ThClassFbAsym

theorem log_of_ev {C p κ γ n : ℝ} (hn : 0 < n) (hC : 0 < C) (h : C * n ^ p ≤ exp (κ * n ^ γ)) :
    log C + p * log n ≤ κ * n ^ γ := by
  have h1 : 0 < C * n ^ p := mul_pos hC (rpow_pos_of_pos hn _)
  have := log_le_log h1 h
  rwa [log_exp, log_mul hC.ne' (rpow_pos_of_pos hn _).ne', log_rpow hn] at this

/-- The Gronwall output bound of l.4853-4856. -/
theorem stab_bound_ev {R θ β A A' c T C C₀ : ℝ} (hR : 0 < R) (hRθ : R < θ) (hθ : θ < β - A')
    (hc : 0 < c) (hT : 0 < T) (hC : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, (3 * n ^ (1 + R) * exp (-(n ^ θ)) + T * exp (-(c * n ^ (β - A')))) *
        exp ((T + C) * n ^ R + T * C₀) ≤ exp (-(n ^ θ) / 2) * n ^ (-A - 3) := by
  have hθ0 : 0 < θ := hR.trans hRθ
  have hγ : 0 < β - A' := hθ0.trans hθ
  have hTC : 0 < T + C := by linarith
  have h1 := ev_rpow_le hRθ (4 * (T + C))
  have h2 := ev_mul_rpow_le_exp hθ0 (show (0 : ℝ) < 1 / 4 by norm_num) (6 * exp (T * C₀)) (4 + R + A)
  have h3 := ev_rpow_le (hRθ.trans hθ) (4 * (T + C) / c)
  have h4 := ev_rpow_le hθ (2 / c)
  have h5 := ev_mul_rpow_le_exp hγ (show (0 : ℝ) < c / 4 by positivity) (2 * T * exp (T * C₀)) (A + 3)
  filter_upwards [eventually_gt_atTop 0, h1, h2, h3, h4, h5] with n hn h1 h2 h3 h4 h5
  have l2 := log_of_ev hn (by positivity) h2
  have l5 := log_of_ev hn (by positivity) h5
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at l2
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (by norm_num) hT.ne'] at l5
  set L := log n
  set X := n ^ θ
  set Y := n ^ (β - A')
  set Z := n ^ R
  have h3' : (T + C) * Z ≤ c * Y / 4 := by
    have hmul := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ c / 4 by positivity)
    have : c / 4 * (4 * (T + C) / c * Z) = (T + C) * Z := by field_simp
    rw [this] at hmul
    linarith
  have h4' : X / 2 ≤ c * Y / 4 := by
    have : 2 / c * X ≤ Y := h4
    have hcX : 2 * X ≤ c * Y := by
      have := mul_le_mul_of_nonneg_left this hc.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hlog6 : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have e1 : 3 * n ^ (1 + R) * exp (-X) * exp ((T + C) * Z + T * C₀) =
      exp (log 3 + L * (1 + R) - X + ((T + C) * Z + T * C₀)) := by
    rw [rpow_def_of_pos hn]
    have : (3 : ℝ) = exp (log 3) := (exp_log (by norm_num)).symm
    rw [this, ← exp_add, ← exp_add, ← exp_add, log_exp]
    congr 1
  have e2 : T * exp (-(c * Y)) * exp ((T + C) * Z + T * C₀) =
      exp (log T - c * Y + ((T + C) * Z + T * C₀)) := by
    calc T * exp (-(c * Y)) * exp ((T + C) * Z + T * C₀) =
        exp (log T) * exp (-(c * Y)) * exp ((T + C) * Z + T * C₀) := by rw [exp_log hT]
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1
  have e3 : exp (-X / 2) * n ^ (-A - 3) = exp (-X / 2 + L * (-A - 3)) := by
    rw [rpow_def_of_pos hn, ← exp_add]
  have half : exp (-X / 2 + L * (-A - 3)) = 2 * exp (-X / 2 + L * (-A - 3) - log 2) := by
    rw [exp_sub, exp_log (by norm_num)]; field_simp
  have hcY : 0 ≤ c * Y := mul_nonneg hc.le (rpow_pos_of_pos hn _).le
  rw [add_mul, e1, e2, e3, half, two_mul]
  apply add_le_add <;> apply exp_le_exp.2
  · have : (T + C) * Z ≤ X / 4 := by nlinarith
    nlinarith
  · nlinarith

theorem four_exp_le_ev {θ A : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n : ℝ in atTop, 4 * exp (-(n ^ θ) / 2) ≤ n ^ (-A) := by
  have h := ev_mul_rpow_le_exp hθ (show (0 : ℝ) < 1 / 2 by norm_num) 4 A
  filter_upwards [eventually_gt_atTop 0, h] with n hn h
  have hA : 0 < n ^ A := rpow_pos_of_pos hn _
  rw [rpow_neg hn.le]
  rw [le_inv_comm₀ (by positivity) hA]
  calc n ^ A ≤ exp (1 / 2 * n ^ θ) / 4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    _ = (4 * exp (-n ^ θ / 2))⁻¹ := by
      rw [mul_inv, ← exp_neg]; ring_nf

/-- A negative power is eventually below any positive constant. -/
theorem rpow_neg_le_ev {p K : ℝ} (hp : 0 < p) (hK : 0 < K) : ∀ᶠ n : ℝ in atTop, n ^ (-p) ≤ K :=
  ((tendsto_rpow_neg_atTop hp).eventually (ge_mem_nhds hK))

/-- `ε_n² ≤ (n^{-γ})²`, `γ = (1 - β e)/4`, uniformly for `m ∈ [n^β/2, 2n^β]` (and `m ≥ 1`). -/
theorem eps2_le_ev {β e : ℝ} (hβ : 0 < β) (he : 0 ≤ e) (hβe : β * e < 1) :
    ∀ᶠ n : ℝ in atTop, ∀ m : ℝ, n ^ β / 2 ≤ m → m ≤ 2 * n ^ β →
      1 ≤ m ∧ (1 + log m) * m ^ e / n ≤ (n ^ (-((1 - β * e) / 4))) ^ 2 := by
  set γ := (1 - β * e) / 4 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  -- (1 + log 2 + (β/γ) n^γ) 2^e n^{-2γ} → 0
  have ht : Tendsto (fun n : ℝ => (1 + log 2) * 2 ^ e * n ^ (-(2 * γ)) +
      β / γ * 2 ^ e * n ^ (-γ)) atTop (𝓝 0) := by
    have a := (tendsto_rpow_neg_atTop (show 0 < 2 * γ by linarith)).const_mul ((1 + log 2) * 2 ^ e)
    have b := (tendsto_rpow_neg_atTop hγ).const_mul (β / γ * 2 ^ e)
    simpa using a.add b
  have hev1 := ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev2 := (tendsto_rpow_atTop hβ).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn1 hev1 hev2 m hm1 hm2
  have hn : 0 < n := by linarith
  have hm : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  refine ⟨hm, ?_⟩
  have hlogm : log m ≤ log 2 + β * log n := by
    have := log_le_log hm0 hm2
    rwa [log_mul (by norm_num) (rpow_pos_of_pos hn _).ne', log_rpow hn] at this
  have hlogn : log n ≤ n ^ γ / γ := log_le_rpow_div hn.le hγ
  have hme : m ^ e ≤ 2 ^ e * n ^ (β * e) := by
    calc m ^ e ≤ (2 * n ^ β) ^ e := rpow_le_rpow hm0.le hm2 he
      _ = 2 ^ e * n ^ (β * e) := by
        rw [mul_rpow (by norm_num) (rpow_nonneg hn.le _), ← rpow_mul hn.le]
  have hlog0 : 0 ≤ log m := log_nonneg hm
  have h1 : (1 + log m) * m ^ e ≤ (1 + log 2 + β / γ * n ^ γ) * (2 ^ e * n ^ (β * e)) := by
    apply mul_le_mul _ hme (rpow_nonneg hm0.le _) (by positivity)
    have : β * log n ≤ β / γ * n ^ γ := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlogn hβ.le
    linarith
  -- n^{βe}/n = n^{-2γ} n^{-2γ}, and n^{γ} n^{-2γ} = n^{-γ}
  have hsq : (n ^ (-γ)) ^ 2 = n ^ (-(2 * γ)) := by
    rw [← rpow_natCast, ← rpow_mul hn.le]; congr 1; push_cast; ring
  have hpow : n ^ (β * e) / n = n ^ (-(2 * γ)) * n ^ (-(2 * γ)) := by
    rw [← rpow_add hn, div_eq_iff hn.ne', ← rpow_add_one hn.ne']
    congr 1; rw [hγdef]; ring
  have hpow2 : n ^ γ * n ^ (-(2 * γ)) = n ^ (-γ) := by rw [← rpow_add hn]; congr 1; ring
  rw [hsq]
  calc (1 + log m) * m ^ e / n ≤ (1 + log 2 + β / γ * n ^ γ) * (2 ^ e * n ^ (β * e)) / n :=
        div_le_div_of_nonneg_right h1 hn.le
    _ = ((1 + log 2) * 2 ^ e * n ^ (-(2 * γ)) + β / γ * 2 ^ e * (n ^ γ * n ^ (-(2 * γ)))) *
          n ^ (-(2 * γ)) := by
        rw [mul_div_assoc, mul_div_assoc, hpow]; ring
    _ ≤ 1 * n ^ (-(2 * γ)) := by
        rw [hpow2]; exact mul_le_mul_of_nonneg_right hev1 (rpow_nonneg hn.le _)
    _ = n ^ (-(2 * γ)) := one_mul _

end KineticRiesz.Impl.LaneA.ThClassStab
