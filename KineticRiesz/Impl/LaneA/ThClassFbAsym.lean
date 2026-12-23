module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# th:class TC-18b/c piece 5c (author A): asymptotic thresholds (source l.3809-3824, l.4641-4821)

Abstract in the number of grids `n` and the side `m ∈ [n^β/2, 2n^β]` (`m' ≥ n^β/8` a common lower side bound).
For exponents as in eq:powers (`λ ≤ β/2`, `A < β`, `A' < β - λ`, `A'' < β/2`, `A'' ≤ A' < A`), eventually in `n`:
the side perturbations are at most `m/4`; `1 ≤ c m' n^{-A}`; the side differences of exceptional/special pairs are
`≤ c m' D/2` in the respective pair regions; `n^{-A-2}` is below any `ε` and `2 C_x n^{-A-2} ≤ n^{-A}`; the
quadrature ratio `e^{-c m' n^{-A'}/2} ≤ 1/4`; and `C n^{1+aA'} e^{-c m' n^{-A'}/2} ≤ e^{-(c/32) n^{β-A'}}`.
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology Real

namespace KineticRiesz.Impl.LaneA.ThClassFbAsym

/-- A smaller power is eventually dominated by a larger one. -/
theorem ev_rpow_le {p r : ℝ} (h : p < r) (C : ℝ) : ∀ᶠ n : ℝ in atTop, C * n ^ p ≤ n ^ r := by
  have ht := tendsto_rpow_atTop (sub_pos.2 h)
  filter_upwards [ht.eventually_ge_atTop C, eventually_gt_atTop 0] with n hn hn0
  have hsplit : n ^ r = n ^ (r - p) * n ^ p := by
    rw [← rpow_add hn0]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hn (rpow_pos_of_pos hn0 p).le

/-- `C n^p ≤ exp(κ n^γ)` eventually, for `γ, κ > 0`. -/
theorem ev_mul_rpow_le_exp {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (C p : ℝ) :
    ∀ᶠ n : ℝ in atTop, C * n ^ p ≤ Real.exp (κ * n ^ γ) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / γ) κ hκ
  have h2 := h1.comp (tendsto_rpow_atTop hγ)
  have hpos : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  have h3 := h2.eventually (ge_mem_nhds hpos)
  filter_upwards [h3, eventually_gt_atTop 0] with n hn hn0
  simp only [Function.comp] at hn
  rw [← rpow_mul hn0.le, mul_div_cancel₀ _ hγ.ne'] at hn
  set x : ℝ := κ * n ^ γ with hx
  have hnp := (rpow_pos_of_pos hn0 p).le
  have hex : n ^ p = n ^ p * Real.exp (-κ * n ^ γ) * Real.exp x := by
    rw [mul_assoc, ← Real.exp_add, neg_mul, hx, neg_add_cancel, Real.exp_zero, mul_one]
  have hC1 : 0 < |C| + 1 := by positivity
  calc C * n ^ p ≤ (|C| + 1) * n ^ p :=
        mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) hnp
    _ = (|C| + 1) * (n ^ p * Real.exp (-κ * n ^ γ)) * Real.exp x := by
        rw [mul_assoc, ← hex]
    _ ≤ (|C| + 1) * (1 / (|C| + 1)) * Real.exp x := by
        gcongr
    _ = Real.exp x := by field_simp

/-- `√m ≤ 2 n^{β/2}` for `0 ≤ m ≤ 2 n^β`. -/
theorem sqrt_le_two_rpow_half {n β m : ℝ} (hn : 0 < n) (hm : m ≤ 2 * n ^ β) :
    Real.sqrt m ≤ 2 * n ^ (β / 2) := by
  have h0 : 0 ≤ 2 * n ^ (β / 2) := by positivity
  refine (Real.sqrt_le_iff).2 ⟨h0, ?_⟩
  have hsq : (2 * n ^ (β / 2)) ^ 2 = 4 * n ^ β := by
    rw [mul_pow, ← rpow_natCast (n ^ (β / 2)) 2, ← rpow_mul hn.le]
    norm_num
  rw [hsq]
  have := (rpow_pos_of_pos hn β).le
  linarith

/-- The asymptotic thresholds used by the TC-18b/c assembly. -/
theorem fb_thresholds {β lam A A' A'' a : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hlamβ : lam ≤ β / 2)
    (hAβ : A < β) (hA'β : A' < β - lam) (hA''A' : A'' ≤ A') (hA'A : A' < A) (hA''0 : 0 < A'')
    (hA''β : A'' < β / 2)
    {Cs cb Cx ε Cq : ℝ} (hCs : 0 ≤ Cs) (hcb : 0 < cb) (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ ∀ m m' : ℝ, n ^ β / 2 ≤ m → m ≤ 2 * n ^ β → n ^ β / 8 ≤ m' →
      2 ≤ m ∧
      Cs * (Real.sqrt m + n ^ lam) ≤ m / 4 ∧
      1 ≤ cb * m' * n ^ (-A) ∧
      2 * (Cs * n ^ lam) ≤ cb * m' * n ^ (-A') / 2 ∧
      2 * (Cs * (Real.sqrt m + n ^ lam)) ≤ cb * m' * n ^ (-A'') / 2 ∧
      n ^ (-A - 2) ≤ ε ∧
      Cx * (n ^ (-A - 2) + n ^ (-A - 2)) ≤ n ^ (-A) ∧
      Real.exp (-(cb * m' * n ^ (-A') / 2)) ≤ 1 / 4 ∧
      Cq * n ^ (1 + a * A') * Real.exp (-(cb * m' * n ^ (-A') / 2)) ≤
        Real.exp (-(cb / 32 * n ^ (β - A'))) := by
  have hA0 : 0 < A := by linarith
  have hβA' : 0 < β - A' := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ev_rpow_le (show (0 : ℝ) < β from hβ) 4,
    ev_rpow_le (show β / 2 < β by linarith) (24 * Cs),
    ev_rpow_le (show (0 : ℝ) < β - A by linarith) (8 / cb),
    ev_rpow_le (show lam < β - A' from by linarith) (32 * Cs / cb),
    ev_rpow_le (show β / 2 < β - A'' by linarith) (96 * Cs / cb),
    ev_rpow_le (show -A - 2 < 0 by linarith) (1 / ε),
    ev_rpow_le (show -A - 2 < -A by linarith) (2 * Cx),
    ev_rpow_le (show (0 : ℝ) < β - A' from hβA') (48 / cb),
    ev_mul_rpow_le_exp hβA' (show 0 < cb / 32 by positivity) |Cq| (1 + a * A')]
    with n hn1 hm2 hsq hA hA' hA'' hε' hCx hq4 hexp
  have hn0 : 0 < n := by linarith
  have hb0 : 0 < n ^ β := rpow_pos_of_pos hn0 β
  rw [rpow_zero] at hε'
  rw [rpow_zero, mul_one] at hm2 hq4 hA
  refine ⟨hn1, fun m m' hm hm' hm'' => ?_⟩
  -- basic comparison facts
  have hlamle : n ^ lam ≤ n ^ (β / 2) := rpow_le_rpow_of_exponent_le hn1 hlamβ
  have hsqrt : Real.sqrt m ≤ 2 * n ^ (β / 2) := sqrt_le_two_rpow_half hn0 hm'
  have hpert : Real.sqrt m + n ^ lam ≤ 3 * n ^ (β / 2) := by linarith
  have hprod : ∀ E : ℝ, n ^ β * n ^ (-E) = n ^ (β - E) := fun E => by
    rw [← rpow_add hn0, ← sub_eq_add_neg]
  have hm'E : ∀ E : ℝ, n ^ (β - E) / 8 ≤ m' * n ^ (-E) := fun E => by
    rw [← hprod E]
    have := (rpow_pos_of_pos hn0 (-E)).le
    nlinarith
  have hCs3 : Cs * (Real.sqrt m + n ^ lam) ≤ Cs * (3 * n ^ (β / 2)) :=
    mul_le_mul_of_nonneg_left hpert hCs
  have hhalf0 : 0 ≤ n ^ (β / 2) := (rpow_pos_of_pos hn0 _).le
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- perturbation ≤ m/4
    nlinarith
  · -- 1 ≤ cb m' n^{-A}
    have h1 := hm'E A
    have h2 : 8 / cb ≤ n ^ (β - A) := hA
    have h3 : 1 ≤ cb * (n ^ (β - A) / 8) := by
      rw [div_le_iff₀ hcb] at h2; linarith
    calc (1 : ℝ) ≤ cb * (n ^ (β - A) / 8) := h3
      _ ≤ cb * (m' * n ^ (-A)) := mul_le_mul_of_nonneg_left h1 hcb.le
      _ = cb * m' * n ^ (-A) := by ring
  · -- exceptional side differences
    have h1 := hm'E A'
    have h2 : 32 * Cs / cb * n ^ lam ≤ n ^ (β - A') := hA'
    have h3 : 32 * Cs * n ^ lam ≤ cb * n ^ (β - A') := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcb] at h2; linarith
    have h4 : cb * (n ^ (β - A') / 8) ≤ cb * (m' * n ^ (-A')) := mul_le_mul_of_nonneg_left h1 hcb.le
    nlinarith
  · -- special side differences
    have h1 := hm'E A''
    have h2 : 96 * Cs / cb * n ^ (β / 2) ≤ n ^ (β - A'') := hA''
    have h3 : 96 * Cs * n ^ (β / 2) ≤ cb * n ^ (β - A'') := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcb] at h2; linarith
    have h4 : cb * (n ^ (β - A'') / 8) ≤ cb * (m' * n ^ (-A'')) := mul_le_mul_of_nonneg_left h1 hcb.le
    nlinarith
  · -- n^{-A-2} ≤ ε
    have h2 : 1 / ε * n ^ (-A - 2) ≤ 1 := hε'
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hε] at h2; linarith
  · -- 2 Cx n^{-A-2} ≤ n^{-A}
    linarith
  · -- e^{-x} ≤ 1/4
    have h1 := hm'E A'
    have h2 : 48 / cb ≤ n ^ (β - A') := hq4
    have h3 : 6 ≤ cb * (n ^ (β - A') / 8) := by
      rw [div_le_iff₀ hcb] at h2; linarith
    have h4 : cb * (n ^ (β - A') / 8) ≤ cb * (m' * n ^ (-A')) := mul_le_mul_of_nonneg_left h1 hcb.le
    have hx : Real.log 4 ≤ cb * m' * n ^ (-A') / 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      nlinarith
    calc Real.exp (-(cb * m' * n ^ (-A') / 2)) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · -- quadrature prefactor absorbed
    have h1 := hm'E A'
    have h4 : cb * (n ^ (β - A') / 8) ≤ cb * (m' * n ^ (-A')) := mul_le_mul_of_nonneg_left h1 hcb.le
    have hx : 2 * (cb / 32 * n ^ (β - A')) ≤ cb * m' * n ^ (-A') / 2 := by linarith
    have hp0 : 0 ≤ n ^ (1 + a * A') := (rpow_pos_of_pos hn0 _).le
    have hE : 0 ≤ Real.exp (-(cb * m' * n ^ (-A') / 2)) := (Real.exp_pos _).le
    have hE2 : Real.exp (-(cb * m' * n ^ (-A') / 2)) ≤ Real.exp (-(2 * (cb / 32 * n ^ (β - A')))) :=
      Real.exp_le_exp.2 (neg_le_neg hx)
    have hC : Cq * n ^ (1 + a * A') ≤ |Cq| * n ^ (1 + a * A') :=
      mul_le_mul_of_nonneg_right (le_abs_self Cq) hp0
    calc Cq * n ^ (1 + a * A') * Real.exp (-(cb * m' * n ^ (-A') / 2))
        ≤ |Cq| * n ^ (1 + a * A') * Real.exp (-(cb * m' * n ^ (-A') / 2)) :=
          mul_le_mul_of_nonneg_right hC hE
      _ ≤ Real.exp (cb / 32 * n ^ (β - A')) * Real.exp (-(2 * (cb / 32 * n ^ (β - A')))) :=
          mul_le_mul hexp hE2 hE (Real.exp_pos _).le
      _ = Real.exp (-(cb / 32 * n ^ (β - A'))) := by rw [← Real.exp_add]; congr 1; ring

end KineticRiesz.Impl.LaneA.ThClassFbAsym
