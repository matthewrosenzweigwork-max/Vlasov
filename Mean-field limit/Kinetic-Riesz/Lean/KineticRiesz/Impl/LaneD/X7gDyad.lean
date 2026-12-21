module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# X7g node GP.4d, dyadic summation (source l.8857-8861)

"The last expression sums to at most `C Δ^σ A^σ`. Indeed for `W ≤ A` the power of `W` is `(d+3)σ-3 ≤ σ`, so we may
sum `W^σ` geometrically. Above `A` the exponent `-3+3σ` is negative and the sum costs `C A^{(d+3)σ-3} ≤ C A^σ`."
Here `W = 4·2^k` (`W = 4, 8, …`, l.8820) and `D_W = min(W,A)^d` (l.8823). The constant depends only on `σ`.

Route: with `x = W/A` and `2^j ≤ x < 2^{j+1}` (`j = k + ⌊log₂(4/A)⌋`, injective in `k`), each term is at most
`Δ^σ A^σ g(j)`, `g(j) = min((2^{j+1})^σ, (2^j)^{-(3-3σ)})`, and `g` is summable over `ℤ`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

/-- The dyadic profile `g(j) = min((2^{j+1})^σ, (2^j)^{-τ})`. -/
noncomputable def dyadG (σ τ : ℝ) (j : ℤ) : ℝ :=
  min (((2 : ℝ) ^ (j + 1)) ^ σ) (((2 : ℝ) ^ j) ^ (-τ))

theorem dyadG_nonneg (σ τ : ℝ) (j : ℤ) : 0 ≤ dyadG σ τ j :=
  le_min (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)

theorem summable_dyadG {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : Summable (dyadG σ τ) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · have hr : (2 : ℝ) ^ (-τ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine Summable.of_nonneg_of_le (fun n => dyadG_nonneg σ τ n) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr)
    refine (min_le_right _ _).trans_eq ?_
    rw [zpow_natCast, Real.rpow_pow_comm (by norm_num)]
  · have hr : ((1 : ℝ) / 2) ^ σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hσ
    refine Summable.of_nonneg_of_le (fun n => dyadG_nonneg σ τ (-n)) (fun n => ?_)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr).mul_right ((2 : ℝ) ^ σ))
    refine (min_le_left _ _).trans_eq ?_
    rw [zpow_add₀ (by norm_num), zpow_neg, zpow_one, zpow_natCast, Real.mul_rpow (by positivity)
      (by norm_num), ← inv_pow, one_div, Real.rpow_pow_comm (by norm_num)]

/-- The pointwise bound for one dyadic group. -/
theorem dyad_term_le {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hexp : ((d : ℝ) + 3) * σ - 3 ≤ σ) {Δ A W : ℝ} (hΔ : 0 ≤ Δ) (hA : 1 ≤ A) (hW : 1 ≤ W)
    {j : ℤ} (hj1 : (2 : ℝ) ^ j ≤ W / A) (hj2 : W / A < (2 : ℝ) ^ (j + 1)) :
    (Δ * (min W A) ^ d) ^ σ * W ^ (-3 + 3 * σ) ≤ Δ ^ σ * A ^ σ * dyadG σ (3 - 3 * σ) j := by
  have hA0 : 0 < A := by linarith
  have hW0 : 0 < W := by linarith
  set x : ℝ := W / A with hx
  have hx0 : 0 < x := div_pos hW0 hA0
  have hWx : W = x * A := by rw [hx]; field_simp
  have hτ : -(3 - 3 * σ) = -3 + 3 * σ := by ring
  have hm0 : 0 ≤ min W A := le_min hW0.le hA0.le
  have hmd : ((min W A) ^ d) ^ σ = (min W A) ^ ((d : ℝ) * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
  rw [Real.mul_rpow hΔ (pow_nonneg hm0 _), hmd, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hΔ _)
  have h2j : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  rcases le_or_gt W A with hWA | hWA
  · -- `W ≤ A`: `min = W`, bound `W^σ = A^σ x^σ`
    rw [min_eq_left hWA]
    have hx1 : x ≤ 1 := (div_le_one hA0).2 hWA
    have h1 : W ^ ((d : ℝ) * σ) * W ^ (-3 + 3 * σ) ≤ W ^ σ := by
      rw [← Real.rpow_add hW0]
      exact Real.rpow_le_rpow_of_exponent_le hW (by linarith)
    have h2 : W ^ σ = A ^ σ * x ^ σ := by
      rw [hWx, Real.mul_rpow hx0.le hA0.le, mul_comm]
    have h3 : x ^ σ ≤ dyadG σ (3 - 3 * σ) j := by
      refine le_min (Real.rpow_le_rpow hx0.le hj2.le hσ0.le) ?_
      refine (Real.rpow_le_one hx0.le hx1 hσ0.le).trans ?_
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h2j (hj1.trans hx1) (by linarith)
    calc W ^ ((d : ℝ) * σ) * W ^ (-3 + 3 * σ) ≤ A ^ σ * x ^ σ := h1.trans_eq h2
      _ ≤ A ^ σ * dyadG σ (3 - 3 * σ) j := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hA0.le _)
  · -- `W > A`: `min = A`, bound `A^{dσ} W^{-τ} ≤ A^σ x^{-τ}`
    rw [min_eq_right hWA.le]
    have hx1 : 1 < x := (one_lt_div hA0).2 hWA
    have h1 : A ^ ((d : ℝ) * σ) * W ^ (-3 + 3 * σ) = A ^ ((d : ℝ) * σ + (-3 + 3 * σ)) * x ^ (-3 + 3 * σ) := by
      rw [hWx, Real.mul_rpow hx0.le hA0.le, Real.rpow_add hA0 ((d : ℝ) * σ) (-3 + 3 * σ)]; ring
    have h2 : A ^ ((d : ℝ) * σ + (-3 + 3 * σ)) ≤ A ^ σ :=
      Real.rpow_le_rpow_of_exponent_le hA (by linarith)
    have h3 : x ^ (-3 + 3 * σ) ≤ dyadG σ (3 - 3 * σ) j := by
      refine le_min ?_ ?_
      · refine (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)).trans ?_
        exact Real.one_le_rpow (hx1.le.trans hj2.le) hσ0.le
      · rw [hτ]
        exact Real.rpow_le_rpow_of_nonpos h2j hj1 (by linarith)
    rw [h1]
    exact mul_le_mul h2 h3 (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hA0.le _)

/-- **GP.4d (dyadic summation).** -/
theorem globalP_dyadic_sum {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hexp : ((d : ℝ) + 3) * σ - 3 ≤ σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Δ A : ℝ, 0 ≤ Δ → 1 ≤ A →
      Summable (fun k : ℕ => (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ)) ∧
      ∑' k : ℕ, (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ) ≤
        K * Δ ^ σ * A ^ σ := by
  have hτ : 0 < 3 - 3 * σ := by linarith
  have hg := summable_dyadG hσ0 hτ
  refine ⟨∑' j : ℤ, dyadG σ (3 - 3 * σ) j, tsum_nonneg (dyadG_nonneg σ _), fun Δ A hΔ hA => ?_⟩
  have hA0 : 0 < A := by linarith
  set ℓ : ℤ := Int.log 2 (4 / A) with hℓ
  have hℓ1 : (2 : ℝ) ^ ℓ ≤ 4 / A := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) (div_pos (by norm_num : (0 : ℝ) < 4) hA0)
    exact_mod_cast this
  have hℓ2 : 4 / A < (2 : ℝ) ^ (ℓ + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (4 / A)
    exact_mod_cast this
  set e : ℕ → ℤ := fun k => (k : ℤ) + ℓ with he
  have hinj : Function.Injective e := fun a b h => by simpa [he] using h
  set c : ℝ := Δ ^ σ * A ^ σ with hc
  have hc0 : 0 ≤ c := mul_nonneg (Real.rpow_nonneg hΔ _) (Real.rpow_nonneg hA0.le _)
  have hbound : ∀ k : ℕ, (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ) ≤
      c * dyadG σ (3 - 3 * σ) (e k) := fun k => by
    have hx : (4 * 2 ^ k : ℝ) / A = (2 : ℝ) ^ k * (4 / A) := by ring
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    refine dyad_term_le hσ0 hσ1 hexp hΔ hA (by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      linarith) ?_ ?_
    · rw [hx, he, zpow_add₀ (by norm_num), zpow_natCast]
      exact mul_le_mul_of_nonneg_left hℓ1 h2k.le
    · rw [hx, he, add_assoc, zpow_add₀ (by norm_num), zpow_natCast]
      exact mul_lt_mul_of_pos_left hℓ2 h2k
  have hge : ∀ k : ℕ, 0 ≤ (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ) :=
    fun k => mul_nonneg (Real.rpow_nonneg (mul_nonneg hΔ (pow_nonneg (le_min (by positivity) hA0.le) _)) _)
      (Real.rpow_nonneg (by positivity) _)
  have hge' : Summable (fun k => c * dyadG σ (3 - 3 * σ) (e k)) :=
    (hg.comp_injective hinj).mul_left c
  have hS := Summable.of_nonneg_of_le hge hbound hge'
  refine ⟨hS, ?_⟩
  calc ∑' k : ℕ, (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ)
      ≤ ∑' k : ℕ, c * dyadG σ (3 - 3 * σ) (e k) := hS.tsum_le_tsum hbound hge'
    _ = c * ∑' k : ℕ, dyadG σ (3 - 3 * σ) (e k) := tsum_mul_left
    _ ≤ c * ∑' j : ℤ, dyadG σ (3 - 3 * σ) j := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        exact (hg.comp_injective hinj).tsum_le_tsum_of_inj e hinj
          (fun j _ => dyadG_nonneg σ _ j) (fun k => le_rfl) hg
    _ = (∑' j : ℤ, dyadG σ (3 - 3 * σ) j) * Δ ^ σ * A ^ σ := by rw [hc]; ring

end KineticRiesz.Impl.LaneD.X7g
