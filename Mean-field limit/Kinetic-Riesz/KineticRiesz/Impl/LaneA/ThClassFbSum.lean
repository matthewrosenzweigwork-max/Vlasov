module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# th:class TC-18b/c piece 5c-3 (author A): numerical aggregation (source l.4780-4821)

- `lambda_sum_le`: `∑_i ∑_{j≠i} ω_j C g_ij (Y_i + Y_j) ≤ 2 W C Λ ∑_i Y_i` for symmetric `g ≥ 0`, `ω_j ≤ W/n`,
  `Λ = 1 + max_i n⁻¹ ∑_{j≠i} g_ij` (the `Λ Y₀` term of eq:forcebound);
- `pair_sum_le`: `∑_i ∑_{j≠i} ω_j E_ij ≤ n W E` for `0 ≤ E_ij ≤ E`;
- `quad_ratio_le`: `(1 + 2r/(1-r))^q - 1 ≤ 3 q 2^q r` for `0 ≤ r ≤ 1/4`;
- `within_numeric_le`: `N⁻¹ C (1 + log 2m) (2m)^{s+(q-s)_+} ≤ 2 C 8^q 2^{(s-q)_+} (1 + log m) m^{(s-q)_+}/n`
  when `N ≥ n m^q / 4^q`, `m ≥ 1` (the `ε_n² Y₂` term).
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace KineticRiesz.Impl.LaneA.ThClassFbSum

theorem sum_erase_swap {ng : ℕ} (H : Fin ng → Fin ng → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, H i j = ∑ j, ∑ i ∈ univ.erase j, H i j := by
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]

theorem lambda_sum_le {ng : ℕ} (g : Fin ng → Fin ng → ℝ) (hg : ∀ i j, g i j = g j i)
    (hg0 : ∀ i j, 0 ≤ g i j) (w Y : Fin ng → ℝ) (hY : ∀ i, 0 ≤ Y i) {W Cb : ℝ} (hCb : 0 ≤ Cb)
    (hW : 0 ≤ W) (hw : ∀ j, w j ≤ W / ng) :
    ∑ i, ∑ j ∈ univ.erase i, w j * (Cb * g i j * (Y i + Y j)) ≤
      2 * W * Cb * (1 + ⨆ i, (ng : ℝ)⁻¹ * ∑ j ∈ univ.erase i, g i j) * ∑ i, Y i := by
  set Λ : ℝ := 1 + ⨆ i, (ng : ℝ)⁻¹ * ∑ j ∈ univ.erase i, g i j with hΛ
  have hti : ∀ i, (ng : ℝ)⁻¹ * ∑ j ∈ univ.erase i, g i j ≤ Λ := fun i => by
    have := le_ciSup (Set.finite_range (fun i => (ng : ℝ)⁻¹ * ∑ j ∈ univ.erase i, g i j)).bddAbove i
    rw [hΛ]; linarith
  have hstep : ∀ i j, w j * (Cb * g i j * (Y i + Y j)) ≤
      W * Cb * (Y i * ((ng : ℝ)⁻¹ * g i j)) + W * Cb * ((ng : ℝ)⁻¹ * g i j * Y j) := fun i j => by
    have h1 : 0 ≤ Cb * g i j * (Y i + Y j) := mul_nonneg (mul_nonneg hCb (hg0 i j)) (add_nonneg (hY i) (hY j))
    calc w j * (Cb * g i j * (Y i + Y j)) ≤ W / ng * (Cb * g i j * (Y i + Y j)) :=
          mul_le_mul_of_nonneg_right (hw j) h1
      _ = W * Cb * (Y i * ((ng : ℝ)⁻¹ * g i j)) + W * Cb * ((ng : ℝ)⁻¹ * g i j * Y j) := by ring
  have hA : ∀ i, ∑ j ∈ univ.erase i, Y i * ((ng : ℝ)⁻¹ * g i j) ≤ Y i * Λ := fun i => by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hti i) (hY i)
  have hB : ∑ i, ∑ j ∈ univ.erase i, (ng : ℝ)⁻¹ * g i j * Y j ≤ ∑ j, Y j * Λ := by
    rw [sum_erase_swap]
    refine Finset.sum_le_sum fun j _ => ?_
    have : ∑ i ∈ univ.erase j, (ng : ℝ)⁻¹ * g i j * Y j = Y j * ((ng : ℝ)⁻¹ * ∑ i ∈ univ.erase j, g j i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hg i j]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hti j) (hY j)
  calc ∑ i, ∑ j ∈ univ.erase i, w j * (Cb * g i j * (Y i + Y j))
      ≤ ∑ i, ∑ j ∈ univ.erase i,
          (W * Cb * (Y i * ((ng : ℝ)⁻¹ * g i j)) + W * Cb * ((ng : ℝ)⁻¹ * g i j * Y j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep i j
    _ = W * Cb * ∑ i, ∑ j ∈ univ.erase i, Y i * ((ng : ℝ)⁻¹ * g i j) +
          W * Cb * ∑ i, ∑ j ∈ univ.erase i, (ng : ℝ)⁻¹ * g i j * Y j := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * Cb * ∑ i, Y i * Λ + W * Cb * ∑ j, Y j * Λ := by
        have hWC : 0 ≤ W * Cb := mul_nonneg hW hCb
        gcongr with i _
        exact hA i
    _ = 2 * W * Cb * Λ * ∑ i, Y i := by
        rw [← Finset.sum_mul]; ring

theorem pair_sum_le {ng : ℕ} (w : Fin ng → ℝ) (E : Fin ng → Fin ng → ℝ) {W e : ℝ} (hW : 0 ≤ W)
    (he : 0 ≤ e) (hw : ∀ j, w j ≤ W / ng) (hw0 : ∀ j, 0 ≤ w j) (hE : ∀ i j, E i j ≤ e) :
    ∑ i, ∑ j ∈ univ.erase i, w j * E i j ≤ ng * W * e := by
  rcases Nat.eq_zero_or_pos ng with h0 | hpos
  · subst h0; simp
  have hng : (0 : ℝ) < ng := by exact_mod_cast hpos
  have hterm : ∀ i j, w j * E i j ≤ W / ng * e := fun i j =>
    (mul_le_mul_of_nonneg_left (hE i j) (hw0 j)).trans (mul_le_mul_of_nonneg_right (hw j) he)
  have hinner : ∀ i : Fin ng, ∑ j ∈ univ.erase i, w j * E i j ≤ W * e := fun i => by
    calc ∑ j ∈ univ.erase i, w j * E i j ≤ ∑ _j ∈ univ.erase i, W / ng * e :=
          Finset.sum_le_sum fun j _ => hterm i j
      _ = ((univ.erase i).card : ℝ) * (W / ng * e) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ng : ℝ) * (W / ng * e) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Finset.card_erase_le (s := (univ : Finset (Fin ng))) (a := i)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      _ = W * e := by field_simp
  calc ∑ i, ∑ j ∈ univ.erase i, w j * E i j ≤ ∑ _i : Fin ng, W * e := Finset.sum_le_sum fun i _ => hinner i
    _ = ng * W * e := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem quad_ratio_le (q : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) :
    (1 + 2 * r / (1 - r)) ^ q - 1 ≤ 3 * q * 2 ^ q * r := by
  have h1r : 0 < 1 - r := by linarith
  set t : ℝ := 2 * r / (1 - r) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht3 : t ≤ 3 * r := by
    rw [ht, div_le_iff₀ h1r]; nlinarith
  have hx2 : 1 + t ≤ 2 := by linarith
  have hgeom := geom_sum_mul (1 + t) q
  have hsum : ∑ k ∈ Finset.range q, (1 + t) ^ k ≤ q * 2 ^ q := by
    calc ∑ k ∈ Finset.range q, (1 + t) ^ k ≤ ∑ _k ∈ Finset.range q, (2 : ℝ) ^ q := by
          refine Finset.sum_le_sum fun k hk => ?_
          calc (1 + t) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) hx2 k
            _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hk).le
      _ = q * 2 ^ q := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs0 : 0 ≤ ∑ k ∈ Finset.range q, (1 + t) ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) k
  rw [← hgeom]
  have : (1 + t - 1) = t := by ring
  rw [this]
  calc (∑ k ∈ Finset.range q, (1 + t) ^ k) * t ≤ (q * 2 ^ q) * t := mul_le_mul_of_nonneg_right hsum ht0
    _ ≤ (q * 2 ^ q) * (3 * r) := mul_le_mul_of_nonneg_left ht3 (by positivity)
    _ = 3 * q * 2 ^ q * r := by ring

theorem exponent_eq (s : ℝ) (q : ℕ) : s + max ((q : ℝ) - s) 0 = q + max (s - q) 0 := by
  rcases le_total s q with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem within_numeric_le {s Cwg m n N : ℝ} (q : ℕ) (hCwg : 0 ≤ Cwg) (hm : 1 ≤ m) (hn : 0 < n)
    (hN : n * m ^ q / 4 ^ q ≤ N) :
    N⁻¹ * (Cwg * (1 + Real.log (2 * m)) * (2 * m) ^ (s + max ((q : ℝ) - s) 0)) ≤
      Cwg * 2 * 8 ^ q * 2 ^ max (s - q) 0 * ((1 + Real.log m) * m ^ max (s - q) 0 / n) := by
  have hm0 : 0 < m := by linarith
  have hmq : 0 < m ^ q := pow_pos hm0 q
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  set e : ℝ := max (s - q) 0 with he
  have hlog : 1 + Real.log (2 * m) ≤ 2 * (1 + Real.log m) := by
    rw [Real.log_mul (by norm_num) hm0.ne']
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hl := Real.log_nonneg hm
    linarith
  have hpow : (2 * m) ^ (s + max ((q : ℝ) - s) 0) = 2 ^ q * m ^ q * (2 ^ e * m ^ e) := by
    rw [exponent_eq, Real.rpow_add (by positivity), Real.rpow_natCast,
      Real.mul_rpow (by norm_num) hm0.le, mul_pow]
  have hNinv : N⁻¹ ≤ 4 ^ q / (n * m ^ q) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hN0 (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN
    linarith
  have hlog0 : 0 ≤ 1 + Real.log (2 * m) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * m by linarith); linarith
  have hP : 0 ≤ Cwg * (1 + Real.log (2 * m)) * (2 * m) ^ (s + max ((q : ℝ) - s) 0) := by positivity
  calc N⁻¹ * (Cwg * (1 + Real.log (2 * m)) * (2 * m) ^ (s + max ((q : ℝ) - s) 0))
      ≤ 4 ^ q / (n * m ^ q) * (Cwg * (2 * (1 + Real.log m)) * (2 ^ q * m ^ q * (2 ^ e * m ^ e))) := by
        rw [← hpow]
        refine mul_le_mul hNinv ?_ hP (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hCwg) (by positivity)
    _ = Cwg * 2 * 8 ^ q * 2 ^ e * ((1 + Real.log m) * m ^ e / n) := by
        rw [show (8 : ℝ) ^ q = 4 ^ q * 2 ^ q by rw [← mul_pow]; norm_num]
        field_simp

end KineticRiesz.Impl.LaneA.ThClassFbSum
