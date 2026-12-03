import Mathlib
import TerminalFieldCoulomb.Cube.OccupationSS

/-!
# From `𝓕`-eventual parameters to the `atTop` quantifier shape of `occupation_ss`

`occupation_ss` (like `hier_zeta_limit_ordinary`) assumes the parameter sequences satisfy
`q ≥ 4`, `0 < ν ≤ 1`, `q κ²(1+2R)^16/ν → 0` and `a^{-3/q} ≤ e²` along `atTop`, while `cube_parameters`
gives them only along `𝓕 ≤ atTop`.  `occ_exists_modified` produces sequences which agree with the given
ones on a set `S` (the set where the `cube_parameters` bundle holds, `S ∈ 𝓕`) and satisfy the `atTop`
premises, provided the smallness `q κ²(1+2R)^16/ν ≤ h N → 0` holds on `S` eventually at `atTop`.
Off `S` the sequences are `q = N + 4`, `ν = 1`, `R = 1`, `a = e^{-(2/3) q}` (so `a^{-3/q} = e²`).
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology
open scoped Classical

theorem occ_tendsto_offS :
    Tendsto (fun N : ℕ => ((N : ℝ) + 4) * Real.exp (-(4 / 3) * ((N : ℝ) + 4) + 4) * 3 ^ 16)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(4 / 3) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (4 / 3) (by norm_num)
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop
  have h3 := ((h1.comp h2).mul_const (Real.exp 4 * 3 ^ 16))
  rw [zero_mul] at h3
  refine h3.congr fun N => ?_
  simp only [Function.comp_apply, Real.rpow_one]
  rw [Real.exp_add]
  ring

theorem occ_exists_modified (q ν a Rs : ℕ → ℝ) (S : Set ℕ) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hh0 : ∀ N, 0 ≤ h N)
    (hS : ∀ N ∈ S, 4 ≤ q N ∧ 0 < ν N ∧ ν N ≤ 1 ∧ 0 < a N ∧ 1 ≤ Rs N ∧
      a N ^ (-3 / q N) ≤ Real.exp 2)
    (hg : ∀ᶠ N in atTop, N ∈ S →
      q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N ≤ h N) :
    ∃ q' ν' a' Rs' : ℕ → ℝ, (∀ N ∈ S, q' N = q N ∧ ν' N = ν N ∧ a' N = a N ∧ Rs' N = Rs N) ∧
      (∀ N, 4 ≤ q' N) ∧ (∀ N, 0 < ν' N ∧ ν' N ≤ 1) ∧
      (∀ N, a' N ^ (-3 / q' N) ≤ Real.exp 2) ∧
      Tendsto (fun N => q' N * Comparison.kappa (a' N) (q' N) ^ 2 * (1 + 2 * Rs' N) ^ 16 / ν' N)
        atTop (𝓝 0) := by
  refine ⟨fun N => if N ∈ S then q N else (N : ℝ) + 4, fun N => if N ∈ S then ν N else 1,
    fun N => if N ∈ S then a N else Real.exp (-(2 / 3) * ((N : ℝ) + 4)),
    fun N => if N ∈ S then Rs N else 1, fun N hN => by simp [hN], ?_, ?_, ?_, ?_⟩
  · intro N
    by_cases hN : N ∈ S
    · simpa [hN] using (hS N hN).1
    · simp only [hN, ite_false]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · intro N
    by_cases hN : N ∈ S
    · simpa [hN] using (⟨(hS N hN).2.1, (hS N hN).2.2.1⟩ : 0 < ν N ∧ ν N ≤ 1)
    · simp [hN]
  · intro N
    by_cases hN : N ∈ S
    · simpa [hN] using (hS N hN).2.2.2.2.2
    · have hq : (0 : ℝ) < (N : ℝ) + 4 := by positivity
      simp only [hN, ite_false]
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.2 (le_of_eq ?_)
      field_simp
  · have hoff := occ_tendsto_offS
    refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ (by simpa using hh.add hoff)
    · by_cases hN : N ∈ S
      · simp only [hN, ite_true]
        obtain ⟨hq4, hν0, -, ha0, hR1, -⟩ := hS N hN
        have hk : 0 ≤ Comparison.kappa (a N) (q N) := Real.rpow_nonneg ha0.le _
        have hq0 : 0 ≤ q N := by linarith
        have hR0 : 0 ≤ Rs N := by linarith
        positivity
      · simp only [hN, ite_false]
        have : 0 ≤ Comparison.kappa (Real.exp (-(2 / 3) * ((N : ℝ) + 4))) ((N : ℝ) + 4) :=
          Real.rpow_nonneg (Real.exp_pos _).le _
        positivity
    · filter_upwards [hg] with N hN
      by_cases hS' : N ∈ S
      · simp only [hS', ite_true]
        have := hN hS'
        have h0 : 0 ≤ ((N : ℝ) + 4) * Real.exp (-(4 / 3) * ((N : ℝ) + 4) + 4) * 3 ^ 16 := by positivity
        simpa using this.trans (le_add_of_nonneg_right h0)
      · simp only [hS', ite_false]
        have hq : (0 : ℝ) < (N : ℝ) + 4 := by positivity
        have hκ : Comparison.kappa (Real.exp (-(2 / 3) * ((N : ℝ) + 4))) ((N : ℝ) + 4) =
            Real.exp (-(2 / 3) * ((N : ℝ) + 4) + 2) := by
          unfold Comparison.kappa
          rw [← Real.exp_mul]
          congr 1
          field_simp
          ring
        rw [hκ, ← Real.exp_nat_mul]
        have : ((N : ℝ) + 4) * Real.exp (2 * (-(2 / 3) * ((N : ℝ) + 4) + 2)) * (1 + 2 * 1) ^ 16 / 1 =
            ((N : ℝ) + 4) * Real.exp (-(4 / 3) * ((N : ℝ) + 4) + 4) * 3 ^ 16 := by
          rw [show (2 : ℝ) * (-(2 / 3) * ((N : ℝ) + 4) + 2) = -(4 / 3) * ((N : ℝ) + 4) + 4 by ring]
          norm_num
        simpa using this.le.trans (le_add_of_nonneg_left (hh0 N))

end TerminalFieldCoulomb.Cube
