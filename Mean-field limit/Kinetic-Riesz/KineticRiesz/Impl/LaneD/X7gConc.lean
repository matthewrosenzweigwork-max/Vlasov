module

public import Mathlib.Analysis.MeanInequalities

/-!
# X7g node GP.5a: the concavity step of the stopping-time argument (source l.8862-8866)

"`M ≤ C ∑ (Δ_i + A^σ Δ_i^σ) ≤ C L + C A^σ M^{1-σ} (∑ Δ_i)^σ ≤ C L + C L^σ (2+P(a)+M)`, where we used `M ≤ A`."
Hölder with exponents `1/(1-σ)` and `1/σ` gives `∑ Δ_i^σ ≤ M^{1-σ} (∑ Δ_i)^σ`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Finset

/-- `∑_{i<M} Δ_i^σ ≤ M^{1-σ} (∑_{i<M} Δ_i)^σ` for `0 < σ < 1` (concavity, via Hölder). -/
theorem sum_rpow_le_card_rpow_mul {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {M : ℕ} {Δ : ℕ → ℝ}
    (hΔ : ∀ i, 0 ≤ Δ i) :
    ∑ i ∈ range M, Δ i ^ σ ≤ (M : ℝ) ^ (1 - σ) * (∑ i ∈ range M, Δ i) ^ σ := by
  have hpq : (1 / (1 - σ)).HolderConjugate (1 / σ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [one_div, one_div, inv_inv, inv_inv]; ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (range M) (f := fun _ => (1 : ℝ))
    (g := fun i => Δ i ^ σ) hpq (fun _ _ => zero_le_one) (fun i _ => Real.rpow_nonneg (hΔ i) _)
  simp only [one_mul, Real.one_rpow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  have hg : ∀ i ∈ range M, (Δ i ^ σ) ^ (1 / σ) = Δ i := fun i _ => by
    rw [← Real.rpow_mul (hΔ i), mul_one_div_cancel hσ0.ne', Real.rpow_one]
  rw [sum_congr rfl hg, one_div_one_div, one_div_one_div] at h
  exact h

/-- **GP.5a.** -/
theorem globalP_concavity {σ C L A : ℝ} {M : ℕ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {Δ : ℕ → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) (hL : ∑ i ∈ Finset.range M, Δ i ≤ L) (hMA : (M : ℝ) ≤ A)
    (hM : (M : ℝ) ≤ C * ∑ i ∈ Finset.range M, (Δ i + A ^ σ * Δ i ^ σ)) :
    (M : ℝ) ≤ C * L + C * L ^ σ * A := by
  have hS0 : 0 ≤ ∑ i ∈ range M, Δ i := sum_nonneg fun i _ => hΔ i
  have hconc := sum_rpow_le_card_rpow_mul hσ0 hσ1 (M := M) hΔ
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hpow1 : (M : ℝ) ^ (1 - σ) ≤ A ^ (1 - σ) :=
    Real.rpow_le_rpow hM0 hMA (by linarith)
  have hpow2 : (∑ i ∈ range M, Δ i) ^ σ ≤ L ^ σ := Real.rpow_le_rpow hS0 hL hσ0.le
  have hAσ : 0 ≤ A ^ σ := Real.rpow_nonneg hA _
  have hAA : A ^ σ * A ^ (1 - σ) = A := by
    rw [← Real.rpow_add' hA (by norm_num : σ + (1 - σ) ≠ 0)]; norm_num
  have hsplit : ∑ i ∈ range M, (Δ i + A ^ σ * Δ i ^ σ) =
      ∑ i ∈ range M, Δ i + A ^ σ * ∑ i ∈ range M, Δ i ^ σ := by
    rw [sum_add_distrib, mul_sum]
  rw [hsplit] at hM
  have hkey : A ^ σ * ∑ i ∈ range M, Δ i ^ σ ≤ L ^ σ * A := by
    calc A ^ σ * ∑ i ∈ range M, Δ i ^ σ
        ≤ A ^ σ * ((M : ℝ) ^ (1 - σ) * (∑ i ∈ range M, Δ i) ^ σ) :=
          mul_le_mul_of_nonneg_left hconc hAσ
      _ ≤ A ^ σ * (A ^ (1 - σ) * L ^ σ) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hS0 _)
            (Real.rpow_nonneg hA _)) hAσ
      _ = L ^ σ * A := by rw [← mul_assoc, hAA, mul_comm]
  calc (M : ℝ) ≤ C * (∑ i ∈ range M, Δ i + A ^ σ * ∑ i ∈ range M, Δ i ^ σ) := hM
    _ ≤ C * (L + L ^ σ * A) := mul_le_mul_of_nonneg_left (add_le_add hL hkey) hC
    _ = C * L + C * L ^ σ * A := by ring

end KineticRiesz.Impl.LaneD.X7g
