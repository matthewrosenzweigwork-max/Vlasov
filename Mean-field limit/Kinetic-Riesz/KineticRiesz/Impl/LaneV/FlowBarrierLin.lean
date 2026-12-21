module

public import KineticRiesz.Impl.LaneG.FailFlowE1Inst

/-!
# [FLOW-CD] node V7b: the barrier gives a time-linear pericentre bound (lane V)

From the OrbitPkg barrier premise `t² Mint ≤ 1/4 + K t² τ²/(τ² + t²)²` (so `t² Mint ≤ (1 + K)/4`) and
`Mint 0 λ 2 N r = 48 λ /(N r²)` one gets `r² ≥ 192 λ t²/(N (1 + K))`, hence `√(λ/(N(1+K))) t ≤ r`.
This feeds the time-linear E2 helper V7 (premise `c₁ t ≤ ρ`), PRD-81 (ii). Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open KineticRiesz KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb

/-- **[V7b]** (FLOWCD_D_SPLIT `V7bP`). -/
theorem barrier_lin {lam K τ t r : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) (hK : 0 ≤ K) (hτ : 0 < τ)
    (ht : 0 ≤ t) (hr : 0 < r)
    (h : t ^ 2 * Mint 0 lam 2 N r ≤ 1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) :
    Real.sqrt (lam / ((N : ℝ) * (1 + K))) * t ≤ r := by
  have h1 := sq_mul_le_of_hMt hτ hK h
  rw [Mint_zero_eq' lam 2 N hr] at h1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNK : 0 < (N : ℝ) * (1 + K) := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  -- `48 λ t² ≤ (1 + K) N r² / 4`
  have h2 : 48 * lam * t ^ 2 ≤ (1 + K) * (N : ℝ) * r ^ 2 / 4 := by
    have e : t ^ 2 * (lam / N * ((2 : ℕ) : ℝ) * 24 * (r ^ 2)⁻¹) = 48 * lam * t ^ 2 / ((N : ℝ) * r ^ 2) := by
      push_cast; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at h1
    nlinarith
  have h3 : lam / ((N : ℝ) * (1 + K)) * t ^ 2 ≤ r ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNK]
    nlinarith
  have h4 : Real.sqrt (lam / ((N : ℝ) * (1 + K)) * t ^ 2) ≤ r := by
    rw [Real.sqrt_le_left] <;> [exact h3; exact hr.le]
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq ht] at h4

end KineticRiesz.Impl.LaneV
