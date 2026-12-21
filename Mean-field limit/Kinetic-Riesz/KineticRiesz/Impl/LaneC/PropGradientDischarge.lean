module

public import KineticRiesz.Exponents.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# prop:gradient, node G13 (part a): discharge facts for the conditional premises of the G5/G6/G8 helpers

Author B. The helpers `qPair_intersecting_rate_A` (G5-Q) and its removal / mean-value analogues carry the
premises `0 < e`, `e < 1/2` (for `hilbert_bounds`), and an explicit polynomial-size deterministic bound `afieldBnd`
that enters only the bad-event term. The provider (G13) discharges them from the table row and the regime:
* `table_e_pos`: `0 < e` for every row `d ∈ {3, 4, 5}` of eq:table (for `d = 5`, from `x_* < 1/4`).
* `afield_expr_le`: the explicit expression of `afieldBnd` is at most `C N^p` in the regime `N^{-K₀} ≤ M ≤ H ≤ 1`.
* `bad_absorb`: a polynomially bounded factor times a `O(N^{-(p+γ)})` probability is `O(N^{-γ})`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open Set KineticRiesz KineticRiesz.Exponents

/-- `0 < e` in every row `d ∈ {3,4,5}` of eq:table (for `d = 5` the source has `0 < x_* < 1/4`). -/
theorem table_e_pos {d : ℕ} {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hx : 5 ≤ d → xs < 1 / 4) (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) : 0 < e := by
  rcases hrow with ⟨hd, -⟩ | ⟨hd, he, -⟩ | ⟨hd, he, -⟩ | ⟨hd, he, ha, -⟩ | ⟨hd, -⟩
  · omega
  · rw [he]; norm_num
  · rw [he]; norm_num
  · have := hx (by omega); rw [he]; linarith
  · omega

/-- `P(bad) = O(N^{-(p+γ)})` against a factor of size `≤ N^p` gives `O(N^{-γ})`. -/
theorem bad_absorb {N Cs p γ X Pb : ℝ} (hN : 1 ≤ N) (hX : X ≤ N ^ p) (hP0 : 0 ≤ Pb)
    (hP : Pb ≤ Cs * N ^ (-(p + γ))) : X * Pb ≤ Cs * N ^ (-γ) := by
  have hN0 : 0 < N := by linarith
  calc X * Pb ≤ N ^ p * (Cs * N ^ (-(p + γ))) := mul_le_mul hX hP hP0 (Real.rpow_nonneg hN0.le _)
    _ = Cs * N ^ (-γ) := by
      rw [mul_left_comm, ← Real.rpow_add hN0]
      congr 2
      ring

/-- The explicit deterministic sup bound of the displayed field is polynomial in `N` in the shift regime. -/
theorem afield_expr_le {CA K₀ δ H M α N : ℝ} (hCA : 0 ≤ CA) (hN : 2 ≤ N) (hM : 0 < M)
    (hMK : N ^ (-K₀) ≤ M) (hMH : M ≤ H) (hH1 : H ≤ 1) (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    2 * CA * (1 + (H + (max K₀ 0 / Real.log 2 * Real.log N + 1) *
        (H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹)) +
      (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α)) ≤
    2 * CA * (2 + 3 * (max K₀ 0 / Real.log 2 + 1)) * N ^ (2 + max K₀ 0 * (α + 2)) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hH : 0 < H := hM.trans_le hMH
  set K' : ℝ := max K₀ 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hMK' : N ^ (-K') ≤ M := (Real.rpow_le_rpow_of_exponent_le hN1 (by
    have := le_max_left K₀ 0; linarith)).trans hMK
  have hNK : 0 < N ^ (-K') := Real.rpow_pos_of_pos hN0 _
  set A : ℝ := K' / Real.log 2 with hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ A := div_nonneg hK'0 hlog2.le
  set p : ℝ := 2 + K' * (α + 2) with hp
  have hp0 : 0 ≤ p := by positivity
  set P : ℝ := N ^ p with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 hp0
  have hlogN : Real.log N ≤ N := by
    have := Real.log_le_sub_one_of_pos hN0; linarith
  have hS : A * Real.log N + 1 ≤ (A + 1) * N := by nlinarith [Real.log_nonneg hN1]
  have hS0 : 0 ≤ A * Real.log N + 1 := by
    have := Real.log_nonneg hN1; positivity
  -- the three polynomial factors
  have f1 : H * M ^ (-α - 1) ≤ N ^ (K' * (α + 1)) := by
    have h1 : M ^ (-α - 1) ≤ (N ^ (-K')) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hNK hMK' (by linarith)
    rw [← Real.rpow_mul hN0.le] at h1
    have : (-K') * (-α - 1) = K' * (α + 1) := by ring
    rw [this] at h1
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hM.le _) hH1).trans h1
  have f2 : (N ^ (-1 + δ) * H)⁻¹ ≤ N ^ (1 + K') := by
    have h1 : N ^ (-(1 + K')) ≤ N ^ (-1 + δ) * H := by
      rw [show -(1 + K') = -1 + -K' by ring, Real.rpow_add hN0]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (hMK'.trans hMH)
        hNK.le (Real.rpow_nonneg hN0.le _)
    have h2 := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) h1
    rwa [← Real.rpow_neg hN0.le, neg_neg] at h2
  have f3 : H ^ (-α) ≤ N ^ (K' * α) := by
    have h1 : H ^ (-α) ≤ M ^ (-α) := Real.rpow_le_rpow_of_nonpos hM hMH (by linarith)
    have h2 : M ^ (-α) ≤ (N ^ (-K')) ^ (-α) := Real.rpow_le_rpow_of_nonpos hNK hMK' (by linarith)
    rw [← Real.rpow_mul hN0.le] at h2
    have : (-K') * (-α) = K' * α := by ring
    rw [this] at h2
    exact h1.trans h2
  set q : ℝ := 1 + K' * (α + 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have e1 : N ^ (K' * (α + 1)) ≤ N ^ q :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hq]; nlinarith)
  have e2 : N ^ (1 + K') ≤ N ^ q :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hq]; nlinarith)
  have e3 : N ^ (K' * α) ≤ N ^ q :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hq]; nlinarith)
  have hNP : N * N ^ q = P := by
    have h1 : N ^ (1 + q) = N ^ (1 : ℝ) * N ^ q := Real.rpow_add hN0 1 q
    rw [Real.rpow_one] at h1
    rw [hP, ← h1]
    congr 1
    rw [hp, hq]; ring
  have hXq : H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹ ≤ 2 * N ^ q := by linarith [f1.trans e1, f2.trans e2]
  have hX0 : 0 ≤ H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹ := by positivity
  have hNq0 : 0 ≤ N ^ q := Real.rpow_nonneg hN0.le _
  have g1 : (A * Real.log N + 1) * (H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹) ≤ 2 * (A + 1) * P := by
    calc (A * Real.log N + 1) * (H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹)
        ≤ ((A + 1) * N) * (2 * N ^ q) := mul_le_mul hS hXq hX0 (by positivity)
      _ = 2 * (A + 1) * (N * N ^ q) := by ring
      _ = 2 * (A + 1) * P := by rw [hNP]
  have g2 : (A * Real.log N + 1) * H ^ (-α) ≤ (A + 1) * P := by
    calc (A * Real.log N + 1) * H ^ (-α) ≤ ((A + 1) * N) * N ^ q :=
          mul_le_mul hS (f3.trans e3) (Real.rpow_nonneg hH.le _) (by positivity)
      _ = (A + 1) * (N * N ^ q) := by ring
      _ = (A + 1) * P := by rw [hNP]
  have key : 1 + (H + (A * Real.log N + 1) * (H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹)) +
      (A * Real.log N + 1) * H ^ (-α) ≤ (2 + 3 * (A + 1)) * P := by
    nlinarith [hP1, g1, g2, hH1]
  calc 2 * CA * (1 + (H + (A * Real.log N + 1) * (H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹)) +
        (A * Real.log N + 1) * H ^ (-α)) ≤ 2 * CA * ((2 + 3 * (A + 1)) * P) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 * CA * (2 + 3 * (A + 1)) * N ^ (2 + K' * (α + 2)) := by rw [hP, hp]; ring

end KineticRiesz.Impl.LaneC.PropGradientAux
