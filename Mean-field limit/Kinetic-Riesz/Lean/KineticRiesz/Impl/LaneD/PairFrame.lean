module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Module

/-!
# th:failure (i), node Fi3a part d: the orthonormal frame of a pair of directions

Author: worker-D. Reviewer: worker-B. Helper on the path of `pairCentral_spec_ae` (hspec).

Source l.5841-5853: for unit `n₋, n₊` with `|⟪n₋, n₊⟫| < 1`, put `A = (n₊ - n₋)/|n₊ - n₋|`,
`B = (n₊ + n₋)/|n₊ + n₋|`; then `A, B` are orthonormal and `n± = ±cos θ A + sin θ B` with
`θ = arccos(|n₊ - n₋|/2) ∈ (0, π/2)`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairFrame

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthonormal frame `(A, B)` and angle `θ ∈ (0, π/2)` with `n₊ = cos θ A + sin θ B` and
`n₋ = -cos θ A + sin θ B` (l.5843). -/
theorem exists_frame {nm np : E} (hm : ‖nm‖ = 1) (hp : ‖np‖ = 1)
    (hin : |inner ℝ nm np| < 1) :
    ∃ θ ∈ Ioo 0 (Real.pi / 2), ∃ A B : E, ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ inner ℝ A B = 0 ∧
      Real.cos θ • A + Real.sin θ • B = np ∧ (-Real.cos θ) • A + Real.sin θ • B = nm := by
  set c := inner ℝ nm np with hc
  have hc' : inner ℝ np nm = c := by rw [hc, real_inner_comm]
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hin
  set a := ‖np - nm‖ with ha
  set b := ‖np + nm‖ with hb
  have ha2 : a ^ 2 = 2 - 2 * c := by
    rw [ha, norm_sub_sq_real, hp, hm, hc']; ring
  have hb2 : b ^ 2 = 2 + 2 * c := by
    rw [hb, norm_add_sq_real, hp, hm, hc']; ring
  have ha0 : 0 < a := by
    rcases (norm_nonneg (np - nm)).lt_or_eq with h | h
    · exact h
    · rw [← ha] at h; nlinarith
  have hb0 : 0 < b := by
    rcases (norm_nonneg (np + nm)).lt_or_eq with h | h
    · exact h
    · rw [← hb] at h; nlinarith
  have ha1 : a / 2 < 1 := by nlinarith
  have hcos : Real.cos (Real.arccos (a / 2)) = a / 2 :=
    Real.cos_arccos (by linarith) ha1.le
  have hsin : Real.sin (Real.arccos (a / 2)) = b / 2 := by
    rw [Real.sin_arccos, show 1 - (a / 2) ^ 2 = (b / 2) ^ 2 by nlinarith,
      Real.sqrt_sq (by positivity)]
  refine ⟨Real.arccos (a / 2), ⟨Real.arccos_pos.2 ha1, Real.arccos_lt_pi_div_two.2 (by positivity)⟩,
    a⁻¹ • (np - nm), b⁻¹ • (np + nm), ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg ha0.le, ← ha, inv_mul_cancel₀ ha0.ne']
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hb0.le, ← hb, inv_mul_cancel₀ hb0.ne']
  · rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hm, hc', ← hc]
    ring
  · rw [hcos, hsin, smul_smul, smul_smul, show a / 2 * a⁻¹ = 1 / 2 by field_simp,
      show b / 2 * b⁻¹ = 1 / 2 by field_simp]
    module
  · rw [hcos, hsin, smul_smul, smul_smul, show -(a / 2) * a⁻¹ = -(1 / 2) by field_simp,
      show b / 2 * b⁻¹ = 1 / 2 by field_simp]
    module

end KineticRiesz.Impl.LaneD.PairFrame
