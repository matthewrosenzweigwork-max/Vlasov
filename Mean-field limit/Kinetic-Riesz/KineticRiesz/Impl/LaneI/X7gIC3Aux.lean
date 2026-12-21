module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Algebra.Support

/-!
# X7g IC.3a, arithmetic preliminaries (source l.8935-8968)

Elementary facts used for the integrability of the Serre stress: the support radius of a compactly supported
density, the segment bound `‖y‖ ≤ 2R` on the support of `ρ(x + (1-u) y) ρ(x - u y)`, and the entry bound
`|y_k y_l / |y|^(s+2)| ≤ |y|^(-s)`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Aux

open Set

variable {d : ℕ}

theorem support_radius {ρ : Pos d → ℝ} (hρ : HasCompactSupport ρ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ρ x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hρ.isCompact.isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun x hx => (hR x (subset_tsupport _ hx)).trans (le_max_left _ _)⟩

theorem segment_bound {ρ : Pos d → ℝ} {R : ℝ} (hR : ∀ x, ρ x ≠ 0 → ‖x‖ ≤ R)
    {x y : Pos d} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : ρ (x + (1 - u) • y) * ρ (x - u • y) ≠ 0) : ‖y‖ ≤ 2 * R := by
  have h1 : ρ (x + (1 - u) • y) ≠ 0 := left_ne_zero_of_mul h
  have h2 : ρ (x - u • y) ≠ 0 := right_ne_zero_of_mul h
  have hy : y = (x + (1 - u) • y) - (x - u • y) := by module
  calc ‖y‖ = ‖(x + (1 - u) • y) - (x - u • y)‖ := by rw [← hy]
    _ ≤ ‖x + (1 - u) • y‖ + ‖x - u • y‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (hR _ h1) (hR _ h2)
    _ = 2 * R := by ring

theorem kernel_entry_le {s : ℝ} (hs : 0 < s) (y : Pos d) (k l : Fin d) :
    |y k * y l / ‖y‖ ^ (s + 2)| ≤ ‖y‖ ^ (-s) := by
  by_cases hy : y = 0
  · subst hy
    simp [Real.zero_rpow (neg_ne_zero.2 hs.ne')]
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hk : |y k| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y k
      rwa [Real.norm_eq_abs] at this
    have hl : |y l| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y l
      rwa [Real.norm_eq_abs] at this
    have hkl : |y k * y l| ≤ ‖y‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hk hl (abs_nonneg _) hn.le
    have hpos : 0 < ‖y‖ ^ (s + 2) := Real.rpow_pos_of_pos hn _
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have e : ‖y‖ ^ (-s) * ‖y‖ ^ (s + 2) = ‖y‖ ^ 2 := by
      rw [← Real.rpow_add hn]
      norm_num
    rw [e]
    exact hkl

end KineticRiesz.Impl.LaneI.X7gIC3Aux
