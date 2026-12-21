module

public import KineticRiesz.Frozen.LaneF.IsDyadicPartition
public import KineticRiesz.Impl.LaneF.ChoicesAux
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Provider for `KineticRiesz.LaneF.exists_dyadicPartition` (l.4063-4066; quarantined until sealed)

Exports `KineticRiesz.Impl.LaneF.exists_dyadicPartition` at exactly the frozen type.
Provenance: lane F's `Workers/F/impl/KineticRiesz/Impl/LaneF/Choices.lean`
(sha256 31d7b8c2da2cd1ddf115622d8785d79e2b45a3217c12e4ae9bf795a3df681c9a, FREEZE-4 version), split by lane D
(reviewer: F) into one provider module per anchor; the proof text is unchanged.
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneF.ChoicesAux

theorem exists_dyadicPartition (bst : ℝ) (hb : 0 < bst) :
    ∃ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar := by
  refine ⟨fun r => stepDown r - stepDown (2 * r), fun r => 1 - stepDown (r / bst),
    stepDown_contDiff.sub (stepDown_contDiff.comp (contDiff_const.mul contDiff_id)), ?_,
    contDiff_const.sub (stepDown_contDiff.comp (contDiff_id.div_const bst)),
    ⟨bst, hb, fun r hr => ?_⟩, fun r hr => ?_⟩
  · intro r hr
    by_contra hmem
    apply hr
    rcases not_and_or.1 (show ¬ (1 / 2 ≤ r ∧ r ≤ 2) from hmem) with h | h
    · push Not at h
      show stepDown r - stepDown (2 * r) = 0
      rw [stepDown_of_le_one (by linarith), stepDown_of_le_one (by linarith)]; ring
    · push Not at h
      show stepDown r - stepDown (2 * r) = 0
      rw [stepDown_of_two_le (by linarith), stepDown_of_two_le (by linarith)]; ring
  · have : r / bst ≤ 1 := by rw [div_le_one hb]; exact hr.le
    simp [stepDown_of_le_one this]
  · set x := r / bst with hx
    have hx0 : 0 < x := div_pos hr hb
    have hterm : ∀ k : ℕ, r / (bst / 2 ^ k) = 2 ^ k * x := fun k => by
      rw [hx]; field_simp
    simp_rw [hterm]
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 / x) (by norm_num : (1 : ℝ) < 2)
    have hbig : ∀ k, K ≤ k → 2 ≤ 2 ^ k * x := fun k hk => by
      have h1 : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      have h2 : 2 / x < 2 ^ K := hK
      rw [div_lt_iff₀ hx0] at h2
      nlinarith
    have hzero : ∀ k ∉ Finset.range K,
        stepDown (2 ^ k * x) - stepDown (2 * (2 ^ k * x)) = 0 := by
      intro k hk
      have hk' : K ≤ k := by simpa using hk
      have h1 := hbig k hk'
      rw [stepDown_of_two_le h1, stepDown_of_two_le (by linarith)]; ring
    rw [tsum_eq_sum hzero]
    have htel : ∀ k : ℕ, stepDown (2 * (2 ^ k * x)) = stepDown (2 ^ (k + 1) * x) := fun k => by
      rw [pow_succ]; ring_nf
    simp_rw [htel]
    rw [Finset.sum_range_sub' (fun k => stepDown (2 ^ k * x)) K]
    rw [stepDown_of_two_le (hbig K le_rfl)]
    simp only [pow_zero, one_mul, sub_zero]
    rw [hx]; ring

end KineticRiesz.Impl.LaneF
