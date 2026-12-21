module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# th:round, node TR10a (part): counting grid faces (source l.6961-6963)

"For a scalar of bounded density on a compact interval, the probability of being within `r` of a grid
face is at most `Cr/D` for mesh `D ≤ 1`, by counting faces." Lebesgue form: the points of `[-K, K]`
within `r` of `Dℤ` have measure at most `(2(K+r)/D + 1) · 2r`. Consumer: TR10a. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Set Finset

/-- TR10a (grid faces, l.6961-6963): the points of `[-K, K]` within `r` of the grid `Dℤ` have
Lebesgue measure at most `(2(K+r)/D + 1) · 2r` ("counting faces"). -/
theorem volume_near_grid_le {D r K : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hK : 0 ≤ K) :
    volume ({x : ℝ | ∃ n : ℤ, |x - n * D| < r} ∩ Set.Icc (-K) K) ≤
      ENNReal.ofReal ((2 * (K + r) / D + 1) * (2 * r)) := by
  set a : ℤ := ⌈(-K - r) / D⌉
  set b : ℤ := ⌊(K + r) / D⌋
  have hsub : {x : ℝ | ∃ n : ℤ, |x - n * D| < r} ∩ Set.Icc (-K) K ⊆
      ⋃ n ∈ Finset.Icc a b, Set.Ioo (n * D - r) (n * D + r) := by
    rintro x ⟨⟨n, hn⟩, hx1, hx2⟩
    rw [abs_lt] at hn
    have hlo : (-K - r) / D ≤ n := by
      rw [div_le_iff₀ hD]; linarith
    have hhi : (n : ℝ) ≤ (K + r) / D := by
      rw [le_div_iff₀ hD]; linarith
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_Ioo]
    exact ⟨n, ⟨Int.ceil_le.2 hlo, Int.le_floor.2 hhi⟩, by linarith, by linarith⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hlen : ∀ n ∈ Finset.Icc a b, volume (Set.Ioo ((n : ℝ) * D - r) (n * D + r)) =
      ENNReal.ofReal (2 * r) := by
    intro n _
    rw [Real.volume_Ioo]
    congr 1; ring
  rw [Finset.sum_congr rfl hlen, Finset.sum_const, nsmul_eq_mul]
  have hb : (b : ℝ) ≤ (K + r) / D := Int.floor_le _
  have ha : (-K - r) / D ≤ (a : ℝ) := Int.le_ceil _
  have hdiff : (-K - r) / D = -((K + r) / D) := by ring
  have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * (K + r) / D + 1 := by
    rw [Int.card_Icc]
    rcases le_or_gt 0 (b + 1 - a) with h | h
    · have : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h]
      rw [show (((b + 1 - a).toNat : ℕ) : ℝ) = (((b + 1 - a).toNat : ℤ) : ℝ) from rfl, this]
      push_cast
      have : 2 * (K + r) / D = 2 * ((K + r) / D) := by ring
      linarith
    · rw [Int.toNat_of_nonpos h.le]
      simp only [Nat.cast_zero]
      positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by linarith))

end KineticRiesz.Impl.LaneG.Round
