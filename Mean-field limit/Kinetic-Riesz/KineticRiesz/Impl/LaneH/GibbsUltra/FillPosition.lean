module

public import KineticRiesz.Impl.LaneH.GibbsUltra.FillAxial

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory KineticRiesz KineticRiesz.LaneH Set Metric
open scoped ENNReal NNReal

variable {d N : ℕ}

/-- The position-rounding cube has its actual Euclidean diameter bound. -/
theorem roundX_pos_displacement (I : Finset (Fin d)) {u : ℝ} (hu : 0 < u) (z : Phase d) :
    ‖(roundX I u z).1 - z.1‖ ≤ Real.sqrt d * u := by
  classical
  have h (i : Fin d) : |(roundX I u z).1 i - z.1 i| ≤ u := by
    unfold roundX
    change |(if roundedIndex I z.2 i then u * ⌊z.1 i / u⌋ else z.1 i) - z.1 i| ≤ u
    by_cases hround : roundedIndex I z.2 i
    · rw [ite_eq_left hround,abs_le]
      have h1 := (le_div_iff₀ hu).1 (Int.floor_le (z.1 i / u))
      have h2 := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (z.1 i / u))
      constructor <;> linarith
    · simp only [ite_eq_right hround,sub_self,abs_zero]
      exact hu.le
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : Fin d, u ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => by
        have hi : ‖((roundX I u z).1-z.1) i‖ ≤ u := by
          simpa only [Real.norm_eq_abs,WithLp.ofLp_sub,Pi.sub_apply] using h i
        exact pow_le_pow_left₀ (norm_nonneg _) hi 2)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg d),Real.sqrt_sq hu.le]

theorem same_roundX_positions_close (I : Finset (Fin d)) {u : ℝ} (hu : 0 < u)
    {z w : Phase d} (he : roundX I u z = roundX I u w) :
    ‖z.1 - w.1‖ ≤ 2 * Real.sqrt d * u := by
  have hh := norm_sub_le_norm_sub_add_norm_sub z.1 (roundX I u z).1 w.1
  have h1 : ‖z.1 - (roundX I u z).1‖ ≤ Real.sqrt d * u := by
    rw [norm_sub_rev]
    exact roundX_pos_displacement I hu z
  have h2 : ‖(roundX I u z).1 - w.1‖ ≤ Real.sqrt d * u := by
    rw [he]
    exact roundX_pos_displacement I hu w
  exact hh.trans ((add_le_add h1 h2).trans_eq (by ring))

/-- A clipped pair potential can compare directly through the shared record:
the phase map here is the actual roundX, not coincidence of rounded states. -/
theorem rounded_pair_test_close (I : Finset (Fin d)) {u : ℝ} (hu : 0 < u)
    {L : ℝ≥0} {ψ : Pos d → ℝ} (hψ : LipschitzWith L ψ) (z w : Phase d) :
    |ψ (z.1 - w.1) - ψ ((roundX I u z).1 - (roundX I u w).1)| ≤
      2 * L * Real.sqrt d * u := by
  have he : ‖(z.1-w.1) - ((roundX I u z).1 - (roundX I u w).1)‖ ≤ 2 * Real.sqrt d * u := by
    rw [show (z.1-w.1)-((roundX I u z).1-(roundX I u w).1) =
      (z.1-(roundX I u z).1) + ((roundX I u w).1-w.1) by abel]
    have h1 := roundX_pos_displacement I hu z
    rw [norm_sub_rev] at h1
    exact (norm_add_le _ _).trans
      ((add_le_add h1 (roundX_pos_displacement I hu w)).trans_eq (by ring))
  rw [← Real.dist_eq]
  refine (hψ.dist_le_mul _ _).trans ?_
  rw [dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left he L.coe_nonneg).trans_eq (by ring)

end KineticRiesz.Impl.LaneH.GibbsUltra
