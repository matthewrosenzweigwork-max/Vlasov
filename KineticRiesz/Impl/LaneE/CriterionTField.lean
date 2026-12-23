module

public import KineticRiesz.Impl.LaneE.CriterionTruncK
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.NoCollision

/-!
# prop:criterion, #localflow: the truncated `N`-particle acceleration field

`truncAcc c R K X i = c ∑_{j ≠ i} K^{⟨R⟩}(X_i - X_j)` on positions `X : Fin N → ℝ^d`. It is `C¹`,
globally Lipschitz and bounded (fixed `N`). The truncated pair field is
`pairField c K^{⟨R⟩} Z = (v_i, truncAcc (x))_i`, and it agrees with `pairField c K` on
configurations whose pairwise distances are all `≥ 2/R`. Consumer: truncated flows `X^R` (PRD-23).
-/

set_option autoImplicit false

@[expose] public section

open Set
open scoped NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

/-- Truncated accelerations. -/
noncomputable def truncAcc (c R : ℝ) (K : Pos d → Pos d) (X : Fin N → Pos d) : Fin N → Pos d :=
  fun i => c • ∑ j ∈ Finset.univ.filter (· ≠ i), truncK R K (X i - X j)

theorem pairField_truncK (c R : ℝ) (K : Pos d → Pos d) (Z : Config d N) :
    pairField c (truncK R K) Z = fun i => ((Z i).2, truncAcc c R K (fun j => (Z j).1) i) := rfl

/-- `2/R`-separated configurations. -/
def IsSep (R : ℝ) (Z : Config d N) : Prop := ∀ i j, i ≠ j → 2 ≤ R * ‖(Z i).1 - (Z j).1‖

theorem pairField_truncK_eq {R : ℝ} (hR : 0 < R) (c : ℝ) (K : Pos d → Pos d) {Z : Config d N}
    (hZ : IsSep R Z) : pairField c (truncK R K) Z = pairField c K Z := by
  funext i
  simp only [pairField]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  exact truncK_eq hR K (hZ i j (Finset.mem_filter.1 hj).2.symm)

theorem isSep_noCollision {R : ℝ} {Z : Config d N} (hZ : IsSep R Z) : NoCollision Z := by
  intro i j hij h
  have := hZ i j hij
  rw [h, sub_self, norm_zero, mul_zero] at this
  linarith

theorem truncAcc_lipschitz (c : ℝ) {R : ℝ} {K : Pos d → Pos d} {L : ℝ≥0}
    (hL : LipschitzWith L (truncK R K)) :
    LipschitzWith (Real.toNNReal (|c| * N * L * 2)) (truncAcc (N := N) c R K) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  simp only [truncAcc, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ j, ‖truncK R K (X i - X j) - truncK R K (Y i - Y j)‖ ≤ L * (2 * ‖X - Y‖) := by
    intro j
    rw [← dist_eq_norm]
    refine (hL.dist_le_mul _ _).trans ?_
    gcongr
    rw [dist_eq_norm, show X i - X j - (Y i - Y j) = (X - Y) i - (X - Y) j by simp; abel]
    calc ‖(X - Y) i - (X - Y) j‖ ≤ ‖(X - Y) i‖ + ‖(X - Y) j‖ := norm_sub_le _ _
      _ ≤ ‖X - Y‖ + ‖X - Y‖ := add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
      _ = 2 * ‖X - Y‖ := by ring
  calc |c| * ‖∑ j ∈ Finset.univ.filter (· ≠ i), (truncK R K (X i - X j) - truncK R K (Y i - Y j))‖
      ≤ |c| * ∑ j ∈ Finset.univ.filter (· ≠ i), (L * (2 * ‖X - Y‖)) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
    _ ≤ |c| * ∑ _j : Fin N, (L * (2 * ‖X - Y‖)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => by positivity)) (abs_nonneg c)
    _ = |c| * N * L * 2 * ‖X - Y‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem truncAcc_bound (c : ℝ) {R : ℝ} {K : Pos d → Pos d} {B : ℝ}
    (hB : ∀ y, ‖truncK R K y‖ ≤ B) (X : Fin N → Pos d) :
    ‖truncAcc c R K X‖ ≤ |c| * N * max B 0 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [truncAcc, norm_smul, Real.norm_eq_abs]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  calc ‖∑ j ∈ Finset.univ.filter (· ≠ i), truncK R K (X i - X j)‖
      ≤ ∑ j ∈ Finset.univ.filter (· ≠ i), max B 0 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hB _).trans (le_max_left _ _))
    _ ≤ ∑ _j : Fin N, max B 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => le_max_right _ _)
    _ = N * max B 0 := by simp

theorem truncAcc_contDiff (c : ℝ) {R : ℝ} (hR : 0 < R) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) : ContDiff ℝ 1 (truncAcc (N := N) c R K) := by
  refine contDiff_pi.2 fun i => ?_
  refine ContDiff.const_smul c (ContDiff.sum fun j _ => ?_)
  exact (contDiff_truncK hR hK2).comp (by fun_prop : ContDiff ℝ 1 fun X : Fin N → Pos d => X i - X j)

end KineticRiesz.Impl.LaneE.Criterion
