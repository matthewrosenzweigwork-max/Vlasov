module

public import KineticRiesz.Impl.LaneD.CoordExp
public import KineticRiesz.Impl.LaneD.FieldConv

/-!
# lem:local, node L4 step 3c (part 1): coordinate norms and weighted mollification (lane D)

- `norm_le_sum_coord`: a real `k`-linear form on `ℝ^d` is bounded in norm by the sum of its absolute values on the
  orthonormal basis multi-indices. This turns BIneq's coordinate bounds into the full norm used by FieldQuant.
- `norm_conv_weighted_le`: for a mollifier `χ ≥ 0` with `∫χ = 1` and support in the unit ball, a decay
  `‖G y‖ ≤ A (1+‖y‖)^{-N}` passes to `χ ⋆ G` with constant `2^N A`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Quant

open KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv

variable {d : ℕ}

theorem norm_le_sum_coord {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Pos d) ℝ) :
    ‖M‖ ≤ ∑ I : Fin k → Fin d, |M (fun j => eb d (I j))| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun I _ => abs_nonneg _) fun a => ?_
  have h := inner_apply_eq_sum M a (1 : ℝ)
  have h1 : inner ℝ (1 : ℝ) (M a) = M a := by simp
  have h2 : ∀ I : Fin k → Fin d, inner ℝ ((∏ j, inner ℝ (eb d (I j)) (a j)) • (1 : ℝ))
      (M (fun j => eb d (I j))) = (∏ j, inner ℝ (eb d (I j)) (a j)) * M (fun j => eb d (I j)) := by
    intro I; simp [mul_comm]
  rw [h1] at h
  rw [h, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [h2 I, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_prod_inner_le I a) (abs_nonneg _)

theorem one_add_rpow_neg_sub_le {N : ℝ} (hN : 0 ≤ N) {x y : Pos d} (hy : ‖y‖ ≤ 1) :
    (1 + ‖x - y‖) ^ (-N) ≤ 2 ^ N * (1 + ‖x‖) ^ (-N) := by
  have hx1 : 0 < 1 + ‖x‖ := by positivity
  have hle : (1 + ‖x‖) / 2 ≤ 1 + ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith [norm_nonneg y, norm_nonneg (x - y)]
  calc (1 + ‖x - y‖) ^ (-N) ≤ ((1 + ‖x‖) / 2) ^ (-N) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = 2 ^ N * (1 + ‖x‖) ^ (-N) := by
        rw [Real.div_rpow hx1.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
          mul_comm]

theorem norm_conv_weighted_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : Pos d → ℝ}
    (hχ0 : ∀ x, 0 ≤ χ x) (hχi : Integrable χ) (hχ1 : ∫ x, χ x = 1)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 1) {G : Pos d → F} {A N : ℝ} (hN : 0 ≤ N)
    (hA : ∀ y, ‖G y‖ ≤ A * (1 + ‖y‖) ^ (-N)) (x : Pos d) :
    ‖conv χ G x‖ ≤ 2 ^ N * A * (1 + ‖x‖) ^ (-N) := by
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA 0)
    have hp : 0 < (1 + ‖(0 : Pos d)‖) ^ (-N) := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  set c : ℝ := 2 ^ N * A * (1 + ‖x‖) ^ (-N) with hc
  unfold conv
  calc ‖∫ y, χ y • G (x - y)‖ ≤ ∫ y, χ y * c :=
        norm_integral_le_of_norm_le (hχi.mul_const c) (ae_of_all _ fun y => by
          rw [norm_smul, Real.norm_of_nonneg (hχ0 y)]
          by_cases hy : χ y = 0
          · rw [hy, zero_mul, zero_mul]
          · have hy1 : ‖y‖ ≤ 1 := by
              have : y ∈ Metric.closedBall (0 : Pos d) 1 := hsupp (subset_tsupport χ hy)
              simpa using this
            refine mul_le_mul_of_nonneg_left ((hA _).trans ?_) (hχ0 y)
            calc A * (1 + ‖x - y‖) ^ (-N) ≤ A * (2 ^ N * (1 + ‖x‖) ^ (-N)) :=
                  mul_le_mul_of_nonneg_left (one_add_rpow_neg_sub_le hN hy1) hA0
              _ = c := by rw [hc]; ring)
    _ = c := by rw [integral_mul_const, hχ1, one_mul]

end KineticRiesz.Impl.LaneD.L4Quant
