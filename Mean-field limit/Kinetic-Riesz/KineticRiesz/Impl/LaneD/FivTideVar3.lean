module

public import KineticRiesz.Impl.LaneG.FailFiv5VarBarrier

/-!
# th:failure (iv), node Fiv5 5e-TIDE, step G1: geometry along the exact motion (source l.6598-6615)

At one time `t`, `|t| ≤ h`, for a configuration `X` within `em` of the isolated motions
`grpConfig C P W t` (centres and boosts bounded by `R`, pair half differences `|y_i| ≤ Cw h`, `W i t 1 = -W i t 0`):
* separation: members of different groups are at distance `≥ |C_i - C_i'| - (2hR + 2Cw h + 2em)`;
* tide geometry: `|D_a - D| ≤ 2hR + Cw h + 2em` (`D_a = ½(x_{p₀}+x_{p₁}) - x_{l_a}`, `D = C_0 - C_l`),
  `|Y - y_0| ≤ em`, `|Y| ≤ Cw h + em` (`Y = ½(x_{p₀} - x_{p₁})`).
Also the scalar asymptotics `K (2n)^a ≤ ε` eventually, for `a < 0`.
UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

/-- `K (2n)^a ≤ ε` eventually, for `a < 0`. -/
theorem eventually_two_mul_rpow_le {a K ε : ℝ} (ha : a < 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K * (((2 * n : ℕ) : ℝ)) ^ a ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ))) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  have h2 := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).comp h1
  simp only [neg_neg] at h2
  have h3 := h2.const_mul K
  rw [mul_zero] at h3
  exact h3.eventually (ge_mem_nhds hε)

variable {d : ℕ}

/-- **5e-TIDE G1** (pointwise geometry). -/
theorem tide_geom {n : ℕ} (C P : Fin n → Pos d) (W : Fin n → ℝ → Config d 2) {X : Config d (2 * n)}
    {t h R Cw em : ℝ} (ht : |t| ≤ h) (hR : ∀ i, ‖C i‖ ≤ R ∧ ‖P i‖ ≤ R)
    (hW : ∀ i a, ‖(W i t a).1‖ ≤ Cw * h) (hWneg : ∀ i, (W i t 1).1 = -(W i t 0).1)
    (hX : ∀ j, ‖(X j).1 - (grpConfig C P W t j).1‖ ≤ em) :
    (∀ (a a' : Fin 2) (i i' : Fin n),
      ‖C i - C i'‖ - (2 * h * R + 2 * (Cw * h) + 2 * em) ≤
        ‖(X (finProdFinEquiv (a, i))).1 - (X (finProdFinEquiv (a', i'))).1‖) ∧
    (∀ (a : Fin 2) (i l : Fin n),
      ‖(1 / 2 : ℝ) • ((X (finProdFinEquiv (0, i))).1 + (X (finProdFinEquiv (1, i))).1) -
          (X (finProdFinEquiv (a, l))).1 - (C i - C l)‖ ≤ 2 * h * R + Cw * h + 2 * em) ∧
    (∀ i : Fin n,
      ‖(1 / 2 : ℝ) • ((X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1) - (W i t 0).1‖ ≤ em) ∧
    (∀ i : Fin n,
      ‖(1 / 2 : ℝ) • ((X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1)‖ ≤ Cw * h + em) := by
  -- errors
  set e : Fin n → Fin 2 → Pos d := fun i a =>
    (X (finProdFinEquiv (a, i))).1 - (grpConfig C P W t (finProdFinEquiv (a, i))).1 with he
  have heb : ∀ i a, ‖e i a‖ ≤ em := fun i a => hX _
  have hXe : ∀ i a, (X (finProdFinEquiv (a, i))).1 = (C i + t • P i) + (W i t a).1 + e i a := by
    intro i a
    rw [he]; simp only
    rw [grpConfig_fst_pair]; abel
  have htP : ∀ i i', ‖t • P i - t • P i'‖ ≤ 2 * h * R := by
    intro i i'
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have : ‖P i - P i'‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [(hR i).2, (hR i').2])
    calc |t| * ‖P i - P i'‖ ≤ h * (2 * R) :=
          mul_le_mul ht this (norm_nonneg _) ((abs_nonneg t).trans ht)
      _ = 2 * h * R := by ring
  refine ⟨fun a a' i i' => ?_, fun a i l => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hXe, hXe]
    have hid : (C i + t • P i) + (W i t a).1 + e i a - ((C i' + t • P i') + (W i' t a').1 + e i' a') =
        (C i - C i') + ((t • P i - t • P i') + ((W i t a).1 - (W i' t a').1) + (e i a - e i' a')) := by abel
    rw [hid]
    have h1 := norm_sub_le (C i - C i' + ((t • P i - t • P i') + ((W i t a).1 - (W i' t a').1) +
      (e i a - e i' a'))) ((t • P i - t • P i') + ((W i t a).1 - (W i' t a').1) + (e i a - e i' a'))
    rw [add_sub_cancel_right] at h1
    have h2 : ‖(t • P i - t • P i') + ((W i t a).1 - (W i' t a').1) + (e i a - e i' a')‖ ≤
        2 * h * R + 2 * (Cw * h) + 2 * em := by
      refine norm_add₃_le.trans ?_
      have := htP i i'
      have := (norm_sub_le (W i t a).1 (W i' t a').1).trans (add_le_add (hW i a) (hW i' a'))
      have := (norm_sub_le (e i a) (e i' a')).trans (add_le_add (heb i a) (heb i' a'))
      linarith
    linarith
  · rw [hXe, hXe, hXe, hWneg i]
    have hid : (1 / 2 : ℝ) • ((C i + t • P i) + (W i t 0).1 + e i 0 + ((C i + t • P i) + -(W i t 0).1 + e i 1)) -
        ((C l + t • P l) + (W l t a).1 + e l a) - (C i - C l) =
        (t • P i - t • P l) - (W l t a).1 + ((1 / 2 : ℝ) • (e i 0 + e i 1) - e l a) := by module
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
    have := htP i l
    have := hW l a
    have h3 : ‖(1 / 2 : ℝ) • (e i 0 + e i 1)‖ ≤ em := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := (norm_add_le (e i 0) (e i 1)).trans (add_le_add (heb i 0) (heb i 1))
      linarith
    have := heb l a
    linarith
  · rw [hXe, hXe, hWneg i]
    have hid : (1 / 2 : ℝ) • ((C i + t • P i) + (W i t 0).1 + e i 0 - ((C i + t • P i) + -(W i t 0).1 + e i 1)) -
        (W i t 0).1 = (1 / 2 : ℝ) • (e i 0 - e i 1) := by module
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := (norm_sub_le (e i 0) (e i 1)).trans (add_le_add (heb i 0) (heb i 1))
    linarith
  · rw [hXe, hXe, hWneg i]
    have hid : (1 / 2 : ℝ) • ((C i + t • P i) + (W i t 0).1 + e i 0 - ((C i + t • P i) + -(W i t 0).1 + e i 1)) =
        (W i t 0).1 + (1 / 2 : ℝ) • (e i 0 - e i 1) := by module
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := (norm_sub_le (e i 0) (e i 1)).trans (add_le_add (heb i 0) (heb i 1))
    have := hW i 0
    linarith

end KineticRiesz.Impl.LaneD.Fiv5
