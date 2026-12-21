module

public import KineticRiesz.LaneG.PerturbCore
public import KineticRiesz.LaneG.PerturbAsymp

/-!
# th:failure, sub-chain (v), node Fv1 (deterministic core): within-group distances at the endpoints

Source l.6382-6387: "At either endpoint, distances within groups are comparable to `h` by eq:tails,
its analogue for triples, eq:motion and the lower bound on limiting velocity gaps."

* `grp_within_dist_le`, `grp_within_dist_ge`: if every member of the exact motion is within `E` of
  the decoupled configuration `grpConfig C P w t` (eq:motion), the distance of two members of one
  group differs from their isolated-orbit distance by at most `2E` (the centre and boost terms
  cancel inside a group).
* `grp_within_dist_endpoint`: with `E = Cst t² A` (the form of eq:motion in the frozen
  `lem_perturb`), an isolated-orbit distance `≥ c|t|` and `4 Cst |t| A ≤ c`, the exact distance is
  `≥ (c/2)|t|`.
* `tendsto_accelA_mul_stepH_zero`: `A_N h_N → 0` for `s = 0` (`D = 3`, `H = 1000`); the case
  `s > 0` is the staged `tendsto_accelA_mul_stepH` (KineticRiesz.LaneG.PerturbAsymp).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

theorem grp_within_sub {m n : ℕ} (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m)
    (x : Config d (m * n)) (t : ℝ) (i : Fin n) (a b : Fin m) :
    (x (finProdFinEquiv (a, i))).1 - (x (finProdFinEquiv (b, i))).1 =
      ((w i t a).1 - (w i t b).1) +
        (((x (finProdFinEquiv (a, i))).1 - (grpConfig C P w t (finProdFinEquiv (a, i))).1) -
          ((x (finProdFinEquiv (b, i))).1 - (grpConfig C P w t (finProdFinEquiv (b, i))).1)) := by
  rw [grpConfig_fst, grpConfig_fst]
  abel

/-- Upper bound: exact within-group distance `≤` isolated distance `+ 2E`. -/
theorem grp_within_dist_le {m n : ℕ} {C P : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    {x : Config d (m * n)} {t E : ℝ} (hx : ∀ j, ‖(x j).1 - (grpConfig C P w t j).1‖ ≤ E)
    (i : Fin n) (a b : Fin m) :
    ‖(x (finProdFinEquiv (a, i))).1 - (x (finProdFinEquiv (b, i))).1‖ ≤
      ‖(w i t a).1 - (w i t b).1‖ + 2 * E := by
  rw [grp_within_sub C P w x t i a b]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le ((x (finProdFinEquiv (a, i))).1 - (grpConfig C P w t (finProdFinEquiv (a, i))).1)
    ((x (finProdFinEquiv (b, i))).1 - (grpConfig C P w t (finProdFinEquiv (b, i))).1)
  linarith [hx (finProdFinEquiv (a, i)), hx (finProdFinEquiv (b, i))]

/-- Lower bound: exact within-group distance `≥` isolated distance `- 2E`. -/
theorem grp_within_dist_ge {m n : ℕ} {C P : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    {x : Config d (m * n)} {t E : ℝ} (hx : ∀ j, ‖(x j).1 - (grpConfig C P w t j).1‖ ≤ E)
    (i : Fin n) (a b : Fin m) :
    ‖(w i t a).1 - (w i t b).1‖ - 2 * E ≤
      ‖(x (finProdFinEquiv (a, i))).1 - (x (finProdFinEquiv (b, i))).1‖ := by
  have e := grp_within_sub C P w x t i a b
  have h1 : (w i t a).1 - (w i t b).1 =
      ((x (finProdFinEquiv (a, i))).1 - (x (finProdFinEquiv (b, i))).1) -
        (((x (finProdFinEquiv (a, i))).1 - (grpConfig C P w t (finProdFinEquiv (a, i))).1) -
          ((x (finProdFinEquiv (b, i))).1 - (grpConfig C P w t (finProdFinEquiv (b, i))).1)) := by
    rw [e]; abel
  have h2 := norm_sub_le ((x (finProdFinEquiv (a, i))).1 - (x (finProdFinEquiv (b, i))).1)
    (((x (finProdFinEquiv (a, i))).1 - (grpConfig C P w t (finProdFinEquiv (a, i))).1) -
      ((x (finProdFinEquiv (b, i))).1 - (grpConfig C P w t (finProdFinEquiv (b, i))).1))
  have h3 := norm_sub_le ((x (finProdFinEquiv (a, i))).1 - (grpConfig C P w t (finProdFinEquiv (a, i))).1)
    ((x (finProdFinEquiv (b, i))).1 - (grpConfig C P w t (finProdFinEquiv (b, i))).1)
  rw [← h1] at h2
  linarith [hx (finProdFinEquiv (a, i)), hx (finProdFinEquiv (b, i))]

/-- **Fv1 core**: with the eq:motion error `Cst t² A`, an isolated distance `≥ c|t|` and
`4 Cst |t| A ≤ c`, the exact within-group distance at time `t` is `≥ (c/2)|t|`. -/
theorem grp_within_dist_endpoint {m n : ℕ} {C P : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    {x : Config d (m * n)} {t Cst A c : ℝ}
    (hx : ∀ j, ‖(x j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * A) (i : Fin n) (a b : Fin m)
    (hw : c * |t| ≤ ‖(w i t a).1 - (w i t b).1‖) (hsmall : 4 * Cst * |t| * A ≤ c) :
    c / 2 * |t| ≤ ‖(x (finProdFinEquiv (a, i))).1 - (x (finProdFinEquiv (b, i))).1‖ := by
  have h := grp_within_dist_ge hx i a b
  have ht : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
  have key : 2 * (Cst * t ^ 2 * A) ≤ c / 2 * |t| := by
    rw [ht]
    have := mul_le_mul_of_nonneg_right hsmall (abs_nonneg t)
    nlinarith
  linarith

/-- `A_N h_N → 0` in the logarithmic case (`D = 3`, `H = 1000`). -/
theorem tendsto_accelA_mul_stepH_zero :
    Tendsto (fun N : ℕ => accelA d 0 3 N * stepH 1000 N) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 980)).comp
    tendsto_natCast_atTop_atTop |>.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply, accelA, ite_true, stepH]
  rw [← Real.rpow_add hNr]
  norm_num

end KineticRiesz.Impl.LaneG.Failure
