module

public import KineticRiesz.Impl.LaneC.PropGradientTreeAnti

/-!
# S6 (sec:geometry#forest), the perturbation relative to free motion (l.2113-2125)

For a path `X_{u,t}` with lag `τ = t - u`, write `X(z) = x - τ v + R(z)`, where `R` is the row
remainder (`|R| ≤ Cr τ²`, `Lip R ≤ Cr τ²`, lane C's `flowAt_row`/`row_lip`). For the difference of two
shifted paths
`D = X(x_l, v_l - a_l) + b_l - X(x_p, v_p - a_p) - b_p`
(velocity shift: `a = ζ U`, `b = 0`; position shift: `a = 0`, `b = E`; unshifted: `a = b = 0`),
the perturbation `P = D - ((x_l - x_p) - τ (v_l - v_p))` equals
`τ (a_l - a_p) + R(x_l, v_l - a_l) - R(x_p, v_p - a_p) + b_l - b_p` ("the error in position relative to
free motion is `τ ζ U + ∫ (τ - s) F`", l.2115-2117).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The algebraic identity behind the perturbation. -/
theorem pert_eq (X : Phase d → Pos d) (τ : ℝ) (zl zp : Phase d) (al ap bl bp : Pos d) :
    (X (zl.1, zl.2 - al) + bl - (X (zp.1, zp.2 - ap) + bp)) - ((zl.1 - zp.1) - τ • (zl.2 - zp.2)) =
      τ • (al - ap) + (X (zl.1, zl.2 - al) - zl.1 + τ • (zl.2 - al)) -
        (X (zp.1, zp.2 - ap) - zp.1 + τ • (zp.2 - ap)) + (bl - bp) := by
  simp only [smul_sub]; abel

/-- Lipschitz bound of the perturbation. -/
theorem pert_lip {X : Phase d → Pos d} {τ Cr : ℝ} (hτ : 0 ≤ τ)
    (hrow : ∀ z z' : Phase d,
      ‖(X z - z.1 + τ • z.2) - (X z' - z'.1 + τ • z'.2)‖ ≤ Cr * τ ^ 2 * ‖z - z'‖)
    (zl zp zl' zp' : Phase d) (al ap bl bp al' ap' bl' bp' : Pos d) :
    ‖((X (zl.1, zl.2 - al) + bl - (X (zp.1, zp.2 - ap) + bp)) - ((zl.1 - zp.1) - τ • (zl.2 - zp.2))) -
      ((X (zl'.1, zl'.2 - al') + bl' - (X (zp'.1, zp'.2 - ap') + bp')) -
        ((zl'.1 - zp'.1) - τ • (zl'.2 - zp'.2)))‖ ≤
    τ * (‖al - al'‖ + ‖ap - ap'‖) +
      Cr * τ ^ 2 * (‖((zl.1, zl.2 - al) : Phase d) - (zl'.1, zl'.2 - al')‖ +
        ‖((zp.1, zp.2 - ap) : Phase d) - (zp'.1, zp'.2 - ap')‖) + (‖bl - bl'‖ + ‖bp - bp'‖) := by
  rw [pert_eq, pert_eq]
  have h1 := hrow (zl.1, zl.2 - al) (zl'.1, zl'.2 - al')
  have h2 := hrow (zp.1, zp.2 - ap) (zp'.1, zp'.2 - ap')
  simp only at h1 h2
  set Rl := X (zl.1, zl.2 - al) - zl.1 + τ • (zl.2 - al)
  set Rl' := X (zl'.1, zl'.2 - al') - zl'.1 + τ • (zl'.2 - al')
  set Rp := X (zp.1, zp.2 - ap) - zp.1 + τ • (zp.2 - ap)
  set Rp' := X (zp'.1, zp'.2 - ap') - zp'.1 + τ • (zp'.2 - ap')
  have e : τ • (al - ap) + Rl - Rp + (bl - bp) - (τ • (al' - ap') + Rl' - Rp' + (bl' - bp')) =
      τ • (al - al') - τ • (ap - ap') + (Rl - Rl') - (Rp - Rp') + (bl - bl') - (bp - bp') := by
    simp only [smul_sub]; abel
  rw [e]
  have ha : ‖τ • (al - al')‖ = τ * ‖al - al'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
  have hb : ‖τ • (ap - ap')‖ = τ * ‖ap - ap'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
  calc ‖τ • (al - al') - τ • (ap - ap') + (Rl - Rl') - (Rp - Rp') + (bl - bl') - (bp - bp')‖
      ≤ ‖τ • (al - al')‖ + ‖τ • (ap - ap')‖ + ‖Rl - Rl'‖ + ‖Rp - Rp'‖ + ‖bl - bl'‖ + ‖bp - bp'‖ := by
        have n1 := norm_sub_le (τ • (al - al') - τ • (ap - ap') + (Rl - Rl') - (Rp - Rp') + (bl - bl'))
          (bp - bp')
        have n2 := norm_add_le (τ • (al - al') - τ • (ap - ap') + (Rl - Rl') - (Rp - Rp')) (bl - bl')
        have n3 := norm_sub_le (τ • (al - al') - τ • (ap - ap') + (Rl - Rl')) (Rp - Rp')
        have n4 := norm_add_le (τ • (al - al') - τ • (ap - ap')) (Rl - Rl')
        have n5 := norm_sub_le (τ • (al - al')) (τ • (ap - ap'))
        linarith
    _ ≤ _ := by rw [ha, hb]; linarith

/-- Absolute bound of the perturbation. -/
theorem pert_abs {X : Phase d → Pos d} {τ Cr : ℝ} (hτ : 0 ≤ τ)
    (hrow0 : ∀ z : Phase d, ‖X z - z.1 + τ • z.2‖ ≤ Cr * τ ^ 2)
    (zl zp : Phase d) (al ap bl bp : Pos d) :
    ‖(X (zl.1, zl.2 - al) + bl - (X (zp.1, zp.2 - ap) + bp)) - ((zl.1 - zp.1) - τ • (zl.2 - zp.2))‖ ≤
      τ * (‖al‖ + ‖ap‖) + 2 * (Cr * τ ^ 2) + (‖bl‖ + ‖bp‖) := by
  rw [pert_eq]
  have h1 := hrow0 (zl.1, zl.2 - al)
  have h2 := hrow0 (zp.1, zp.2 - ap)
  simp only at h1 h2
  have hn : ‖τ • (al - ap)‖ ≤ τ * (‖al‖ + ‖ap‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hτ
  calc ‖τ • (al - ap) + (X (zl.1, zl.2 - al) - zl.1 + τ • (zl.2 - al)) -
        (X (zp.1, zp.2 - ap) - zp.1 + τ • (zp.2 - ap)) + (bl - bp)‖
      ≤ ‖τ • (al - ap)‖ + ‖X (zl.1, zl.2 - al) - zl.1 + τ • (zl.2 - al)‖ +
          ‖X (zp.1, zp.2 - ap) - zp.1 + τ • (zp.2 - ap)‖ + ‖bl - bp‖ :=
        by
          have n1 := norm_add_le (τ • (al - ap) + (X (zl.1, zl.2 - al) - zl.1 + τ • (zl.2 - al)) -
            (X (zp.1, zp.2 - ap) - zp.1 + τ • (zp.2 - ap))) (bl - bp)
          have n2 := norm_sub_le (τ • (al - ap) + (X (zl.1, zl.2 - al) - zl.1 + τ • (zl.2 - al)))
            (X (zp.1, zp.2 - ap) - zp.1 + τ • (zp.2 - ap))
          have n3 := norm_add_le (τ • (al - ap)) (X (zl.1, zl.2 - al) - zl.1 + τ • (zl.2 - al))
          linarith
    _ ≤ _ := by linarith [norm_sub_le bl bp]

/-- Coordinates of a rescaled difference. -/
theorem le_of_unscale {m : ℕ} {H : ℝ} (hH : 0 < H) (z z' : Fin m → Phase d) (n : Fin m) :
    ‖(z n).1 - (z' n).1‖ ≤ H * ‖unscale H z - unscale H z'‖ ∧
      ‖(z n).2 - (z' n).2‖ ≤ ‖unscale H z - unscale H z'‖ := by
  have h := norm_le_pi_norm (unscale H z - unscale H z') n
  rw [Pi.sub_apply, norm_unscale_sub_apply hH] at h
  refine ⟨?_, (le_max_right _ _).trans h⟩
  have h1 := (le_max_left _ _).trans h
  have := mul_le_mul_of_nonneg_left h1 hH.le
  rwa [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] at this

theorem continuous_unscale {m : ℕ} (H : ℝ) : Continuous (unscale (d := d) (m := m) H) := by
  unfold unscale
  fun_prop

/-- A map whose increments are controlled by those of a continuous map is continuous. -/
theorem continuous_of_le_mul {α β γ : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {f : α → β} {g : α → γ} {K : ℝ} (hg : Continuous g)
    (hfg : ∀ a b, dist (f a) (f b) ≤ K * dist (g a) (g b)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h0 : Filter.Tendsto (fun b => |K| * dist (g b) (g a)) (nhds a) (nhds 0) := by
    have := ((hg.tendsto a).dist (tendsto_const_nhds (x := g a))).const_mul |K|
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun b => ?_) h0
  exact (hfg b a).trans (mul_le_mul_of_nonneg_right (le_abs_self K) dist_nonneg)

end KineticRiesz.Impl.LaneC.PropGradientAux
