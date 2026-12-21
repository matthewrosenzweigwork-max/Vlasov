module

public import KineticRiesz.Impl.LaneD.X7gBall
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow

/-!
# X7g node GP.4c, sub-step c3: time a source spends near the target (source l.8827-8831)

On a completed subinterval `I = [a₁, a₁ + Δ]` (every velocity changes by at most one, l.8807-8809), a source whose
velocity at `a₁` differs from the target's by at least `W > 2` has relative-position component along
`(v' - v)/|v' - v|` with derivative at least `W - 2`; hence it spends time at most `2r/(W - 2)` within distance `r`
of the target (`X7gBall.volume_time_in_ball_le`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

variable {d : ℕ}

/-- **GP.4c, sub-step c3.** -/
theorem source_time_in_ball_le {s : ℝ} {f : ℝ → Phase d → ℝ} {b : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {a₁ Δ : ℝ} (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {W : ℝ} (hW : 2 < W) {z z₀ : Phase d} (hzW : W ≤ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖) (r : ℝ) :
    volume {t ∈ Icc a₁ (a₁ + Δ) | ‖(Φ t z).1 - (Φ t z₀).1‖ < r} ≤
      ENNReal.ofReal (2 * r / (W - 2)) := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  set u : Pos d := (Φ a₁ z).2 - (Φ a₁ z₀).2 with hu
  have hu0 : 0 < ‖u‖ := by linarith
  set e : Pos d := ‖u‖⁻¹ • u with he
  have he1 : ‖e‖ ≤ 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
  have heu : inner ℝ e u = ‖u‖ := by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hder : ∀ w : Phase d, ∀ t ∈ Icc a₁ (a₁ + Δ),
      HasDerivWithinAt (fun τ => (Φ τ w).1) (Φ t w).2 (Icc a₁ (a₁ + Δ)) t := fun w t ht =>
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivWithinAt t
      ((hΦ'.2 w t (hI ht)).mono hI))
  refine volume_time_in_ball_le (by linarith) he1
    (fun t ht => (hder z t ht).sub (hder z₀ t ht)) (fun t ht => ?_)
  have hsplit : (Φ t z).2 - (Φ t z₀).2 = u + (((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2)) := by
    rw [hu]; abel
  rw [hsplit, inner_add_right, heu]
  have h2 : |inner ℝ e (((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2))| ≤ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h3 := norm_sub_le ((Φ t z).2 - (Φ a₁ z).2) ((Φ t z₀).2 - (Φ a₁ z₀).2)
    have h4 := hstop t ht z
    have h5 := hstop t ht z₀
    calc ‖e‖ * ‖((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2)‖ ≤ 1 * 2 :=
          mul_le_mul he1 (by linarith) (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have := neg_abs_le (inner ℝ e (((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2)))
  linarith

end KineticRiesz.Impl.LaneD.X7g
