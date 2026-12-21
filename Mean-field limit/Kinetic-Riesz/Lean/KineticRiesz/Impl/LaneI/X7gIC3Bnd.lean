module

public import KineticRiesz.Impl.LaneI.X7gIC3Stress1
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Hull

/-!
# X7g IC.3b, uniform bounds and supports of the slab integrand at a fixed time

For a phase function `φ` supported in `‖w‖ ≤ R` with `|φ| ≤ C`: bounds on the moment matrix `A_{φ(x,·)}`, on
`ρ = ∫ φ(·,v) dv` and on the Serre stress entries, and vanishing of all of them for `‖x‖ > R`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Bnd

open MeasureTheory Set Metric KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Aux KineticRiesz.Impl.LaneI.X7gIC3Fub KineticRiesz.Impl.LaneI.X7gIC3Stress1

variable {d : ℕ}

theorem abs_augVec_le (v : Pos d) (i : Fin (d + 1)) : |augVec v i| ≤ 1 + ‖v‖ := by
  induction i using Fin.cases with
  | zero =>
    simp only [augVec, Fin.cons_zero, abs_one]
    linarith [norm_nonneg v]
  | succ k =>
    simp only [augVec, Fin.cons_succ]
    have := PiLp.norm_apply_le v k
    rw [Real.norm_eq_abs] at this
    linarith

theorem abs_integral_le_ball {F : Pos d → ℝ} {R B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ v, F v ≠ 0 → ‖v‖ ≤ R) (hb : ∀ v, ‖v‖ ≤ R → |F v| ≤ B) :
    |∫ v, F v| ≤ B * (volume : Measure (Pos d)).real (closedBall 0 R) := by
  have hg : Integrable ((closedBall (0 : Pos d) R).indicator fun _ => B) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hbd : ∀ v, ‖F v‖ ≤ (closedBall (0 : Pos d) R).indicator (fun _ => B) v := fun v => by
    by_cases hv : ‖v‖ ≤ R
    · rw [indicator_of_mem (by simpa using hv), Real.norm_eq_abs]
      exact hb v hv
    · have : F v = 0 := by
        by_contra h
        exact hv (hF v h)
      rw [this, norm_zero]
      exact indicator_nonneg (fun _ _ => hB) v
  have h := norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hbd)
  rw [integral_indicator_const _ measurableSet_closedBall, Real.norm_eq_abs, smul_eq_mul,
    mul_comm] at h
  exact h

theorem phase_bound {h : Pos d → ℝ} {R C : ℝ} (hR : ∀ v, h v ≠ 0 → ‖v‖ ≤ R)
    (hC : ∀ v, |h v| ≤ C) (i j : Fin (d + 1)) :
    |phaseMat h i j| ≤ ((1 + R) ^ 2 * C) * (volume : Measure (Pos d)).real (closedBall 0 R) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  show |∫ v, augVec v i * augVec v j * h v| ≤ _
  refine abs_integral_le_ball (R := R) (by positivity) ?_ ?_
  · intro v hv
    exact hR v (right_ne_zero_of_mul hv)
  · intro v hv
    have hRn : 0 ≤ R := (norm_nonneg v).trans hv
    have h1 : 1 + ‖v‖ ≤ 1 + R := by linarith
    rw [abs_mul, abs_mul]
    calc |augVec v i| * |augVec v j| * |h v| ≤ (1 + R) * (1 + R) * C :=
          mul_le_mul (mul_le_mul ((abs_augVec_le v i).trans h1) ((abs_augVec_le v j).trans h1)
            (abs_nonneg _) (by linarith)) (hC v) (abs_nonneg _) (by positivity)
      _ = (1 + R) ^ 2 * C := by ring

theorem rho_bound {φ : Phase d → ℝ} {R C : ℝ} (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ w, |φ w| ≤ C) (x : Pos d) :
    |spatialDensity φ x| ≤ C * (volume : Measure (Pos d)).real (closedBall 0 R) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  show |∫ v, φ (x, v)| ≤ _
  exact abs_integral_le_ball (F := fun v => φ (x, v)) hC0
    (fun v hv => (norm_snd_le (x, v)).trans (hR _ hv)) (fun v _ => hC _)

theorem rho_support {φ : Phase d → ℝ} {R : ℝ} (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) {x : Pos d}
    (hx : R < ‖x‖) : spatialDensity φ x = 0 := by
  have : ∀ v, φ (x, v) = 0 := fun v => by
    by_contra h
    have := (norm_fst_le (x, v)).trans (hR _ h)
    linarith
  simp [spatialDensity, this]

theorem phase_zero {φ : Phase d → ℝ} {R : ℝ} (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) {x : Pos d}
    (hx : R < ‖x‖) : phaseMat (fun v => φ (x, v)) = 0 := by
  have : ∀ v, φ (x, v) = 0 := fun v => by
    by_contra h
    have := (norm_fst_le (x, v)).trans (hR _ h)
    linarith
  ext i j
  simp [phaseMat, this]

theorem stress_support {s : ℝ} {ρ : Pos d → ℝ} {R : ℝ} (hR : ∀ x, ρ x ≠ 0 → ‖x‖ ≤ R) {x : Pos d}
    (hx : R < ‖x‖) : serreStress s ρ x = 0 := by
  refine support_zero x ?_
  intro hmem
  have hsub : Function.support ρ ⊆ closedBall (0 : Pos d) R := fun y hy => by
    rw [mem_closedBall_zero_iff]
    exact hR y hy
  have := (convex_closedBall (0 : Pos d) R).convexHull_subset_iff.2 hsub hmem
  rw [mem_closedBall_zero_iff] at this
  linarith

theorem stress_bound {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) {R M : ℝ} (hR : ∀ x, ρ x ≠ 0 → ‖x‖ ≤ R)
    (hM : ∀ x, |ρ x| ≤ M) (x : Pos d) (k l : Fin d) :
    |serreStress s ρ x k l| ≤ (1 / 2 : ℝ) * (M * M * ∫ y, hker (d := d) s R y) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hd := hd1_of hs hsd
  have hg : Integrable (fun q : ℝ × Pos d => (M * M) * (1 * hker (d := d) s R q.2))
      (UI.prod volume) :=
    (((integrable_const (1 : ℝ)).mul_prod (integrable_hker hd hsd R))).const_mul (M * M)
  have hbd : ∀ᵐ q ∂(UI.prod (volume : Measure (Pos d))),
      ‖ker s k l q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))‖ ≤
        (M * M) * (1 * hker (d := d) s R q.2) := by
    filter_upwards [ae_u_mem (volume : Measure (Pos d))] with q hq
    have hu : q.1 ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hq
    by_cases h0 : ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2) = 0
    · rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hM0) (by rw [one_mul]; exact hker_nonneg _ _ _)
    · have hy := segment_bound hR hu h0
      rw [hker_eq hy, one_mul, Real.norm_eq_abs, abs_mul, abs_mul]
      calc |ker s k l q.2| * (|ρ (x + (1 - q.1) • q.2)| * |ρ (x - q.1 • q.2)|)
          ≤ ‖q.2‖ ^ (-s) * (M * M) :=
            mul_le_mul (abs_ker_le hs k l _) (mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0)
              (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = M * M * ‖q.2‖ ^ (-s) := by ring
  have h1 := norm_integral_le_of_norm_le hg hbd
  have e : ∫ q : ℝ × Pos d, (1 : ℝ) * hker (d := d) s R q.2 ∂(UI.prod volume) =
      (∫ _ : ℝ, (1 : ℝ) ∂UI) * ∫ y, hker (d := d) s R y :=
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (hker (d := d) s R)
  have e1 : ∫ _ : ℝ, (1 : ℝ) ∂UI = 1 := by
    simp [UI, measureReal_def]
  have h2 : ∫ q : ℝ × Pos d, (M * M) * (1 * hker (d := d) s R q.2) ∂(UI.prod volume) =
      M * M * ∫ y, hker (d := d) s R y := by
    rw [integral_const_mul, e, e1, one_mul]
  rw [entry_eq hs hsd hρ hρc x k l, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  rw [← h2]
  exact h1

end KineticRiesz.Impl.LaneI.X7gIC3Bnd
