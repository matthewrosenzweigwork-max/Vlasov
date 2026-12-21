module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# lem:local, node L5 (ε → 0), part F: an interpolation inequality for derivatives (lane F)

Source: proof of lem:local, l.9776-9785 (convergence "with all phase derivatives").

* `norm_le_interp`: if `u` has derivative `u'`, `‖u‖ ≤ S` on `closedBall z h` and `u'` is
  `M`-Lipschitz from `z` there, then `‖u' z‖ ≤ 2 S / h + M h`.
* `norm_iteratedFDeriv_succ_le_interp`: the same for iterated derivatives of a `C^∞` map:
  `‖D^{j+1} g z‖ ≤ 2 S / h + M h` when `‖D^j g‖ ≤ S` and `‖D^{j+2} g‖ ≤ M` on `closedBall z h`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Interpolation: a derivative is controlled by the function and the modulus of the derivative. -/
theorem norm_le_interp {u : E → F} {u' : E → E →L[ℝ] F} {z : E} {h M S : ℝ} (hh : 0 < h)
    (hM0 : 0 ≤ M) (hu : ∀ x ∈ closedBall z h, HasFDerivAt u (u' x) x)
    (hlip : ∀ x ∈ closedBall z h, ‖u' x - u' z‖ ≤ M * ‖x - z‖)
    (hS : ∀ x ∈ closedBall z h, ‖u x‖ ≤ S) : ‖u' z‖ ≤ 2 * S / h + M * h := by
  have hz : z ∈ closedBall z h := mem_closedBall_self hh.le
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS z hz)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = h / ‖v‖ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos hh hv0
  have hw : ‖c • v‖ = h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc]
    field_simp
  have hzw : z + c • v ∈ closedBall z h := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw]
  have hφ := (convex_closedBall z h).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => u x - u' z x) (f' := fun x => u' x - u' z)
    (fun x hx => ((hu x hx).sub (u' z).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => (hlip x hx).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact mem_closedBall.1 hx) hM0)) hz hzw
  simp only [add_sub_cancel_left, hw] at hφ
  have key : u' z (c • v) =
      (u (z + c • v) - u z) - ((u (z + c • v) - u' z (z + c • v)) - (u z - u' z z)) := by
    rw [map_add]
    abel
  have h1 : ‖u' z (c • v)‖ ≤ 2 * S + M * h * h := by
    rw [key]
    calc _ ≤ ‖u (z + c • v) - u z‖ + ‖(u (z + c • v) - u' z (z + c • v)) - (u z - u' z z)‖ :=
          norm_sub_le _ _
      _ ≤ (‖u (z + c • v)‖ + ‖u z‖) + M * h * h := add_le_add (norm_sub_le _ _) hφ
      _ ≤ (S + S) + M * h * h := by gcongr; exacts [hS _ hzw, hS _ hz]
      _ = 2 * S + M * h * h := by ring
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc0] at h1
  have h2 : ‖u' z v‖ ≤ (2 * S + M * h * h) / c := by
    rw [le_div_iff₀ hc0, mul_comm]; exact h1
  calc ‖u' z v‖ ≤ (2 * S + M * h * h) / c := h2
    _ = (2 * S / h + M * h) * ‖v‖ := by rw [hc]; field_simp

/-- Interpolation for iterated derivatives. -/
theorem norm_iteratedFDeriv_succ_le_interp {g : E → F}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (j : ℕ) {z : E} {h M S : ℝ} (hh : 0 < h)
    (hM0 : 0 ≤ M) (hS : ∀ x ∈ closedBall z h, ‖iteratedFDeriv ℝ j g x‖ ≤ S)
    (hM : ∀ x ∈ closedBall z h, ‖iteratedFDeriv ℝ (j + 2) g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ (j + 1) g z‖ ≤ 2 * S / h + M * h := by
  have hdj : ∀ i : ℕ, Differentiable ℝ (iteratedFDeriv ℝ i g) := fun i =>
    hg.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_coe.2 (ENat.natCast_lt_top i))
  have hrep : ∀ y, fderiv ℝ (iteratedFDeriv ℝ j g) y =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
        (iteratedFDeriv ℝ (j + 1) g y) := fun y => by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [← norm_fderiv_iteratedFDeriv]
  refine norm_le_interp hh hM0 (fun x _ => (hdj j x).hasFDerivAt) (fun x hx => ?_) hS
  rw [hrep, hrep, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  exact (convex_closedBall z h).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hdj (j + 1) y) (fun y hy => by rw [norm_fderiv_iteratedFDeriv]; exact hM y hy)
    (mem_closedBall_self hh.le) hx

end KineticRiesz.Impl.LaneD.LocalLimit
