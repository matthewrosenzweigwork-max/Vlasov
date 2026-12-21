module

public import KineticRiesz.Impl.LaneE.X5aU
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# th:main approximation chain, X5a.5 (source l.9191-9195)

`1_{|z| ≤ j}(h_j − 3/j)_+ ≤ u_j ≤ f₀` and `h_j ↑ g` give `u_j → g` pointwise. Hence
`∫ (1+|v|²)(f₀ − u_j) → 0` by dominated convergence, with dominating function `(1+|v|²) f₀`.
The index is shifted: `u_n = uApprox g (n+1)`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5a

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem tendsto_infConv_succ {g : Phase d → ℝ} (hg : ∀ z, 0 ≤ g z) (hlsc : LowerSemicontinuous g)
    {S : ℝ} (hS : ∀ z, g z ≤ S) (z : Phase d) :
    Tendsto (fun n : ℕ => infConv g ((n : ℝ) + 1) z) atTop (𝓝 (g z)) := by
  have := (tendsto_infConv hg hlsc hS z).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun n => ?_
  simp [Function.comp]

/-- `u_n → g` pointwise. -/
theorem tendsto_uApprox {g : Phase d → ℝ} (hg : ∀ z, 0 ≤ g z) (hlsc : LowerSemicontinuous g)
    {S : ℝ} (hS : ∀ z, g z ≤ S) (z : Phase d) :
    Tendsto (fun n : ℕ => uApprox g ((n : ℝ) + 1) z) atTop (𝓝 (g z)) := by
  have h3 : Tendsto (fun n : ℕ => 3 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hlow : Tendsto (fun n : ℕ => infConv g ((n : ℝ) + 1) z - 3 / ((n : ℝ) + 1)) atTop
      (𝓝 (g z)) := by
    simpa using (tendsto_infConv_succ hg hlsc hS z).sub h3
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => uApprox_le hg (by positivity) z)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_uApprox hg (by positivity) ?_
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- X5a.5. Moment convergence `∫ (1+|v|²)(f₀ − u_n) → 0`, for any representative `g` of `f₀` as in
X5a.1, with `f₀` and `|v|² f₀` integrable. -/
theorem tendsto_moment {f₀ g : Phase d → ℝ} (hf₀ : Integrable f₀)
    (hf₀2 : Integrable fun z : Phase d => ‖z.2‖ ^ 2 * f₀ z) (hg : ∀ z, 0 ≤ g z)
    (hlsc : LowerSemicontinuous g) {S : ℝ} (hS : ∀ z, g z ≤ S) (hgf : g =ᵐ[volume] f₀) :
    Tendsto (fun n : ℕ => ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - uApprox g ((n : ℝ) + 1) z)) atTop
      (𝓝 0) := by
  have hc : ∀ n : ℕ, Continuous (uApprox g ((n : ℝ) + 1)) := fun n =>
    (contDiff_uApprox hg (by positivity)).continuous
  have hw : Continuous fun z : Phase d => 1 + ‖z.2‖ ^ 2 := by fun_prop
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun (n : ℕ) (z : Phase d) => (1 + ‖z.2‖ ^ 2) * (f₀ z - uApprox g ((n : ℝ) + 1) z))
    (f := fun _ => (0 : ℝ)) (fun z => (1 + ‖z.2‖ ^ 2) * f₀ z)
    (fun n => hw.aestronglyMeasurable.mul (hf₀.1.sub (hc n).aestronglyMeasurable))
    ((hf₀.add hf₀2).congr (Eventually.of_forall fun z => by
      simp only [Pi.add_apply]; ring))
    (fun n => by
      filter_upwards [hgf] with z hz
      have h0 := uApprox_nonneg (g := g) (j := (n : ℝ) + 1) (by positivity) z
      have h1 := uApprox_le hg (j := (n : ℝ) + 1) (by positivity) z
      rw [hz] at h1
      have hw0 : 0 ≤ 1 + ‖z.2‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (by linarith))]
      exact mul_le_mul_of_nonneg_left (by linarith) hw0)
    (by
      filter_upwards [hgf] with z hz
      have := ((tendsto_uApprox hg hlsc hS z).const_sub (f₀ z)).const_mul (1 + ‖z.2‖ ^ 2)
      rwa [hz, sub_self, mul_zero] at this)
  simpa using hlim

end KineticRiesz.Impl.LaneE.X5a
