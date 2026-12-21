module

public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# th:main approximation chain, X5c.4: the path-law part of eq:applimit

Source l.9366-9374, strengthened as REVIEW_PRD43 R43-4 requires: every bounded continuous `φ` on
`C([0, T], Phase d)`, not only Lipschitz `H`. If the flows converge uniformly in `(t, z)` and the densities
converge in `L¹`, then the path laws converge against every bounded continuous test function.
Route: `|∫ φ(p_j) μ_j - ∫ φ(p) f₀| ≤ ‖φ‖ ‖μ_j - f₀‖₁ + ∫ |φ(p_j) - φ(p)| f₀`; the second term goes to zero by
dominated convergence, since `p_j z → p z` in `C([0, T], Phase d)` for every `z`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

theorem continuous_charPathOf {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)) : Continuous (charPathOf h) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (h.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
      (fun p => ⟨p.2.2, mem_univ _⟩))

/-- Integral against `densMeas f` of a probability density. -/
theorem integral_densMeas {f : Phase d → ℝ} (hf : IsProbDensity f) (h : Phase d → ℝ) :
    ∫ z, h z ∂(densMeas f) = ∫ z, f z * h z := by
  unfold densMeas
  change ∫ z, h z ∂(volume.withDensity (ENNReal.ofReal ∘ f)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul, Function.comp_apply, ENNReal.toReal_ofReal (hf.1 z)]

/-- X5c.4: convergence of the path laws against bounded continuous test functions. -/
theorem x5c_pathlaw {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hc : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)) {f₀ : Phase d → ℝ}
    (hf₀ : IsProbDensity f₀) {μ : ℕ → Phase d → ℝ} (hμ : ∀ᶠ j in atTop, IsProbDensity (μ j))
    (hL1 : Tendsto (fun j => ∫ z, |f₀ z - μ j z|) atTop (𝓝 0))
    {Φj : ℕ → ℝ → Phase d → Phase d}
    (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ))
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ ε)
    (φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ) :
    Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (μ j)))
      atTop (𝓝 (∫ z, φ (charPathOf hc z) ∂(densMeas f₀))) := by
  -- pointwise convergence of the paths
  have hpath : ∀ z, Tendsto (fun j => charPathOf (hcj j) z) atTop (𝓝 (charPathOf hc z)) := by
    intro z
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hconv (ε / 2) (half_pos hε)] with j hj
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun t => ?_) (half_lt_self hε)
    rw [dist_comm, dist_eq_norm]
    exact hj t.1 t.2 z
  have hφc : Continuous φ := φ.continuous
  have hmj : ∀ j, AEStronglyMeasurable (fun z => φ (charPathOf (hcj j) z)) volume := fun j =>
    (hφc.comp (continuous_charPathOf (hcj j))).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun z => φ (charPathOf hc z)) volume :=
    (hφc.comp (continuous_charPathOf hc)).aestronglyMeasurable
  have hbd : ∀ p, |φ p| ≤ ‖φ‖ := fun p => by
    rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm p
  -- second term: dominated convergence against `f₀`
  have hdom : Tendsto (fun j => ∫ z, f₀ z * φ (charPathOf (hcj j) z)) atTop
      (𝓝 (∫ z, f₀ z * φ (charPathOf hc z))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖φ‖ * f₀ z)
      (fun j => hf₀.2.1.aestronglyMeasurable.mul (hmj j)) (hf₀.2.1.const_mul _)
      (fun j => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀.1 z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd _) (hf₀.1 z)
    · exact (hφc.tendsto _ |>.comp (hpath z)).const_mul _
  rw [integral_densMeas hf₀]
  refine tendsto_of_tendsto_of_dist hdom ?_
  -- first term: `‖φ‖ ‖f₀ - μ_j‖₁`
  have hlim : Tendsto (fun j => ‖φ‖ * ∫ z, |f₀ z - μ j z|) atTop (𝓝 0) := by
    simpa using hL1.const_mul ‖φ‖
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hμ] with j hj
  have hint : ∀ {F : Phase d → ℝ}, IsProbDensity F →
      Integrable (fun z => F z * φ (charPathOf (hcj j) z)) := fun {F} hF =>
    (hF.2.1.const_mul ‖φ‖).mono' (hF.2.1.aestronglyMeasurable.mul (hmj j))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF.1 z), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd _) (hF.1 z))
  rw [integral_densMeas hj, Real.dist_eq, ← integral_sub (hint hf₀) (hint hj)]
  calc |∫ z, (f₀ z * φ (charPathOf (hcj j) z) - μ j z * φ (charPathOf (hcj j) z))|
      ≤ ∫ z, |f₀ z * φ (charPathOf (hcj j) z) - μ j z * φ (charPathOf (hcj j) z)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, ‖φ‖ * |f₀ z - μ j z| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((hf₀.2.1.sub hj.2.1).abs.const_mul _) (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd _) (abs_nonneg _)
    _ = ‖φ‖ * ∫ z, |f₀ z - μ j z| := integral_const_mul _ _

end KineticRiesz.Impl.LaneE.X5c
