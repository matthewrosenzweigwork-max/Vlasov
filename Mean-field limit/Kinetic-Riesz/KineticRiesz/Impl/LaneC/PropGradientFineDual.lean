module

public import KineticRiesz.Impl.LaneC.PropGradientFineJac
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# prop:gradient G7c part 1 (generic, author E, reviewer C): calm ⇒ derivative bound, and the vector dual estimate

* `norm_fderiv_le_of_calm` (PRD-69 D3, review C condition C3/A2): if `F` is upper-Lipschitz at `y₀` with constant `c + ε` for
  every `ε > 0`, then `‖fderiv F y₀‖ ≤ c` (at differentiability points by `HasFDerivAt.le_of_lip'`; elsewhere `fderiv = 0`).
* `exists_eps_dual_inner`: the dual L¹ estimate of G7-L (L3) for a vector density `p : E → F` paired with a bounded field
  `Ψ : E → F`: `|∫ ⟪p, Ψ∘φ⟫ - ∫ ⟪p, Ψ⟫| ≤ M ∫ ‖p - J • p∘φ‖`, `φ = id + e`, `J = |det Dφ|` a.e.
* `ae_norm_sub_jac_smul_le`: `‖p - J • p∘φ‖ ≤ ‖p - p∘φ‖ + n 2ⁿ ‖De‖ ‖p∘φ‖` a.e.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory MeasureTheory.Measure Set Metric Module Filter Topology
open scoped NNReal ENNReal InnerProductSpace

section Calm

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Calm ⇒ derivative bound** (everywhere: `fderiv = 0` off the differentiability set). -/
theorem norm_fderiv_le_of_calm {F : V → G} {y₀ : V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, ‖F y - F y₀‖ ≤ (c + ε) * ‖y - y₀‖) :
    ‖fderiv ℝ F y₀‖ ≤ c := by
  by_cases hd : DifferentiableAt ℝ F y₀
  · exact le_of_forall_pos_le_add fun ε hε =>
      hd.hasFDerivAt.le_of_lip' (by positivity) (h ε hε)
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact hc

end Calm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Vector version of `ae_abs_sub_jac_mul_le`. -/
theorem ae_norm_sub_jac_smul_le {e : E → E} {ε : ℝ≥0} (he : LipschitzWith ε e) (hε : ε < 1) (p : E → F) :
    ∀ᵐ y ∂μ, ‖p y - |(fderiv ℝ (fun x => x + e x) y).det| • p (y + e y)‖ ≤
      ‖p y - p (y + e y)‖ + jacConst E * ‖fderiv ℝ e y‖ * ‖p (y + e y)‖ := by
  filter_upwards [ae_abs_jac_sub_one_le μ he hε] with y hy
  set J := |(fderiv ℝ (fun x => x + e x) y).det|
  have h : p y - J • p (y + e y) = (p y - p (y + e y)) + (1 - J) • p (y + e y) := by
    rw [sub_smul, one_smul]; abel
  rw [h]
  calc ‖(p y - p (y + e y)) + (1 - J) • p (y + e y)‖
      ≤ ‖p y - p (y + e y)‖ + ‖(1 - J) • p (y + e y)‖ := norm_add_le _ _
    _ = ‖p y - p (y + e y)‖ + |J - 1| * ‖p (y + e y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm 1 J]
    _ ≤ ‖p y - p (y + e y)‖ + jacConst E * ‖fderiv ℝ e y‖ * ‖p (y + e y)‖ := by
        gcongr; exact hy.1

omit [InnerProductSpace ℝ F] in
/-- `p ∘ φ` is integrable for vector-valued integrable `p`. -/
theorem exists_eps_integrable_comp_vec :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : E → E) (ε : ℝ≥0), LipschitzWith ε e → ε ≤ ε₀ →
      ∀ p : E → F, Integrable p μ → Integrable (fun y => p (y + e y)) μ := by
  obtain ⟨ε₀, h0, h1, h⟩ := exists_eps_preimage μ (E := E)
  refine ⟨ε₀, h0, h1, fun e ε he hε p hp => ?_⟩
  have hφ : Measurable (fun x => x + e x) := (continuous_id.add he.continuous).measurable
  have hmap : Measure.map (fun x => x + e x) μ ≤ (2 : ℝ≥0∞) • μ := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply hφ hA, Measure.smul_apply, smul_eq_mul]
    exact (h e ε he hε A).1
  have hpm : Integrable p (Measure.map (fun x => x + e x) μ) :=
    (hp.smul_measure (by simp)).mono_measure hmap
  exact (integrable_map_measure hpm.aestronglyMeasurable hφ.aemeasurable).1 hpm

/-- **Vector dual L¹ estimate**: `|∫ ⟪p, Ψ∘φ⟫ - ∫ ⟪p, Ψ⟫| ≤ M ∫ ‖p - J • p∘φ‖`. -/
theorem exists_eps_dual_inner :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : E → E) (ε : ℝ≥0), LipschitzWith ε e → ε ≤ ε₀ →
      ∀ (p Ψ : E → F) (M : ℝ), Integrable p μ → StronglyMeasurable Ψ → (∀ x, ‖Ψ x‖ ≤ M) →
        Integrable (fun y => p y - |(fderiv ℝ (fun x => x + e x) y).det| • p (y + e y)) μ ∧
        |∫ y, ⟪p y, Ψ (y + e y)⟫_ℝ ∂μ - ∫ x, ⟪p x, Ψ x⟫_ℝ ∂μ| ≤
          M * ∫ y, ‖p y - |(fderiv ℝ (fun x => x + e x) y).det| • p (y + e y)‖ ∂μ := by
  obtain ⟨ε₁, h01, h11, hcov⟩ := exists_eps_cov μ (E := E)
  obtain ⟨ε₂, h02, h12, hint⟩ := exists_eps_integrable_comp_vec μ (E := E) (F := F)
  refine ⟨min ε₁ ε₂, lt_min h01 h02, (min_le_left _ _).trans_lt h11,
    fun e ε he hε p Ψ M hp hΨ hM => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := hε.trans (min_le_right _ _)
  have hlt : ε < 1 := hε1.trans_lt h11
  set φ : E → E := fun x => x + e x with hφdef
  have hφc : Continuous φ := continuous_id.add he.continuous
  set J : E → ℝ := fun y => |(fderiv ℝ φ y).det| with hJdef
  have hJm : Measurable J :=
    continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ φ))
  have hJb : ∀ᵐ y ∂μ, ‖J y‖ ≤ 1 + jacConst E := by
    filter_upwards [ae_abs_jac_sub_one_le μ he hlt] with y hy
    have hc := jacConst_nonneg (E := E)
    have hJ1 : J y - 1 ≤ jacConst E * ‖fderiv ℝ e y‖ := (abs_le.1 hy.1).2
    have hJ0 : 0 ≤ J y := abs_nonneg _
    have hle1 : ‖fderiv ℝ e y‖ ≤ 1 := hy.2.trans (by exact_mod_cast hlt.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hJ0]
    nlinarith [norm_nonneg (fderiv ℝ e y)]
  have hΨφ : StronglyMeasurable (fun y => Ψ (φ y)) := hΨ.comp_measurable hφc.measurable
  have hpφ : Integrable (fun y => p (φ y)) μ := hint e ε he hε2 p hp
  have hJp : Integrable (fun y => J y • p (φ y)) μ := hpφ.bdd_smul (1 + jacConst E) hJm.aestronglyMeasurable hJb
  have hD : Integrable (fun y => p y - J y • p (φ y)) μ := hp.sub hJp
  refine ⟨hD, ?_⟩
  have hinner : ∀ {q : E → F} (Ψ' : E → F), Integrable q μ → StronglyMeasurable Ψ' →
      (∀ x, ‖Ψ' x‖ ≤ M) → Integrable (fun y => ⟪q y, Ψ' y⟫_ℝ) μ := by
    intro q Ψ' hq hΨ' hM'
    refine (hq.norm.mul_const M).mono' (hq.aestronglyMeasurable.inner hΨ'.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM' y) (norm_nonneg _))
  have h1 : Integrable (fun y => ⟪p y, Ψ (φ y)⟫_ℝ) μ := hinner _ hp hΨφ fun y => hM _
  have h2 : Integrable (fun y => ⟪J y • p (φ y), Ψ (φ y)⟫_ℝ) μ := hinner _ hJp hΨφ fun y => hM _
  have hc : ∫ x, ⟪p x, Ψ x⟫_ℝ ∂μ = ∫ y, ⟪J y • p (φ y), Ψ (φ y)⟫_ℝ ∂μ := by
    rw [hcov e ε he hε1 (fun x => ⟪p x, Ψ x⟫_ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hJdef, hφdef, real_inner_smul_left]
  have hdiff : ∫ y, ⟪p y, Ψ (φ y)⟫_ℝ ∂μ - ∫ x, ⟪p x, Ψ x⟫_ℝ ∂μ =
      ∫ y, ⟪p y - J y • p (φ y), Ψ (φ y)⟫_ℝ ∂μ := by
    rw [hc, ← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [inner_sub_left]
  change |∫ y, ⟪p y, Ψ (φ y)⟫_ℝ ∂μ - ∫ x, ⟪p x, Ψ x⟫_ℝ ∂μ| ≤ M * ∫ y, ‖p y - J y • p (φ y)‖ ∂μ
  rw [hdiff, ← integral_const_mul]
  calc |∫ y, ⟪p y - J y • p (φ y), Ψ (φ y)⟫_ℝ ∂μ|
      ≤ ∫ y, |⟪p y - J y • p (φ y), Ψ (φ y)⟫_ℝ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * ‖p y - J y • p (φ y)‖ ∂μ := by
        refine integral_mono (hinner _ hD hΨφ fun y => hM _).abs (hD.norm.const_mul M) fun y => ?_
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

end KineticRiesz.Impl.LaneC.PropGradientAux
