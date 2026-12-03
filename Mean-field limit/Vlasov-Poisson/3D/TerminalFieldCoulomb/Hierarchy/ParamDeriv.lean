import Mathlib

/-!
# Differentiation under the expectation, orders one and two (`hier_smooth_regularity`, item 3)

Source (the corresponding source passage): "[the density given the noise history] and its phase derivatives are bounded";
`G_N = E_W[G₀ ∘ Ψ_ω]` is an expectation of the transported densities.

* `measurable_clm_of_apply`: a family of continuous linear maps on a finite-dimensional space is
  measurable as soon as its evaluations are;
* `measurable_fderiv_param`, `measurable_fderiv_joint`: the `z`-derivative of a jointly measurable
  family of differentiable functions is measurable in `(ω, z)` (difference quotients along
  `1/(n+1)`);
* `hasFDerivAt_integral_param`: Leibniz rule with a uniform derivative bound;
* `expect_contDiff_two`: if `g ω` is `C²` with uniformly bounded `g, Dg, D²g` and `g` is jointly
  measurable, then `z ↦ ∫ g ω z dP` is `C²`, its first and second derivatives are the expectations of
  those of `g ω`, and they obey the same bounds.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory

variable {α : Type*} [MeasurableSpace α] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]

/-- A family of continuous linear maps on a finite-dimensional space is measurable as soon as
all its evaluations are. -/
theorem measurable_clm_of_apply [MeasurableSpace (X →L[ℝ] Y)] [BorelSpace (X →L[ℝ] Y)]
    {L : α → X →L[ℝ] Y} (h : ∀ v, Measurable fun a => L a v) : Measurable L := by
  classical
  set b := Module.finBasis ℝ X
  set Θ : (Fin (Module.finrank ℝ X) → Y) → (X →L[ℝ] Y) := fun v =>
    ∑ k, (LinearMap.toContinuousLinearMap (b.coord k)).smulRight (v k) with hΘ
  have hΘc : Continuous Θ := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ X Y)
      (LinearMap.toContinuousLinearMap (b.coord k))).continuous.comp (continuous_apply k)
  have hLe : ∀ a, L a = Θ (fun k => L a (b k)) := by
    intro a
    ext x
    simp only [hΘ, sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp
  have : L = fun a => Θ (fun k => L a (b k)) := funext hLe
  rw [this]
  exact hΘc.measurable.comp (measurable_pi_iff.2 fun k => h (b k))

/-- The `z`-derivative of a jointly measurable family of differentiable functions is a
measurable function of the parameter. -/
theorem measurable_fderiv_param [MeasurableSpace (X →L[ℝ] Y)] [BorelSpace (X →L[ℝ] Y)]
    [MeasurableSpace X] [BorelSpace X] {Φ : α → X → Y}
    (hΦ : Measurable fun p : α × X => Φ p.1 p.2) (hd : ∀ a z, DifferentiableAt ℝ (Φ a) z)
    (z : X) : Measurable fun a => fderiv ℝ (Φ a) z := by
  refine measurable_clm_of_apply fun v => ?_
  have hlim : ∀ a, Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)⁻¹ •
      (Φ a (z + ((n : ℝ) + 1)⁻¹ • v) - Φ a z)) atTop (𝓝 (fderiv ℝ (Φ a) z v)) := by
    intro a
    have h1 : HasDerivAt (fun t : ℝ => Φ a (z + t • v)) (fderiv ℝ (Φ a) z v) 0 := by
      have h2 : HasFDerivAt (Φ a) (fderiv ℝ (Φ a) z) (z + (0 : ℝ) • v) := by
        simpa using (hd a z).hasFDerivAt
      have h3 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      exact h2.comp_hasDerivAt (0 : ℝ) h3
    have h4 : Tendsto (fun t : ℝ => t⁻¹ • (Φ a (z + t • v) - Φ a z)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (Φ a) z v)) := by simpa using h1.tendsto_slope_zero
    have h5 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
        Eventually.of_forall fun n => by simp [Nat.cast_add_one_ne_zero]⟩
    exact h4.comp h5
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) a =>
    (((n : ℝ) + 1)⁻¹)⁻¹ • (Φ a (z + ((n : ℝ) + 1)⁻¹ • v) - Φ a z)) (fun n => ?_) ?_
  · have hdiff : Measurable fun a => Φ a (z + ((n : ℝ) + 1)⁻¹ • v) - Φ a z :=
      (hΦ.comp (measurable_id.prodMk measurable_const)).sub
        (hΦ.comp (measurable_id.prodMk measurable_const))
    exact hdiff.const_smul (((n : ℝ) + 1)⁻¹)⁻¹
  · exact tendsto_pi_nhds.2 hlim


/-- Joint measurability of `(a, z) ↦ fderiv (Φ a) z`. -/
theorem measurable_fderiv_joint [MeasurableSpace (X →L[ℝ] Y)] [BorelSpace (X →L[ℝ] Y)]
    [MeasurableSpace X] [BorelSpace X] {Φ : α → X → Y}
    (hΦ : Measurable fun p : α × X => Φ p.1 p.2) (hd : ∀ a z, DifferentiableAt ℝ (Φ a) z) :
    Measurable fun p : α × X => fderiv ℝ (Φ p.1) p.2 := by
  refine measurable_clm_of_apply fun v => ?_
  have hlim : ∀ p : α × X, Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)⁻¹ •
      (Φ p.1 (p.2 + ((n : ℝ) + 1)⁻¹ • v) - Φ p.1 p.2)) atTop (𝓝 (fderiv ℝ (Φ p.1) p.2 v)) := by
    rintro ⟨a, z⟩
    have h1 : HasDerivAt (fun t : ℝ => Φ a (z + t • v)) (fderiv ℝ (Φ a) z v) 0 := by
      have h2 : HasFDerivAt (Φ a) (fderiv ℝ (Φ a) z) (z + (0 : ℝ) • v) := by
        simpa using (hd a z).hasFDerivAt
      have h3 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      exact h2.comp_hasDerivAt (0 : ℝ) h3
    have h4 : Tendsto (fun t : ℝ => t⁻¹ • (Φ a (z + t • v) - Φ a z)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (Φ a) z v)) := by simpa using h1.tendsto_slope_zero
    have h5 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
        Eventually.of_forall fun n => by simp [Nat.cast_add_one_ne_zero]⟩
    exact h4.comp h5
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : α × X) =>
    (((n : ℝ) + 1)⁻¹)⁻¹ • (Φ p.1 (p.2 + ((n : ℝ) + 1)⁻¹ • v) - Φ p.1 p.2)) (fun n => ?_) ?_
  · have hdiff : Measurable fun p : α × X =>
        Φ p.1 (p.2 + ((n : ℝ) + 1)⁻¹ • v) - Φ p.1 p.2 :=
      (hΦ.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hΦ
    exact hdiff.const_smul (((n : ℝ) + 1)⁻¹)⁻¹
  · exact tendsto_pi_nhds.2 hlim


section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Leibniz rule with a uniform derivative bound. -/
theorem hasFDerivAt_integral_param {F : X → Ω → E} {F' : X → Ω → X →L[ℝ] E} {M : ℝ}
    (hmeas : ∀ z, AEStronglyMeasurable (F z) P) (hint : ∀ z, Integrable (F z) P)
    (hmeas' : ∀ z, AEStronglyMeasurable (F' z) P) (hbound : ∀ z ω, ‖F' z ω‖ ≤ M)
    (hdiff : ∀ z ω, HasFDerivAt (fun z => F z ω) (F' z ω) z) (z : X) :
    HasFDerivAt (fun z => ∫ ω, F z ω ∂P) (∫ ω, F' z ω ∂P) z :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := fun _ => M)
    Filter.univ_mem (Eventually.of_forall hmeas) (hint z) (hmeas' z)
    (Eventually.of_forall fun ω x _ => hbound x ω) (integrable_const M)
    (Eventually.of_forall fun ω x _ => hdiff x ω)



theorem norm_integral_le_of_bound {F : Ω → E} {M : ℝ} (h : ∀ ω, ‖F ω‖ ≤ M) :
    ‖∫ ω, F ω ∂P‖ ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := F) (C := M) (Eventually.of_forall h)
  simpa using this

/-- **Expectation of a `C²` random function** (differentiation under the expectation, orders one
and two): if `ω ↦ g ω` are `C²` in `z` with uniform bounds on `g`, `Dg`, `D²g`, and `g` is jointly
measurable, then `G(z) = ∫ g(ω, z) dP` is `C²`, its derivatives are the expectations of the
derivatives, and they obey the same bounds. -/
theorem expect_contDiff_two [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
    [MeasurableSpace (X →L[ℝ] (X →L[ℝ] ℝ))] [BorelSpace (X →L[ℝ] (X →L[ℝ] ℝ))]
    {g : Ω → X → ℝ} (hm : Measurable fun p : Ω × X => g p.1 p.2)
    (hC : ∀ ω, ContDiff ℝ 2 (g ω)) {M₀ M₁ M₂ : ℝ} (h0 : ∀ ω z, ‖g ω z‖ ≤ M₀)
    (h1 : ∀ ω z, ‖fderiv ℝ (g ω) z‖ ≤ M₁) (h2 : ∀ ω z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≤ M₂) :
    ContDiff ℝ 2 (fun z => ∫ ω, g ω z ∂P) ∧
      (∀ z, fderiv ℝ (fun z => ∫ ω, g ω z ∂P) z = ∫ ω, fderiv ℝ (g ω) z ∂P) ∧
      (∀ z, fderiv ℝ (fderiv ℝ (fun z => ∫ ω, g ω z ∂P)) z =
        ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P) ∧
      (∀ z, ‖fderiv ℝ (fun z => ∫ ω, g ω z ∂P) z‖ ≤ M₁) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => ∫ ω, g ω z ∂P)) z‖ ≤ M₂) := by
  have hd1 : ∀ ω z, DifferentiableAt ℝ (g ω) z := fun ω z =>
    ((hC ω).differentiable (by norm_num)) z
  have hC1 : ∀ ω, ContDiff ℝ 1 (fderiv ℝ (g ω)) := fun ω =>
    (hC ω).fderiv_right (m := 1) (by norm_num)
  have hd2 : ∀ ω z, DifferentiableAt ℝ (fderiv ℝ (g ω)) z := fun ω z =>
    ((hC1 ω).differentiable (by norm_num)) z
  have m0 : ∀ z, Measurable fun ω => g ω z := fun z => hm.comp (measurable_id.prodMk measurable_const)
  have mj1 : Measurable fun p : Ω × X => fderiv ℝ (g p.1) p.2 := measurable_fderiv_joint hm hd1
  have m1 : ∀ z, Measurable fun ω => fderiv ℝ (g ω) z := fun z =>
    mj1.comp (measurable_id.prodMk measurable_const)
  have mj2 : Measurable fun p : Ω × X => fderiv ℝ (fderiv ℝ (g p.1)) p.2 :=
    measurable_fderiv_joint (Φ := fun ω => fderiv ℝ (g ω)) mj1 hd2
  have m2 : ∀ z, Measurable fun ω => fderiv ℝ (fderiv ℝ (g ω)) z := fun z =>
    mj2.comp (measurable_id.prodMk measurable_const)
  have i0 : ∀ z, Integrable (fun ω => g ω z) P := fun z =>
    Integrable.of_bound (m0 z).aestronglyMeasurable M₀ (Eventually.of_forall (h0 · z))
  have i1 : ∀ z, Integrable (fun ω => fderiv ℝ (g ω) z) P := fun z =>
    Integrable.of_bound (m1 z).aestronglyMeasurable M₁ (Eventually.of_forall (h1 · z))
  have D1 : ∀ z, HasFDerivAt (fun z => ∫ ω, g ω z ∂P) (∫ ω, fderiv ℝ (g ω) z ∂P) z := fun z =>
    hasFDerivAt_integral_param (fun z => (m0 z).aestronglyMeasurable) i0
      (fun z => (m1 z).aestronglyMeasurable) (fun z ω => h1 ω z)
      (fun z ω => (hd1 ω z).hasFDerivAt) z
  have D2 : ∀ z, HasFDerivAt (fun z => ∫ ω, fderiv ℝ (g ω) z ∂P)
      (∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P) z := fun z =>
    hasFDerivAt_integral_param (fun z => (m1 z).aestronglyMeasurable) i1
      (fun z => (m2 z).aestronglyMeasurable) (fun z ω => h2 ω z)
      (fun z ω => (hd2 ω z).hasFDerivAt) z
  have f1 : fderiv ℝ (fun z => ∫ ω, g ω z ∂P) = fun z => ∫ ω, fderiv ℝ (g ω) z ∂P :=
    funext fun z => (D1 z).fderiv
  have f2 : ∀ z, fderiv ℝ (fderiv ℝ (fun z => ∫ ω, g ω z ∂P)) z =
      ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P := fun z => by rw [f1]; exact (D2 z).fderiv
  have cont2 : Continuous fun z => ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P := by
    refine continuous_of_dominated (bound := fun _ => M₂) (fun z => (m2 z).aestronglyMeasurable)
      (fun z => Eventually.of_forall fun ω => h2 ω z) (integrable_const M₂)
      (Eventually.of_forall fun ω => ?_)
    exact ((hC1 ω).continuous_fderiv (by norm_num))
  refine ⟨?_, fun z => by rw [f1], f2, fun z => ?_, fun z => ?_⟩
  · refine (contDiff_succ_iff_fderiv (n := 1)).2 ⟨fun z => (D1 z).differentiableAt, by simp, ?_⟩
    rw [f1]
    refine contDiff_one_iff_fderiv.2 ⟨fun z => (D2 z).differentiableAt, ?_⟩
    have : fderiv ℝ (fun z => ∫ ω, fderiv ℝ (g ω) z ∂P) =
        fun z => ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P := funext fun z => (D2 z).fderiv
    rw [this]; exact cont2
  · rw [f1]; exact norm_integral_le_of_bound (h1 · z)
  · rw [f2]; exact norm_integral_le_of_bound (h2 · z)

end Expectation

end TerminalFieldCoulomb.Hierarchy
