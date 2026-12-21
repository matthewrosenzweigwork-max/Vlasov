module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.Volterra
public import KineticRiesz.Impl.Holtsmark.VolterraCar
public import KineticRiesz.Impl.Holtsmark.FlowGronwall
public import KineticRiesz.Impl.Holtsmark.FlowDiffM
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/LinearVolterra.lean, source sha256 0cd73f4dc8f93b48e4280e913e3b8cc5c6184563d02925bfd836712892452606.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: linear Volterra equations with bounded measurable coefficients

`Ψ t = a₀ + ∫₀ᵗ (S s + A s (Ψ s)) ds` in a finite-dimensional space `F`, with `A` a measurable
bounded family of operators and `S` measurable and bounded.  Existence of a (globally
continuous) solution and a Gronwall bound.  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

/-- Measurable evaluation of a measurable family of operators. -/
lemma measurable_clm_apply_gen {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {A : α → F →L[ℝ] G} {ψ : α → F} (hA : Measurable A) (hψ : Measurable ψ) :
    Measurable (fun s => A s (ψ s)) :=
  (continuous_fst.clm_apply continuous_snd : Continuous fun p : (F →L[ℝ] G) × F => p.1 p.2).measurable.comp
    (hA.prodMk hψ)

/-- Existence of a continuous solution of a linear Volterra equation with bounded measurable
coefficients. -/
theorem exists_linear_volterra {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {A : ℝ → F →L[ℝ] F} {S : ℝ → F} {L K T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (a0 : F)
    (hAm : Measurable A) (hAb : ∀ s, ‖A s‖ ≤ L) (hSm : Measurable S) (hSb : ∀ s, ‖S s‖ ≤ K) :
    ∃ Ψ : ℝ → F, Continuous Ψ ∧
      ∀ t ∈ Icc (0 : ℝ) T, Ψ t = a0 + ∫ s in (0 : ℝ)..t, (S s + A s (Ψ s)) := by
  let G : ℝ → F → F := fun s y => S s + A s y
  have hG : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖ := by
    intro s y y'
    simp only [G, add_sub_add_left_eq_sub, ← map_sub]
    exact (A s).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hAb s) (norm_nonneg _))
  have hGi : PathInt G := by
    intro y hy a b
    refine intervalIntegrable_of_meas_le (φ := fun s => K + L * ‖y s‖) ?_ (by fun_prop)
      (fun s => ?_) a b
    · exact hSm.add (measurable_clm_apply_gen hAm hy.measurable)
    · exact (norm_add_le _ _).trans (add_le_add (hSb s)
        (((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAb s) (norm_nonneg _))))
  obtain ⟨Ψ0, -, hΨc, hΨe⟩ := exists_volterra_solution_car (G := G) (a := fun _ => a0) (L := L)
    (T := T) hL hT continuousOn_const hGi hG
  refine ⟨fun t => Ψ0 (max 0 (min t T)), hΨc.comp_continuous (by fun_prop) (clamp_mem hT),
    fun t ht => ?_⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  simp only [clamp_eq ht]
  rw [hΨe t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  simp only [G, clamp_eq (hsub hs)]

/-- Gronwall bound for a solution of a linear Volterra equation:
if `Ψ t = a₀ + ∫₀ᵗ f` with `‖f s‖ ≤ σ s + L ‖Ψ s‖` then `‖Ψ t‖ ≤ (‖a₀‖ + ∫₀ᵀ σ) exp (L t)`. -/
theorem linear_volterra_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f Ψ : ℝ → F} {σ : ℝ → ℝ} {L T : ℝ} {a0 : F} (hL : 0 ≤ L)
    (hΨ : Continuous Ψ) (hσ : ∀ a b : ℝ, IntervalIntegrable σ volume a b) (hσ0 : ∀ s, 0 ≤ σ s)
    (hf : ∀ s ∈ Icc (0 : ℝ) T, ‖f s‖ ≤ σ s + L * ‖Ψ s‖)
    (he : ∀ t ∈ Icc (0 : ℝ) T, Ψ t = a0 + ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖Ψ t‖ ≤ (‖a0‖ + ∫ s in (0 : ℝ)..T, σ s) * Real.exp (L * t) := by
  refine gronwall_integral (A := ‖a0‖ + ∫ s in (0 : ℝ)..T, σ s) hL hΨ.norm.continuousOn
    (fun t ht => ?_)
  have hφi : IntervalIntegrable (fun s => ‖Ψ s‖) volume 0 t := hΨ.norm.intervalIntegrable _ _
  have hσi : ∀ r : ℝ, IntervalIntegrable σ volume 0 r := fun r => hσ _ _
  have hb : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ s in (0 : ℝ)..t, (σ s + L * ‖Ψ s‖) :=
    intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun s hs => hf s ⟨hs.1.le, hs.2.trans ht.2⟩)
      ((hσi t).add (hφi.const_mul L))
  rw [intervalIntegral.integral_add (hσi t) (hφi.const_mul L),
    intervalIntegral.integral_const_mul] at hb
  have hmono : ∫ s in (0 : ℝ)..t, σ s ≤ ∫ s in (0 : ℝ)..T, σ s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall hσ0) (hσi T)
  calc ‖Ψ t‖ ≤ ‖a0‖ + ‖∫ s in (0 : ℝ)..t, f s‖ := by rw [he t ht]; exact norm_add_le _ _
    _ ≤ _ := by linarith

/-- The integrand of a linear Volterra equation along a continuous path is interval integrable. -/
lemma linear_integrand_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {A : ℝ → F →L[ℝ] F} {S : ℝ → F} {L K : ℝ}
    (hAm : Measurable A) (hAb : ∀ s, ‖A s‖ ≤ L) (hSm : Measurable S) (hSb : ∀ s, ‖S s‖ ≤ K)
    {Ψ : ℝ → F} (hΨ : Continuous Ψ) (a b : ℝ) :
    IntervalIntegrable (fun s => S s + A s (Ψ s)) volume a b := by
  refine intervalIntegrable_of_meas_le (φ := fun s => K + L * ‖Ψ s‖) ?_ (by fun_prop)
    (fun s => ?_) a b
  · exact hSm.add (measurable_clm_apply_gen hAm hΨ.measurable)
  · exact (norm_add_le _ _).trans (add_le_add (hSb s)
      (((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAb s) (norm_nonneg _))))

/-- Uniqueness for the homogeneous linear Volterra equation. -/
lemma linear_volterra_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {A : ℝ → F →L[ℝ] F} {L T : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hAm : Measurable A) (hAb : ∀ s, ‖A s‖ ≤ L) {X : ℝ → F} (hX : Continuous X)
    (he : ∀ t ∈ Icc (0 : ℝ) T, X t = ∫ s in (0 : ℝ)..t, A s (X s)) :
    ∀ t ∈ Icc (0 : ℝ) T, X t = 0 := by
  have hG : PathInt (fun s (y : F) => A s y) := by
    intro y hy a b
    have := linear_integrand_integrable (S := fun _ => (0 : F)) (K := 0) hAm hAb
      measurable_const (fun _ => by simp) hy a b
    simpa using this
  have hlip : ∀ s (y y' : F), ‖A s y - A s y'‖ ≤ L * ‖y - y'‖ := by
    intro s y y'
    rw [← map_sub]
    exact ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAb s) (norm_nonneg _))
  exact volterra_unique_car (a := fun _ => (0 : F)) hL hT hG hlip (y := X) (y' := fun _ => 0) hX.continuousOn
    continuousOn_const (fun t ht => by simpa using he t ht) (fun t ht => by simp)

/-- Linear dependence of solutions on the source: if `S₃ = a S₁ + b S₂` pointwise, the solutions
(with `a₀ = 0`) satisfy the same relation. -/
lemma linear_volterra_comb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {A : ℝ → F →L[ℝ] F} {L T K1 K2 K3 : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hAm : Measurable A) (hAb : ∀ s, ‖A s‖ ≤ L)
    {S1 S2 S3 X1 X2 X3 : ℝ → F} {a b : ℝ}
    (hS1 : Measurable S1) (hS2 : Measurable S2) (hS3 : Measurable S3)
    (hb1 : ∀ s, ‖S1 s‖ ≤ K1) (hb2 : ∀ s, ‖S2 s‖ ≤ K2) (hb3 : ∀ s, ‖S3 s‖ ≤ K3)
    (hX1 : Continuous X1) (hX2 : Continuous X2) (hX3 : Continuous X3)
    (he1 : ∀ t ∈ Icc (0 : ℝ) T, X1 t = 0 + ∫ s in (0 : ℝ)..t, (S1 s + A s (X1 s)))
    (he2 : ∀ t ∈ Icc (0 : ℝ) T, X2 t = 0 + ∫ s in (0 : ℝ)..t, (S2 s + A s (X2 s)))
    (he3 : ∀ t ∈ Icc (0 : ℝ) T, X3 t = 0 + ∫ s in (0 : ℝ)..t, (S3 s + A s (X3 s)))
    (hcomb : ∀ s, S3 s = a • S1 s + b • S2 s) :
    ∀ t ∈ Icc (0 : ℝ) T, X3 t = a • X1 t + b • X2 t := by
  have hX : Continuous (fun s => X3 s - (a • X1 s + b • X2 s)) :=
    hX3.sub ((hX1.const_smul a).add (hX2.const_smul b))
  have := linear_volterra_zero hT hL hAm hAb hX (fun t ht => by
    have i1 := linear_integrand_integrable hAm hAb hS1 hb1 hX1 0 t
    have i2 := linear_integrand_integrable hAm hAb hS2 hb2 hX2 0 t
    have i3 := linear_integrand_integrable hAm hAb hS3 hb3 hX3 0 t
    have i1' : IntervalIntegrable (fun s => a • (S1 s + A s (X1 s))) volume 0 t := i1.smul a
    have i2' : IntervalIntegrable (fun s => b • (S2 s + A s (X2 s))) volume 0 t := i2.smul b
    rw [he1 t ht, he2 t ht, he3 t ht, zero_add, zero_add, zero_add]
    have key : (∫ s in (0 : ℝ)..t, (S3 s + A s (X3 s))) -
        (a • (∫ s in (0 : ℝ)..t, (S1 s + A s (X1 s))) + b • (∫ s in (0 : ℝ)..t, (S2 s + A s (X2 s)))) =
        ∫ s in (0 : ℝ)..t, ((S3 s + A s (X3 s)) -
          (a • (S1 s + A s (X1 s)) + b • (S2 s + A s (X2 s)))) := by
      rw [intervalIntegral.integral_sub i3 (i1'.add i2'), intervalIntegral.integral_add i1' i2',
        intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    rw [key]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hcomb s, map_sub, map_add, map_smul]
    module)
  intro t ht
  exact sub_eq_zero.1 (this t ht)

end KineticRiesz.Impl.Holtsmark
