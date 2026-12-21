module

public import KineticRiesz.LaneG.FailureSmooth
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import KineticRiesz.Impl.LaneF.RestoreBasic

/-!
# th:failure, node F16c: the smoothing operator converges in `L¹(f^{⊗N})` (`sec:smoothing`)

Consumer: F16d / the provider. On relative densities `u` against `P = f^{⊗N}` the smoothing acts as
`S u (Z) = ∑_J (∫ u ∏ ψ_{J i}(Z'_i) dP) ∏_i a_{J i} ψ_{J i}(Z_i)`. It is an `L¹(P)` contraction, it
moves a uniformly continuous `u` by at most its oscillation on `2ε`-boxes, hence `S u → u` in `L¹(P)`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The smoothing operator on relative densities. -/
@[expose] def smOp {N : ℕ} (f : Phase d → ℝ) (ψ : ι → Phase d → ℝ) (P : Measure (Config d N))
    (u : Config d N → ℝ) (Z : Config d N) : ℝ :=
  ∑ J : Fin N → ι, (∫ Z', u Z' * ∏ i, ψ (J i) (Z' i) ∂P) *
    ∏ i, (smCoef f ψ (J i) * ψ (J i) (Z i))

section Ops

variable {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}

omit [Fintype ι] in
theorem measurable_prod_psi [Fintype ι] (hψm : ∀ j, Measurable (ψ j)) (J : Fin N → ι) (a : ι → ℝ) :
    Measurable fun Z : Config d N => ∏ i, (a (J i) * ψ (J i) (Z i)) :=
  Finset.measurable_prod _ fun i _ => measurable_const.mul ((hψm (J i)).comp (measurable_pi_apply i))

omit [Fintype ι] in
theorem abs_prod_psi_le [Fintype ι] (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (J : Fin N → ι) (Z : Config d N) : |∏ i, ψ (J i) (Z i)| ≤ 1 := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hψ0 _ _)]
  exact Finset.prod_le_one₀ (fun i _ => hψ0 _ _) fun i _ => psi_le_one hψ0 hψ1 _ _

omit [Fintype ι] in
theorem integrable_mul_prod_psi [Fintype ι] {P : Measure (Config d N)}
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    {u : Config d N → ℝ} (hu : Integrable u P) (J : Fin N → ι) :
    Integrable (fun Z => u Z * ∏ i, ψ (J i) (Z i)) P := by
  refine hu.mul_bdd (c := 1) ?_ ?_
  · simpa using (measurable_prod_psi (N := N) hψm J (fun _ => 1)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun Z => by
      rw [Real.norm_eq_abs]; exact abs_prod_psi_le hψ0 hψ1 J Z

omit [Fintype ι] in
theorem integrable_prod_coef_psi [Fintype ι] {P : Measure (Config d N)} [IsFiniteMeasure P]
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (a : ι → ℝ) (J : Fin N → ι) :
    Integrable (fun Z : Config d N => ∏ i, (a (J i) * ψ (J i) (Z i))) P := by
  refine Integrable.of_bound (C := ∏ i, |a (J i)|) (measurable_prod_psi hψm J a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hψ0 _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (psi_le_one hψ0 hψ1 _ _)

omit [Fintype ι] in
/-- `∫ ∏_i a_{J i} ψ_{J i}(Z_i) d f^{⊗N} ≤ 1`. -/
theorem integral_prod_coef_psi_le (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hψ0 : ∀ j z, 0 ≤ ψ j z) (J : Fin N → ι) :
    ∫ Z, ∏ i, (smCoef f ψ (J i) * ψ (J i) (Z i)) ∂(prodLaw f N) ≤ 1 := by
  have hσ : SigmaFinite (densMeas f) := by unfold densMeas; infer_instance
  rw [prodLaw, integral_fintype_prod_eq_prod (fun i z => smCoef f ψ (J i) * ψ (J i) z)]
  refine Finset.prod_le_one₀ (fun i _ => integral_nonneg fun z =>
    mul_nonneg (smCoef_nonneg hf0 hψ0 _) (hψ0 _ _)) fun i _ => ?_
  rw [integral_const_mul, integral_densMeas_eq hfm hf0, smCoef]
  have hc : ∫ z, f z * ψ (J i) z = ∫ z, ψ (J i) z * f z :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)
  rw [hc]
  by_cases h : ∫ z, ψ (J i) z * f z = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

omit [Fintype ι] in
theorem integrable_smOp [Fintype ι] {P : Measure (Config d N)} [IsFiniteMeasure P]
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (u : Config d N → ℝ) : Integrable (smOp f ψ P u) P := by
  unfold smOp
  exact integrable_finsetSum _ fun J _ =>
    (integrable_prod_coef_psi hψm hψ0 hψ1 (smCoef f ψ) J).const_mul _

/-- `S` is an `L¹(f^{⊗N})` contraction. -/
theorem integral_abs_smOp_le (hf : IsProbDensity f) (hfm : Measurable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    {u : Config d N → ℝ} (hu : Integrable u (prodLaw f N)) :
    ∫ Z, |smOp f ψ (prodLaw f N) u Z| ∂(prodLaw f N) ≤ ∫ Z, |u Z| ∂(prodLaw f N) := by
  have := restore_densMeas_isProb hf
  have hP : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  set P := prodLaw f N
  set a := smCoef f ψ
  have hI : ∀ J : Fin N → ι, Integrable (fun Z : Config d N => ∏ i, (a (J i) * ψ (J i) (Z i))) P :=
    integrable_prod_coef_psi hψm hψ0 hψ1 a
  have hIn : ∀ (J : Fin N → ι) (Z : Config d N), 0 ≤ ∏ i, (a (J i) * ψ (J i) (Z i)) := fun J Z =>
    Finset.prod_nonneg fun i _ => mul_nonneg (smCoef_nonneg hf.1 hψ0 _) (hψ0 _ _)
  have hUJ : ∀ J : Fin N → ι, Integrable (fun Z => |u Z| * ∏ i, ψ (J i) (Z i)) P :=
    integrable_mul_prod_psi hψm hψ0 hψ1 hu.abs
  have hw : ∀ J : Fin N → ι, |∫ Z, u Z * ∏ i, ψ (J i) (Z i) ∂P| ≤
      ∫ Z, |u Z| * ∏ i, ψ (J i) (Z i) ∂P := fun J =>
    (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (Filter.Eventually.of_forall
      fun Z => by simp only [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hψ0 (J i) (Z i))]))
  calc ∫ Z, |smOp f ψ P u Z| ∂P
      ≤ ∫ Z, ∑ J : Fin N → ι, |∫ Z', u Z' * ∏ i, ψ (J i) (Z' i) ∂P| *
          ∏ i, (a (J i) * ψ (J i) (Z i)) ∂P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun Z => abs_nonneg _)
          (integrable_finsetSum _ fun J _ => (hI J).const_mul _)
          (Filter.Eventually.of_forall fun Z => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun J _ => ?_)
        rw [abs_mul, abs_of_nonneg (hIn J Z)]
    _ = ∑ J : Fin N → ι, |∫ Z', u Z' * ∏ i, ψ (J i) (Z' i) ∂P| *
          ∫ Z, ∏ i, (a (J i) * ψ (J i) (Z i)) ∂P := by
        rw [integral_finsetSum _ fun J _ => (hI J).const_mul _]
        exact Finset.sum_congr rfl fun J _ => integral_const_mul _ _
    _ ≤ ∑ J : Fin N → ι, ∫ Z, |u Z| * ∏ i, ψ (J i) (Z i) ∂P := by
        refine Finset.sum_le_sum fun J _ => ?_
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (integral_prod_coef_psi_le hfm hf.1 hψ0 J)).trans (hw J)
    _ = ∫ Z, |u Z| * ∏ i, ∑ j, ψ j (Z i) ∂P := by
        rw [← integral_finsetSum _ fun J _ => hUJ J]
        refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
        simp only
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    _ ≤ ∫ Z, |u Z| ∂P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun Z => mul_nonneg
          (abs_nonneg _) (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => hψ0 _ _))
          hu.abs (Filter.Eventually.of_forall fun Z => ?_)
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
          (fun i _ => Finset.sum_nonneg fun j _ => hψ0 _ _) fun i _ => hψ1 _)

omit [Fintype ι] in
theorem integrable_prod_psi [Fintype ι] {P : Measure (Config d N)} [IsFiniteMeasure P]
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (J : Fin N → ι) : Integrable (fun Z : Config d N => ∏ i, ψ (J i) (Z i)) P :=
  Integrable.of_bound (C := 1) (Finset.measurable_prod _ fun i _ =>
      (hψm (J i)).comp (measurable_pi_apply i)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Z => by
      rw [Real.norm_eq_abs]; exact abs_prod_psi_le hψ0 hψ1 J Z)

/-- `∑_J ∏_i a_{J i} ψ_{J i}(Z_i) · E ∏ ψ_{J i} = 1` for `f^{⊗N}`-a.e. `Z`. -/
theorem ae_sum_weights_eq_one (hf : IsProbDensity f) (hfm : Measurable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1) :
    ∀ᵐ Z ∂(prodLaw f N), ∑ J : Fin N → ι, (∫ Z', ∏ i, ψ (J i) (Z' i) ∂(prodLaw f N)) *
      ∏ i, (smCoef f ψ (J i) * ψ (J i) (Z i)) = 1 := by
  have := restore_densMeas_isProb hf
  have hint : ∀ J : Fin N → ι, ∫ Z', ∏ i, ψ (J i) (Z' i) ∂(prodLaw f N) =
      ∏ i, ∫ z, f z * ψ (J i) z := by
    intro J
    rw [prodLaw, integral_fintype_prod_eq_prod (fun i z => ψ (J i) z)]
    exact Finset.prod_congr rfl fun i _ => integral_densMeas_eq hfm hf.1 _
  have hcoef : ∀ j, (∫ z, f z * ψ j z) * smCoef f ψ j = ∫ w, smT f ψ j w := by
    intro j
    unfold smT
    rw [integral_const_mul, mul_comm]
  have h1 := ae_sum_psi_eq_one hfm hf.1 hf.2.1 hψm hψ0 hψ1 hψK
  have hall : ∀ᵐ Z ∂(prodLaw f N), ∀ i, ∑ j, (∫ w, smT f ψ j w) * ψ j (Z i) = 1 := by
    rw [ae_all_iff]
    intro i
    have hmp := measurePreserving_eval (μ := fun _ : Fin N => densMeas f) i
    rw [← hmp.map_eq] at h1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1
  filter_upwards [hall] with Z hZ
  have hexp : ∏ i, ∑ j, (∫ w, smT f ψ j w) * ψ j (Z i) =
      ∑ J : Fin N → ι, ∏ i, ((∫ w, smT f ψ (J i) w) * ψ (J i) (Z i)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.prod_eq_one fun i _ => hZ i] at hexp
  rw [hexp]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hint J, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hcoef, mul_assoc]

/-- Pointwise closeness for a `u` with oscillation `≤ η` on `2ε`-boxes. -/
theorem ae_abs_smOp_sub_le (hf : IsProbDensity f) (hfm : Measurable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1) {ε η : ℝ} (x : ι → Phase d)
    (hψx : ∀ j z, ψ j z ≠ 0 → dist z (x j) < ε) {u : Config d N → ℝ}
    (hu : Integrable u (prodLaw f N))
    (hosc : ∀ Z Z' : Config d N, (∀ i, dist (Z i) (Z' i) < 2 * ε) → |u Z' - u Z| ≤ η) :
    ∀ᵐ Z ∂(prodLaw f N), |smOp f ψ (prodLaw f N) u Z - u Z| ≤ η := by
  have := restore_densMeas_isProb hf
  have hP : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  set a := smCoef f ψ
  filter_upwards [ae_sum_weights_eq_one hf hfm hψm hψ0 hψ1 hψK] with Z hZ
  have hR0 : ∀ J : Fin N → ι, 0 ≤ ∏ i, (a (J i) * ψ (J i) (Z i)) := fun J =>
    Finset.prod_nonneg fun i _ => mul_nonneg (smCoef_nonneg hf.1 hψ0 _) (hψ0 _ _)
  have hPi := integrable_prod_psi (P := prodLaw f N) hψm hψ0 hψ1
  have hsplit : smOp f ψ (prodLaw f N) u Z - u Z = ∑ J : Fin N → ι,
      (∫ Z', (u Z' - u Z) * ∏ i, ψ (J i) (Z' i) ∂(prodLaw f N)) * ∏ i, (a (J i) * ψ (J i) (Z i)) := by
    have hsub : ∀ J : Fin N → ι, ∫ Z', (u Z' - u Z) * ∏ i, ψ (J i) (Z' i) ∂(prodLaw f N) =
        (∫ Z', u Z' * ∏ i, ψ (J i) (Z' i) ∂(prodLaw f N)) - u Z * ∫ Z', ∏ i, ψ (J i) (Z' i) ∂(prodLaw f N) := by
      intro J
      simp_rw [sub_mul]
      rw [integral_sub (integrable_mul_prod_psi hψm hψ0 hψ1 hu J) ((hPi J).const_mul _),
        integral_const_mul]
    simp_rw [hsub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    conv_lhs => rw [← mul_one (u Z), ← hZ]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => by ring
  rw [hsplit, ← mul_one η, ← hZ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [abs_mul, abs_of_nonneg (hR0 J), ← mul_assoc]
  by_cases hR : ∏ i, (a (J i) * ψ (J i) (Z i)) = 0
  · rw [hR, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (hR0 J)
  have hZx : ∀ i, dist (Z i) (x (J i)) < ε := fun i =>
    hψx _ _ fun h => hR (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, mul_zero]))
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun Z' => abs_nonneg _) ((hPi J).const_mul η)
    (Filter.Eventually.of_forall fun Z' => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hψ0 (J i) (Z' i))]
  by_cases hQ : ∏ i, ψ (J i) (Z' i) = 0
  · rw [hQ, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right (hosc Z Z' fun i => ?_)
    (Finset.prod_nonneg fun i _ => hψ0 (J i) (Z' i))
  have h' : dist (Z' i) (x (J i)) < ε :=
    hψx _ _ fun h => hQ (Finset.prod_eq_zero (Finset.mem_univ i) h)
  calc dist (Z i) (Z' i) ≤ dist (Z i) (x (J i)) + dist (Z' i) (x (J i)) := dist_triangle_right _ _ _
    _ < 2 * ε := by linarith [hZx i]

omit [Fintype ι] in
theorem smOp_sub [Fintype ι] {P : Measure (Config d N)} (hψm : ∀ j, Measurable (ψ j))
    (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) {u v : Config d N → ℝ}
    (hu : Integrable u P) (hv : Integrable v P) (Z : Config d N) :
    smOp f ψ P (fun Z => u Z - v Z) Z = smOp f ψ P u Z - smOp f ψ P v Z := by
  unfold smOp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp_rw [sub_mul]
  rw [integral_sub (integrable_mul_prod_psi hψm hψ0 hψ1 hu J)
    (integrable_mul_prod_psi hψm hψ0 hψ1 hv J), sub_mul]

/-- **`L¹` convergence of the smoothing** (`sec:smoothing`): for every `δ > 0` there is a scale
`ε > 0` such that every partition of unity subordinate to `ε`-balls moves `g` by at most `δ`. -/
theorem exists_scale_smOp_close (hf : IsCcProbDensity f) {g : Config d N → ℝ}
    (hg : Integrable g (prodLaw f N)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {κ : Type} [Fintype κ] (φ : κ → Phase d → ℝ) (x : κ → Phase d),
      (∀ j, Measurable (φ j)) → (∀ j z, 0 ≤ φ j z) → (∀ z, ∑ j, φ j z ≤ 1) →
      (∀ z, f z ≠ 0 → ∑ j, φ j z = 1) → (∀ j z, φ j z ≠ 0 → dist z (x j) < ε) →
      ∫ Z, |smOp f φ (prodLaw f N) g Z - g Z| ∂(prodLaw f N) ≤ δ := by
  have hfP : IsProbDensity f := ⟨hf.2.2.1, hf.1.continuous.integrable_of_hasCompactSupport hf.2.1,
    hf.2.2.2⟩
  have hfm : Measurable f := hf.1.continuous.measurable
  have := restore_densMeas_isProb hfP
  have hP : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hIR : (prodLaw f N).InnerRegularCompactLTTop :=
    MeasureTheory.instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace _
  have hReg : (prodLaw f N).Regular := inferInstance
  obtain ⟨u, hus, hgu, huc, hui⟩ :=
    hg.exists_hasCompactSupport_integral_sub_le (μ := prodLaw f N) (by positivity : 0 < δ / 3)
  obtain ⟨r, hr, hur⟩ := Metric.uniformContinuous_iff.1
    (hus.uniformContinuous_of_continuous huc) (δ / 3) (by positivity)
  refine ⟨r / 2, by positivity, fun {κ} _ φ x hφm hφ0 hφ1 hφK hφx => ?_⟩
  have hosc : ∀ Z Z' : Config d N, (∀ i, dist (Z i) (Z' i) < 2 * (r / 2)) →
      |u Z' - u Z| ≤ δ / 3 := by
    intro Z Z' h
    have : dist Z' Z < r := (dist_pi_lt_iff hr).2 fun i => by
      rw [dist_comm]; linarith [h i]
    exact (hur this).le
  have hae := ae_abs_smOp_sub_le hfP hfm hφm hφ0 hφ1 hφK x hφx hui hosc
  have hgu' : Integrable (fun Z => g Z - u Z) (prodLaw f N) := hg.sub hui
  have hpt : ∀ Z, smOp f φ (prodLaw f N) g Z - g Z =
      smOp f φ (prodLaw f N) (fun Z => g Z - u Z) Z + (smOp f φ (prodLaw f N) u Z - u Z) +
        (u Z - g Z) := by
    intro Z
    rw [smOp_sub hφm hφ0 hφ1 hg hui]
    ring
  set A : Config d N → ℝ := fun Z => |smOp f φ (prodLaw f N) (fun Z => g Z - u Z) Z| with hA
  set B : Config d N → ℝ := fun Z => |smOp f φ (prodLaw f N) u Z - u Z| with hB
  set C : Config d N → ℝ := fun Z => |u Z - g Z| with hC
  have hI1 : Integrable A (prodLaw f N) :=
    (integrable_smOp (f := f) (P := prodLaw f N) hφm hφ0 hφ1 (fun Z => g Z - u Z)).abs
  have hI2 : Integrable B (prodLaw f N) :=
    ((integrable_smOp (f := f) (P := prodLaw f N) hφm hφ0 hφ1 u).sub hui).abs
  have hI3 : Integrable C (prodLaw f N) := (hui.sub hg).abs
  have hI12 : Integrable (fun Z => A Z + B Z) (prodLaw f N) := hI1.add hI2
  calc ∫ Z, |smOp f φ (prodLaw f N) g Z - g Z| ∂(prodLaw f N)
      ≤ ∫ Z, (A Z + B Z + C Z) ∂(prodLaw f N) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun Z => abs_nonneg _)
          (hI12.add hI3) (Filter.Eventually.of_forall fun Z => ?_)
        dsimp only [A, B, C]
        rw [hpt]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = ∫ Z, A Z ∂(prodLaw f N) + ∫ Z, B Z ∂(prodLaw f N) + ∫ Z, C Z ∂(prodLaw f N) := by
        rw [integral_add hI12 hI3, integral_add hI1 hI2]
    _ ≤ δ / 3 + δ / 3 + δ / 3 := by
        gcongr
        · refine (integral_abs_smOp_le hfP hfm hφm hφ0 hφ1 hgu').trans ?_
          simpa [Real.norm_eq_abs] using hgu
        · refine (integral_mono_ae hI2 (integrable_const (δ / 3)) hae).trans ?_
          simp
        · have : ∫ Z, C Z ∂(prodLaw f N) = ∫ Z, ‖g Z - u Z‖ ∂(prodLaw f N) :=
            integral_congr_ae (Filter.Eventually.of_forall fun Z => by
              simp only [C, Real.norm_eq_abs, abs_sub_comm])
          rw [this]; exact hgu
    _ = δ := by ring

end Ops

end KineticRiesz.Impl.LaneG.Failure
