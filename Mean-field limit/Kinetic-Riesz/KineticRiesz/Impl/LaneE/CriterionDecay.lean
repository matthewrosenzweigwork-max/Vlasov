module

public import KineticRiesz.Impl.LaneE.CriterionChain
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.shearWeight
public import KineticRiesz.Frozen.Shared.prodDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# prop:criterion, #decay: uniform decay of `P_t` (l.1004-1005)

"For fixed `N, m` the second [bound of eq:pathratio] precludes escape to infinity by the uniform decay
of `P_t`." From the frozen data only (`IsAdmissibleWeight w`: `w > 0`, `|∇w| ≤ C w`, `(1+|v|²) w`
integrable; `IsWeightedCharSol.weighted`: `f_t ≤ C w(x - t v, v)`): `w` is bounded and tends to zero at
infinity, hence `{P_t ≥ η} ⊆ {max_i |Z_i| ≤ M(η)}` uniformly for `t ∈ [0,T]`.
Consumers: #nullbreakdown and #stopping.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase

variable {d N : ℕ}

theorem integrable_of_isAdmissibleWeight {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    Integrable w :=
  hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
    exact le_mul_of_one_le_left (hw.1 z).le (by have := sq_nonneg ‖z.2‖; linarith))

/-- `log w` is Lipschitz. -/
theorem exists_weight_le_mul_exp {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z z', w z ≤ w z' * Real.exp (C * ‖z - z'‖) := by
  obtain ⟨C, hC⟩ := hw.2.2.1
  refine ⟨max C 0, le_max_right _ _, fun z z' => ?_⟩
  have hdiff : ∀ y, DifferentiableAt ℝ w y := fun y => hw.2.1.differentiable (by norm_num) y
  have hlog : ∀ y, HasFDerivAt (fun y => Real.log (w y)) ((w y)⁻¹ • fderiv ℝ w y) y := fun y =>
    (hdiff y).hasFDerivAt.log (hw.1 y).ne'
  have hbound : ∀ y ∈ (univ : Set (Phase d)), ‖fderiv ℝ (fun y => Real.log (w y)) y‖ ≤ max C 0 := by
    intro y _
    rw [(hlog y).fderiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hw.1 y),
      inv_mul_le_iff₀ (hw.1 y)]
    have h1 := hC y
    have h2 := norm_nonneg (iteratedFDeriv ℝ 2 w y)
    have h3 : C * w y ≤ max C 0 * w y := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 y).le
    nlinarith
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := fun y => Real.log (w y))
    (fun y _ => (hlog y).differentiableAt) hbound (mem_univ z') (mem_univ z)
  have hle : Real.log (w z) ≤ Real.log (w z') + max C 0 * ‖z - z'‖ := by
    have := (le_abs_self _).trans (le_of_eq (Real.norm_eq_abs _).symm) |>.trans hmv
    linarith
  have := Real.exp_le_exp.2 hle
  rwa [Real.exp_add, Real.exp_log (hw.1 z), Real.exp_log (hw.1 z')] at this

/-- `w z` is controlled by the integral of `w` over the unit ball around `z`. -/
theorem exists_weight_le_integral_ball {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, w z ≤ C * ∫ z' in closedBall z 1, w z' := by
  obtain ⟨C₀, hC₀, hlip⟩ := exists_weight_le_mul_exp hw
  set V := (volume : Measure (Phase d)).real (closedBall (0 : Phase d) 1)
  have hVpos : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne'
    (measure_closedBall_lt_top).ne
  have hint := integrable_of_isAdmissibleWeight hw
  refine ⟨Real.exp C₀ / V, div_nonneg (Real.exp_pos _).le hVpos.le, fun z => ?_⟩
  have hge : ∀ z' ∈ closedBall z 1, Real.exp (-C₀) * w z ≤ w z' := fun z' hz' => by
    have h1 := hlip z z'
    have h2 : Real.exp (C₀ * ‖z - z'‖) ≤ Real.exp C₀ := by
      refine Real.exp_le_exp.2 ?_
      have : ‖z - z'‖ ≤ 1 := by rw [← dist_eq_norm, dist_comm]; exact hz'
      nlinarith
    have h3 : w z ≤ w z' * Real.exp C₀ :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (hw.1 z').le)
    rw [Real.exp_neg]
    rw [inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (w z') (Real.exp C₀)]
  have hball := setIntegral_ge_of_const_le_real (μ := volume) (s := closedBall z 1) measurableSet_closedBall
    (measure_closedBall_lt_top).ne hge hint.integrableOn
  have hVz : (volume : Measure (Phase d)).real (closedBall z 1) = V := by
    simp only [Measure.real, V, Measure.addHaar_closedBall_center]
  rw [hVz] at hball
  rw [div_mul_eq_mul_div, le_div_iff₀ hVpos]
  have h4 : w z * V = Real.exp C₀ * (Real.exp (-C₀) * w z * V) := by
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; simp
  rw [h4]
  exact mul_le_mul_of_nonneg_left hball (Real.exp_pos _).le

/-- `w` is bounded and tends to zero at infinity. -/
theorem weight_bounded_and_decay {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    (∃ B : ℝ, ∀ z, w z ≤ B) ∧ ∀ ε > 0, ∃ ρ : ℝ, ∀ z, ρ ≤ ‖z‖ → w z ≤ ε := by
  obtain ⟨C, hC, hball⟩ := exists_weight_le_integral_ball hw
  have hint := integrable_of_isAdmissibleWeight hw
  have hnn : ∀ s : Set (Phase d), 0 ≤ᵐ[volume.restrict s] w := fun s =>
    Eventually.of_forall fun z => (hw.1 z).le
  refine ⟨⟨C * ∫ z, w z, fun z => (hball z).trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hint (Eventually.of_forall fun z => (hw.1 z).le)) hC)⟩, fun ε hε => ?_⟩
  set S : ℕ → Set (Phase d) := fun n => {z | (n : ℝ) < ‖z‖}
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hSa : Antitone S := fun n m hnm z hz => by
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact lt_of_le_of_lt this hz
  have hSi : (⋂ n, S n) = ∅ := by
    ext z; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, fun h => lt_asymm h hn⟩
  have ht := tendsto_setIntegral_of_antitone (μ := volume) (f := w) hSm hSa ⟨0, hint.integrableOn⟩
  rw [hSi, Measure.restrict_empty, integral_zero_measure] at ht
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht').2 ε hε).exists
  refine ⟨n + 2, fun z hz => ?_⟩
  have hsub : closedBall z 1 ⊆ S n := fun z' hz' => by
    have h1 : ‖z‖ - ‖z'‖ ≤ 1 := by
      have := norm_sub_norm_le z z'
      rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hz'
      linarith
    show (n : ℝ) < ‖z'‖
    linarith
  have hmono := setIntegral_mono_set hint.integrableOn (hnn (S n))
    (Eventually.of_forall fun x hx => hsub hx)
  exact ((hball z).trans (mul_le_mul_of_nonneg_left hmono hC)).trans hn.le

/-- Shearing by `t ∈ [0,T]` shrinks the max norm by at most the factor `1 + T`. -/
theorem norm_le_mul_norm_shear {T t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase d) :
    ‖z‖ ≤ (1 + T) * ‖((z.1 - t • z.2, z.2) : Phase d)‖ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [Prod.norm_def, Prod.norm_def]
  set x := z.1; set v := z.2
  have hsv : ‖t • v‖ ≤ T * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
  have hxv : ‖x‖ - T * ‖v‖ ≤ ‖x - t • v‖ := by
    have := norm_sub_norm_le x (t • v); linarith
  rcases le_total ‖x‖ ‖v‖ with h | h
  · rw [max_eq_right h]
    have := le_max_right ‖x - t • v‖ ‖v‖
    nlinarith [norm_nonneg v]
  · rw [max_eq_left h]
    by_cases hv : (1 + T) * ‖v‖ ≤ ‖x‖
    · have hm := le_max_left ‖x - t • v‖ ‖v‖
      have hm2 := le_max_right ‖x - t • v‖ ‖v‖
      -- ‖x‖ ≤ (1+T)‖x - t v‖ + ... use ‖x‖ ≤ ‖x - tv‖ + T‖v‖ ≤ ‖x - tv‖ + T * M
      nlinarith [norm_nonneg v, norm_nonneg (x - t • v)]
    · push_neg at hv
      have hm2 := le_max_right ‖x - t • v‖ ‖v‖
      nlinarith [norm_nonneg v]

/-- #decay for one particle: `f_t ≤ B`, and `f_t z ≥ η` forces `‖z‖ ≤ M(η)`, uniformly on `[0,T]`. -/
theorem exists_bound_of_isWeightedCharSol {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ t ∈ Icc 0 T, ∀ z, f t z ≤ B) ∧
      ∀ η > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ z, η ≤ f t z → ‖z‖ ≤ M := by
  obtain ⟨C, hC⟩ := hsol.weighted
  obtain ⟨⟨W, hW⟩, hdecay⟩ := weight_bounded_and_decay hw
  set C' := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfle : ∀ t ∈ Icc 0 T, ∀ z, f t z ≤ C' * shearWeight w t z := fun t ht z =>
    ((hC t ht).1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le)
  refine ⟨max (C' * W) 1, le_max_right _ _, fun t ht z => (hfle t ht z).trans
    ((mul_le_mul_of_nonneg_left (hW _) hC'pos.le).trans (le_max_left _ _)), fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hdecay (η / (2 * C')) (by positivity)
  refine ⟨(1 + max T 0) * max ρ 0, fun t ht z hz => ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [max_eq_left hT]
  by_contra hlt
  push_neg at hlt
  have hshear := norm_le_mul_norm_shear ht z
  have hρle : ρ ≤ ‖((z.1 - t • z.2, z.2) : Phase d)‖ := by
    by_contra h
    push_neg at h
    have : (1 + T) * ‖((z.1 - t • z.2, z.2) : Phase d)‖ ≤ (1 + T) * max ρ 0 :=
      mul_le_mul_of_nonneg_left (h.le.trans (le_max_left _ _)) (by linarith)
    linarith
  have hw' := hρ _ hρle
  have h1 := hfle t ht z
  simp only [shearWeight] at h1
  have h2 : C' * w (z.1 - t • z.2, z.2) ≤ C' * (η / (2 * C')) :=
    mul_le_mul_of_nonneg_left hw' hC'pos.le
  have h3 : C' * (η / (2 * C')) = η / 2 := by field_simp
  linarith

/-- #decay: `prodDensity (f t) Z ≥ η` forces `‖Z i‖ ≤ M(η)` for all `i`, uniformly on `[0,T]`. -/
theorem exists_norm_le_of_prodDensity_ge {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∀ η > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ Z : Config d N, η ≤ prodDensity (f t) Z →
      ∀ i, ‖Z i‖ ≤ M := by
  classical
  obtain ⟨B, hB1, hB, hM⟩ := exists_bound_of_isWeightedCharSol hw hsol
  intro η hη
  have hBN : 0 < B ^ N := pow_pos (one_pos.trans_le hB1) N
  obtain ⟨M, hMη⟩ := hM (η / B ^ N) (div_pos hη hBN)
  refine ⟨M, fun t ht Z hZ i => hMη t ht (Z i) ?_⟩
  have hnn : ∀ j, 0 ≤ f t (Z j) := fun j => hsol.nonneg t ht (Z j)
  have hrest : ∏ j ∈ Finset.univ.erase i, f t (Z j) ≤ B ^ N := by
    calc ∏ j ∈ Finset.univ.erase i, f t (Z j) ≤ ∏ _j ∈ Finset.univ.erase i, B :=
          Finset.prod_le_prod₀ (fun j _ => hnn j) (fun j _ => hB t ht (Z j))
      _ = B ^ (Finset.univ.erase i).card := Finset.prod_const _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 ((Finset.card_le_univ _).trans (by simp))
  have hprod : prodDensity (f t) Z = f t (Z i) * ∏ j ∈ Finset.univ.erase i, f t (Z j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [div_le_iff₀ hBN]
  rw [hprod] at hZ
  exact hZ.trans (mul_le_mul_of_nonneg_left hrest (hnn i))

end KineticRiesz.Impl.LaneE.Criterion
