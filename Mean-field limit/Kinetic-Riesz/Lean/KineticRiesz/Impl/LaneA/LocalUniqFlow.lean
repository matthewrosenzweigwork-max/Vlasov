module

public import KineticRiesz.Impl.LaneA.LocalFlowJC
public import KineticRiesz.Impl.LaneD.ParamInt
public import KineticRiesz.Impl.LaneD.QREstimate
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# A, L8 (lem:local uniqueness): second-order bounds for a weighted time integral along a flow

For `G` and `Y` jointly `C^∞` in the sense of `IsJC`, the map
`Ψ z = ∫_p^q (σ - p) • G σ (Y σ z) dσ` is `C²` and its derivatives of order `≤ 2` are bounded by
`K C² (q - p)²`, where `K` bounds the derivatives of `G` of order `≤ 2` and `C ≥ 1` bounds the
derivatives of `Y` of orders `1, 2` on `[p, q]`. In the use, `G σ y = κ F_σ(y.1)` and `Y` is the
characteristic flow, so that `Ψ ∘ Yi_t` is the correction in
`X_{u,t}(x, v) = x - (t - u) v + ∫_u^t (σ - u) κ F_σ(X_{σ,t}(x, v)) dσ`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz.LaneA.LocalFlow

theorem norm_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (v : E) :
    ‖iteratedFDeriv ℝ 2 g v‖ = ‖fderiv ℝ (fderiv ℝ g) v‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

section CompInt

variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem isJC_smul_fun {c : ℝ → ℝ} (hc : Continuous c) {G : ℝ → B → E} (hG : IsJC G) :
    IsJC (fun t y => c t • G t y) := by
  refine ⟨fun t => (hG.1 t).const_smul (c t), fun j => ?_⟩
  have e : (fun p : ℝ × B => iteratedFDeriv ℝ j (fun y => c p.1 • G p.1 y) p.2) =
      fun p => c p.1 • iteratedFDeriv ℝ j (G p.1) p.2 := by
    funext p
    exact iteratedFDeriv_const_smul_apply' ((hG.1 p.1).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [e]
  exact (hc.comp continuous_fst).smul (hG.2 j)

/-- First derivative of `z ↦ G σ (Y σ z)`. -/
@[expose] noncomputable def cD1 (G : ℝ → B → E) (Y : ℝ → B → B) (σ : ℝ) (z : B) : B →L[ℝ] E :=
  (fderiv ℝ (G σ) (Y σ z)).comp (fderiv ℝ (Y σ) z)

/-- Second derivative of `z ↦ G σ (Y σ z)`. -/
@[expose] noncomputable def cD2 (G : ℝ → B → E) (Y : ℝ → B → B) (σ : ℝ) (z : B) :
    B →L[ℝ] B →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ B B E (fderiv ℝ (G σ) (Y σ z))).comp
      (fderiv ℝ (fderiv ℝ (Y σ)) z) +
    ((ContinuousLinearMap.compL ℝ B B E).flip (fderiv ℝ (Y σ) z)).comp
      ((fderiv ℝ (fderiv ℝ (G σ)) (Y σ z)).comp (fderiv ℝ (Y σ) z))

theorem hasFDerivAt_cD0 {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y) (σ : ℝ)
    (z : B) : HasFDerivAt (fun z => G σ (Y σ z)) (cD1 G Y σ z) z :=
  ((hG.1 σ).differentiable (by simp) (Y σ z)).hasFDerivAt.comp z
    ((hY.1 σ).differentiable (by simp) z).hasFDerivAt

theorem hasFDerivAt_cD1 {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y) (σ : ℝ)
    (z : B) : HasFDerivAt (fun z => cD1 G Y σ z) (cD2 G Y σ z) z :=
  ((((isJC_fderiv hG).1 σ).differentiable (by simp) (Y σ z)).hasFDerivAt.comp z
    ((hY.1 σ).differentiable (by simp) z).hasFDerivAt).clm_comp
    (((isJC_fderiv hY).1 σ).differentiable (by simp) z).hasFDerivAt

theorem continuous_cD1 {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y) :
    Continuous (fun r : ℝ × B => cD1 G Y r.1 r.2) :=
  ((isJC_fderiv hG).continuous.comp (continuous_fst.prodMk hY.continuous)).clm_comp
    (isJC_fderiv hY).continuous

theorem continuous_cD2 {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y) :
    Continuous (fun r : ℝ × B => cD2 G Y r.1 r.2) := by
  have hcY : Continuous (fun r : ℝ × B => (r.1, Y r.1 r.2)) :=
    continuous_fst.prodMk hY.continuous
  have hG1 := isJC_fderiv hG
  have hY1 := isJC_fderiv hY
  refine ((ContinuousLinearMap.compL ℝ B B E).continuous.comp
    (hG1.continuous.comp hcY)).clm_comp (isJC_fderiv hY1).continuous |>.add ?_
  exact ((ContinuousLinearMap.compL ℝ B B E).flip.continuous.comp hY1.continuous).clm_comp
    (((isJC_fderiv hG1).continuous.comp hcY).clm_comp hY1.continuous)

theorem hasFDerivAt_int_cD0 {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y)
    (p q : ℝ) (z : B) :
    HasFDerivAt (fun z => ∫ σ in p..q, G σ (Y σ z)) (∫ σ in p..q, cD1 G Y σ z) z := by
  have e : (fun r : ℝ × B => fderiv ℝ ((fun σ z => G σ (Y σ z)) r.1) r.2) =
      fun r => cD1 G Y r.1 r.2 := funext fun r => (hasFDerivAt_cD0 hG hY r.1 r.2).fderiv
  have hc' : Continuous (fun r : ℝ × B => fderiv ℝ ((fun σ z => G σ (Y σ z)) r.1) r.2) := by
    rw [e]; exact continuous_cD1 hG hY
  have := KineticRiesz.Impl.LaneD.ParamInt.hasFDerivAt_integral_param
    (G := fun σ z => G σ (Y σ z)) (fun σ z => (hasFDerivAt_cD0 hG hY σ z).differentiableAt)
    (hG.continuous.comp (continuous_fst.prodMk hY.continuous)) hc' p q z
  have e2 : (∫ σ in p..q, fderiv ℝ ((fun σ z => G σ (Y σ z)) σ) z) =
      ∫ σ in p..q, cD1 G Y σ z := by
    congr 1; funext σ; exact (hasFDerivAt_cD0 hG hY σ z).fderiv
  rw [e2] at this
  exact this

theorem hasFDerivAt_int_cD1 {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y)
    (p q : ℝ) (z : B) :
    HasFDerivAt (fun z => ∫ σ in p..q, cD1 G Y σ z) (∫ σ in p..q, cD2 G Y σ z) z := by
  have e : (fun r : ℝ × B => fderiv ℝ ((fun σ z => cD1 G Y σ z) r.1) r.2) =
      fun r => cD2 G Y r.1 r.2 := funext fun r => (hasFDerivAt_cD1 hG hY r.1 r.2).fderiv
  have hc' : Continuous (fun r : ℝ × B => fderiv ℝ ((fun σ z => cD1 G Y σ z) r.1) r.2) := by
    rw [e]; exact continuous_cD2 hG hY
  have := KineticRiesz.Impl.LaneD.ParamInt.hasFDerivAt_integral_param
    (G := fun σ z => cD1 G Y σ z) (fun σ z => (hasFDerivAt_cD1 hG hY σ z).differentiableAt)
    (continuous_cD1 hG hY) hc' p q z
  have e2 : (∫ σ in p..q, fderiv ℝ ((fun σ z => cD1 G Y σ z) σ) z) =
      ∫ σ in p..q, cD2 G Y σ z := by
    congr 1; funext σ; exact (hasFDerivAt_cD1 hG hY σ z).fderiv
  rw [e2] at this
  exact this

theorem contDiff_two_int {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y)
    (p q : ℝ) : ContDiff ℝ 2 (fun z => ∫ σ in p..q, G σ (Y σ z)) := by
  have hsw : Continuous (Function.uncurry (fun (z : B) (σ : ℝ) => cD2 G Y σ z)) :=
    (continuous_cD2 hG hY).comp (g := fun r : ℝ × B => cD2 G Y r.1 r.2) (f := Prod.swap)
      continuous_swap
  have hc2 : Continuous (fun z => ∫ σ in p..q, cD2 G Y σ z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun z σ => cD2 G Y σ z) hsw p q
  have a : ContDiff ℝ ((0 : ℕ) + 1) (fun z => ∫ σ in p..q, cD1 G Y σ z) :=
    contDiff_succ_iff_hasFDerivAt.2
      ⟨fun z => ∫ σ in p..q, cD2 G Y σ z, contDiff_zero.2 hc2, hasFDerivAt_int_cD1 hG hY p q⟩
  have b : ContDiff ℝ ((1 : ℕ) + 1) (fun z => ∫ σ in p..q, G σ (Y σ z)) :=
    contDiff_succ_iff_hasFDerivAt.2 ⟨_, a, hasFDerivAt_int_cD0 hG hY p q⟩
  exact b

theorem norm_int_le_weight {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p q c : ℝ}
    (hpq : p ≤ q) (φ : ℝ → X) (hφ : ∀ σ ∈ Icc p q, ‖φ σ‖ ≤ c * (σ - p)) :
    ‖∫ σ in p..q, φ σ‖ ≤ c * ((q - p) ^ 2 / 2) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hpq
    (ae_of_all _ fun σ hσ => hφ σ (Ioc_subset_Icc_self hσ))
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable p q)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, KineticRiesz.Impl.LaneD.QREstimate.integral_sub_left]

theorem norm_cD1_le {G : ℝ → B → E} {Y : ℝ → B → B} {σ : ℝ} {z : B} {k C : ℝ} (hk : 0 ≤ k)
    (hG1 : ‖fderiv ℝ (G σ) (Y σ z)‖ ≤ k) (hY1 : ‖fderiv ℝ (Y σ) z‖ ≤ C) :
    ‖cD1 G Y σ z‖ ≤ k * C :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hG1 hY1 (norm_nonneg _) hk)

theorem norm_compL_comp_le (a : B →L[ℝ] E) (N : B →L[ℝ] B →L[ℝ] B) :
    ‖(ContinuousLinearMap.compL ℝ B B E a).comp N‖ ≤ ‖a‖ * ‖N‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
    fun h => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  calc ‖a.comp (N h)‖ ≤ ‖a‖ * ‖N h‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖a‖ * (‖N‖ * ‖h‖) := mul_le_mul_of_nonneg_left (N.le_opNorm h) (norm_nonneg _)
    _ = ‖a‖ * ‖N‖ * ‖h‖ := by ring

theorem norm_flip_comp_le (c : B →L[ℝ] B) (M : B →L[ℝ] B →L[ℝ] E) :
    ‖((ContinuousLinearMap.compL ℝ B B E).flip c).comp M‖ ≤ ‖M‖ * ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
    fun h => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  calc ‖(M h).comp c‖ ≤ ‖M h‖ * ‖c‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖M‖ * ‖h‖ * ‖c‖ := mul_le_mul_of_nonneg_right (M.le_opNorm h) (norm_nonneg _)
    _ = ‖M‖ * ‖c‖ * ‖h‖ := by ring

theorem norm_cD2_le {G : ℝ → B → E} {Y : ℝ → B → B} {σ : ℝ} {z : B} {k C : ℝ} (hk : 0 ≤ k)
    (hC : 0 ≤ C) (hG1 : ‖fderiv ℝ (G σ) (Y σ z)‖ ≤ k)
    (hG2 : ‖fderiv ℝ (fderiv ℝ (G σ)) (Y σ z)‖ ≤ k) (hY1 : ‖fderiv ℝ (Y σ) z‖ ≤ C)
    (hY2 : ‖fderiv ℝ (fderiv ℝ (Y σ)) z‖ ≤ C) :
    ‖cD2 G Y σ z‖ ≤ k * C + k * C * C := by
  rw [cD2]
  refine (norm_add_le (E := B →L[ℝ] B →L[ℝ] E) _ _).trans (add_le_add ?_ ?_)
  · exact (norm_compL_comp_le _ _).trans (mul_le_mul hG1 hY2 (ContinuousLinearMap.opNorm_nonneg _) hk)
  · refine (norm_flip_comp_le _ _).trans (mul_le_mul ?_ hY1 (norm_nonneg _)
      (mul_nonneg hk hC))
    exact (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (fderiv ℝ (G σ)) (Y σ z))
      (fderiv ℝ (Y σ) z)).trans (mul_le_mul hG2 hY1 (norm_nonneg _) hk)

theorem weight_mono_aux {K C r : ℝ} (hKr : 0 ≤ K * r) (hC : 1 ≤ C) :
    K * r ≤ 2 * K * C ^ 2 * r ∧ K * r * C ≤ 2 * K * C ^ 2 * r ∧
      K * r * C + K * r * C * C ≤ 2 * K * C ^ 2 * r := by
  have hC0 : 0 ≤ C := by linarith
  have hCC : C ≤ C ^ 2 := by nlinarith
  have h1 : K * r * C ≤ K * r * C ^ 2 := mul_le_mul_of_nonneg_left hCC hKr
  have h0 : K * r ≤ K * r * C := le_mul_of_one_le_right hKr hC
  have h2 : K * r * C * C = K * r * C ^ 2 := by ring
  have h3 : 2 * K * C ^ 2 * r = 2 * (K * r * C ^ 2) := by ring
  have h4 : 0 ≤ K * r * C ^ 2 := mul_nonneg hKr (sq_nonneg C)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Second-order bounds for `z ↦ ∫_p^q (σ - p) • G σ (Y σ z)`. -/
theorem compInt {G : ℝ → B → E} {Y : ℝ → B → B} (hG : IsJC G) (hY : IsJC Y) {p q K C : ℝ}
    (hpq : p ≤ q) (hK : 0 ≤ K) (hC : 1 ≤ C)
    (hGb : ∀ σ ∈ Icc p q, ∀ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (G σ) y‖ ≤ K)
    (hYb : ∀ σ ∈ Icc p q, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C) :
    ContDiff ℝ 2 (fun z => ∫ σ in p..q, (σ - p) • G σ (Y σ z)) ∧
      ∀ z, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun z => ∫ σ in p..q, (σ - p) • G σ (Y σ z)) z‖ ≤
        K * C ^ 2 * (q - p) ^ 2 := by
  have hG' : IsJC (fun σ y => (σ - p) • G σ y) :=
    isJC_smul_fun (continuous_id.sub continuous_const) hG
  refine ⟨contDiff_two_int hG' hY p q, fun z j hj => ?_⟩
  have hG'b : ∀ σ ∈ Icc p q, ∀ y, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun y => (σ - p) • G σ y) y‖ ≤ K * (σ - p) := by
    intro σ hσ y j hj
    rw [iteratedFDeriv_const_smul_apply' ((hG.1 σ).contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.1]), mul_comm]
    exact mul_le_mul_of_nonneg_right (hGb σ hσ y j hj) (by linarith [hσ.1])
  have hKs : ∀ σ ∈ Icc p q, 0 ≤ K * (σ - p) := fun σ hσ =>
    mul_nonneg hK (by linarith [hσ.1])
  have hC0 : 0 ≤ C := by linarith
  have hfin : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (φ : ℝ → X),
      (∀ σ ∈ Icc p q, ‖φ σ‖ ≤ (2 * K * C ^ 2) * (σ - p)) →
      ‖∫ σ in p..q, φ σ‖ ≤ K * C ^ 2 * (q - p) ^ 2 := fun φ hφ =>
    (norm_int_le_weight hpq φ hφ).trans (le_of_eq (by ring))
  have hY1 : ∀ σ ∈ Icc p q, ‖fderiv ℝ (Y σ) z‖ ≤ C := fun σ hσ => by
    have := hYb σ hσ z 1 le_rfl (by norm_num); rwa [norm_iteratedFDeriv_one] at this
  have hY2 : ∀ σ ∈ Icc p q, ‖fderiv ℝ (fderiv ℝ (Y σ)) z‖ ≤ C := fun σ hσ => by
    have := hYb σ hσ z 2 (by norm_num) le_rfl; rwa [norm_iteratedFDeriv_two] at this
  have hG1 : ∀ σ ∈ Icc p q, ‖fderiv ℝ (fun y => (σ - p) • G σ y) (Y σ z)‖ ≤ K * (σ - p) :=
    fun σ hσ => by
      have := hG'b σ hσ (Y σ z) 1 (by norm_num); rwa [norm_iteratedFDeriv_one] at this
  have hG2 : ∀ σ ∈ Icc p q,
      ‖fderiv ℝ (fderiv ℝ (fun y => (σ - p) • G σ y)) (Y σ z)‖ ≤ K * (σ - p) := fun σ hσ => by
    have := hG'b σ hσ (Y σ z) 2 le_rfl; rwa [norm_iteratedFDeriv_two] at this
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    refine hfin _ fun σ hσ => ?_
    have a0 := hG'b σ hσ (Y σ z) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at a0
    exact a0.trans (weight_mono_aux (hKs σ hσ) hC).1
  · rw [norm_iteratedFDeriv_one, (hasFDerivAt_int_cD0 hG' hY p q z).fderiv]
    exact hfin _ fun σ hσ => (norm_cD1_le (G := fun σ y => (σ - p) • G σ y) (Y := Y)
      (hKs σ hσ) (hG1 σ hσ) (hY1 σ hσ)).trans
      (weight_mono_aux (hKs σ hσ) hC).2.1
  · have hfd : fderiv ℝ (fun z => ∫ σ in p..q, (σ - p) • G σ (Y σ z)) =
        fun z => ∫ σ in p..q, cD1 (fun σ y => (σ - p) • G σ y) Y σ z :=
      funext fun z => (hasFDerivAt_int_cD0 hG' hY p q z).fderiv
    rw [norm_iteratedFDeriv_two, hfd, (hasFDerivAt_int_cD1 hG' hY p q z).fderiv]
    exact hfin _ fun σ hσ => (norm_cD2_le (G := fun σ y => (σ - p) • G σ y) (Y := Y)
      (hKs σ hσ) hC0 (hG1 σ hσ) (hG2 σ hσ) (hY1 σ hσ)
      (hY2 σ hσ)).trans (weight_mono_aux (hKs σ hσ) hC).2.2

end CompInt

end KineticRiesz.LaneA.LocalUniq
