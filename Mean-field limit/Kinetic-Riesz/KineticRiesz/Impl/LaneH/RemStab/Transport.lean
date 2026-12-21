module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Lane H checked helper: rem:stability node RS3 (transport along characteristics, spatial regularity only)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: RS9 (`rem_stability_cutoff_support`), and RS5/RS8.
`const_along_of_space`: a function `f` that is `C²` in space with derivative bounds uniform in time, jointly continuous, and
satisfies the transport equation `∂_t f = -Df(E)` within `[a,b]` is constant along every integral curve of `E`.
Unlike lane A's `LocalSupport.const_along` (joint `C^∞`), only the regularity of `IsPerturbedRieszSol` is used
(G's literal reading of rem:stability, A-S1 refuted). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Filter Topology Asymptotics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order Taylor bound from a uniform bound on the second derivative. -/
theorem taylor1_le {g : F → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M) (z y : F) :
    |g y - g z - fderiv ℝ g z (y - z)| ≤ M * ‖y - z‖ ^ 2 := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD2 : ∀ w, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ M := fun w => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hM w
  have hDf : ∀ w, ‖fderiv ℝ g w - fderiv ℝ g z‖ ≤ M * ‖w - z‖ := fun w =>
    (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdg x) (fun x _ => hD2 x)
      (mem_univ _) (mem_univ _)
  set φ : F → ℝ := fun w => g w - fderiv ℝ g z w
  have hφd : ∀ w, HasFDerivAt φ (fderiv ℝ g w - fderiv ℝ g z) w := fun w =>
    (hg1 w).hasFDerivAt.sub (fderiv ℝ g z).hasFDerivAt
  have hb : ∀ w ∈ Metric.closedBall z ‖y - z‖, ‖fderiv ℝ φ w‖ ≤ M * ‖y - z‖ := fun w hw => by
    rw [(hφd w).fderiv]
    refine (hDf w).trans (mul_le_mul_of_nonneg_left ?_
      ((norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (hD2 0)))
    simpa [dist_eq_norm] using hw
  have := (convex_closedBall z ‖y - z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (hφd w).differentiableAt) hb (Metric.mem_closedBall_self (norm_nonneg _))
    (show y ∈ Metric.closedBall z ‖y - z‖ by simp [dist_eq_norm])
  have e : φ y - φ z = g y - g z - fderiv ℝ g z (y - z) := by
    simp only [φ, map_sub]; ring
  rw [e, Real.norm_eq_abs] at this
  calc _ ≤ M * ‖y - z‖ * ‖y - z‖ := this
    _ = M * ‖y - z‖ ^ 2 := by ring

theorem const_along_of_space {f : ℝ → F → ℝ} {a b : ℝ} {E : ℝ → F → F} {γ : ℝ → F} {M1 M2 : ℝ}
    (hf2 : ∀ t ∈ Icc a b, ContDiff ℝ 2 (f t))
    (hM1 : ∀ t ∈ Icc a b, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ M1)
    (hM2 : ∀ t ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ 2 (f t) y‖ ≤ M2)
    (hcont : ∀ y, ContinuousOn (fun t => f t y) (Icc a b))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E t z)))
      (Icc a b) t)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (E t (γ t)) (Icc a b) t) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (fun t => f t (γ t)) 0 (Icc a b) u := by
  intro u hu
  set z := γ u
  set v := E u z
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 u hu z)
  have hM2' : 0 ≤ M2 := (norm_nonneg _).trans (hM2 u hu z)
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  set ε' := min 1 (ε / (4 * (M1 + 1)))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'M : M1 * ε' ≤ ε / 4 ∧ ε' ≤ ε / 4 := by
    have h1 : ε' ≤ ε / (4 * (M1 + 1)) := min_le_right _ _
    have h2 : ε' * (4 * (M1 + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at h1
    constructor <;> nlinarith
  set V := (‖v‖ + 1) ^ 2
  have hV : 1 ≤ V := by simp only [V]; nlinarith [norm_nonneg v]
  set r := ε / (16 * (M2 + 1) * V)
  have hr : 0 < r := by positivity
  have hrM : 2 * M2 * r * ‖v‖ ^ 2 ≤ ε / 8 := by
    have hv2 : ‖v‖ ^ 2 ≤ V := by simp only [V]; nlinarith [norm_nonneg v]
    have : r * (16 * (M2 + 1) * V) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ 2 * M2 * r)]
  set ρ := ε / (4 * (M2 + 1) * V)
  have hρ : 0 < ρ := by positivity
  -- eventual facts
  have Aγ := (hasDerivWithinAt_iff_isLittleO.1 (hγ u hu))
  rw [isLittleO_iff] at Aγ
  have Bf := (hasDerivWithinAt_iff_isLittleO.1 (heq u hu z))
  rw [isLittleO_iff] at Bf
  have C1 := (hcont z u hu).tendsto.eventually
    (Metric.ball_mem_nhds (f u z) (by positivity : (0 : ℝ) < r * ε / 16))
  have C2 := (hcont (z + r • v) u hu).tendsto.eventually
    (Metric.ball_mem_nhds (f u (z + r • v)) (by positivity : (0 : ℝ) < r * ε / 16))
  have Dρ : ∀ᶠ h in 𝓝[Icc a b] u, |h - u| < ρ := by
    have : ∀ᶠ h in 𝓝 u, |h - u| < ρ := by
      have := Metric.ball_mem_nhds u hρ
      filter_upwards [this] with h hh
      simpa [Real.dist_eq] using hh
    exact nhdsWithin_le_nhds this
  filter_upwards [Aγ hε', Bf hε', C1, C2, Dρ, self_mem_nhdsWithin] with h hA hB hC1 hC2 hD hh
  simp only [smul_zero, sub_zero, Real.norm_eq_abs] at hA hB ⊢
  simp only [mem_preimage, Metric.mem_ball, Real.dist_eq] at hC1 hC2
  set δ := |h - u|
  -- the four terms
  have hγd : ‖γ h - z‖ ≤ (‖v‖ + 1) * δ := by
    have : ‖γ h - z‖ ≤ ‖γ h - z - (h - u) • v‖ + ‖(h - u) • v‖ := by
      calc ‖γ h - z‖ = ‖(γ h - z - (h - u) • v) + (h - u) • v‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs] at this
    nlinarith [norm_nonneg v, abs_nonneg (h - u)]
  have T1 := taylor1_le (hf2 h hh) (hM2 h hh) z (γ h)
  have T2 : |fderiv ℝ (f h) z (γ h - z - (h - u) • v)| ≤ M1 * (ε' * δ) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (f h) z).le_opNorm _).trans
      (mul_le_mul (hM1 h hh z) hA (norm_nonneg _) hM1')
  have Th := taylor1_le (hf2 h hh) (hM2 h hh) z (z + r • v)
  have Tu := taylor1_le (hf2 u hu) (hM2 u hu) z (z + r • v)
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, map_smul,
    smul_eq_mul] at Th Tu
  have T3 : |fderiv ℝ (f h) z v - fderiv ℝ (f u) z v| ≤ ε / 4 := by
    have key : r * |fderiv ℝ (f h) z v - fderiv ℝ (f u) z v| ≤ r * ε / 8 + 2 * M2 * (r * ‖v‖) ^ 2 := by
      rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
      have e : r * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v) =
          (f h (z + r • v) - f u (z + r • v)) - (f h z - f u z) -
          (f h (z + r • v) - f h z - r * fderiv ℝ (f h) z v) +
          (f u (z + r • v) - f u z - r * fderiv ℝ (f u) z v) := by ring
      rw [e]
      have := abs_sub (f h (z + r • v) - f u (z + r • v)) (f h z - f u z)
      have h1 := abs_add_le ((f h (z + r • v) - f u (z + r • v)) - (f h z - f u z) -
          (f h (z + r • v) - f h z - r * fderiv ℝ (f h) z v))
        (f u (z + r • v) - f u z - r * fderiv ℝ (f u) z v)
      have h2 := abs_sub ((f h (z + r • v) - f u (z + r • v)) - (f h z - f u z))
          (f h (z + r • v) - f h z - r * fderiv ℝ (f h) z v)
      have hM2h : M2 * (r * ‖v‖) ^ 2 ≥ 0 := by positivity
      linarith
    have : 2 * M2 * (r * ‖v‖) ^ 2 = r * (2 * M2 * r * ‖v‖ ^ 2) := by ring
    rw [this] at key
    have key2 : r * |fderiv ℝ (f h) z v - fderiv ℝ (f u) z v| ≤ r * (ε / 4) := by nlinarith
    exact le_of_mul_le_mul_left key2 hr
  -- assemble
  have e : f h (γ h) - f u z =
      (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z)) +
      fderiv ℝ (f h) z (γ h - z - (h - u) • v) +
      (h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v) +
      (f h z - f u z - (h - u) • -(fderiv ℝ (f u) z v)) := by
    simp only [map_sub, map_smul, smul_eq_mul]; ring
  rw [e]
  have hT1 : M2 * ‖γ h - z‖ ^ 2 ≤ ε / 4 * δ := by
    have h1 : ‖γ h - z‖ ^ 2 ≤ V * δ ^ 2 := by
      calc ‖γ h - z‖ ^ 2 ≤ ((‖v‖ + 1) * δ) ^ 2 := by gcongr
        _ = V * δ ^ 2 := by ring
    have h2 : M2 * (V * δ) ≤ ε / 4 := by
      have : δ ≤ ρ := hD.le
      have h3 : ρ * (4 * (M2 + 1) * V) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ M2 * V)]
    have hδ0 : 0 ≤ δ := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 hM2', mul_le_mul_of_nonneg_right h2 hδ0]
  have hT3 : |(h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v)| ≤ ε / 4 * δ := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right T3 (abs_nonneg _)
  have hsum := abs_add_le (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z) +
      fderiv ℝ (f h) z (γ h - z - (h - u) • v) + (h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v))
    (f h z - f u z - (h - u) • -(fderiv ℝ (f u) z v))
  have hsum2 := abs_add_le (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z) +
      fderiv ℝ (f h) z (γ h - z - (h - u) • v)) ((h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v))
  have hsum3 := abs_add_le (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z))
      (fderiv ℝ (f h) z (γ h - z - (h - u) • v))
  have hδ0 : 0 ≤ δ := abs_nonneg _
  nlinarith [hε'M.1, hε'M.2, mul_le_mul_of_nonneg_right hε'M.1 hδ0,
    mul_le_mul_of_nonneg_right hε'M.2 hδ0]

/-- RS3: constancy along integral curves on `[a,b]`. -/
theorem eq_along_of_space {f : ℝ → F → ℝ} {a b : ℝ} {E : ℝ → F → F} {γ : ℝ → F} {M1 M2 : ℝ}
    (hf2 : ∀ t ∈ Icc a b, ContDiff ℝ 2 (f t))
    (hM1 : ∀ t ∈ Icc a b, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ M1)
    (hM2 : ∀ t ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ 2 (f t) y‖ ≤ M2)
    (hcont : ∀ y, ContinuousOn (fun t => f t y) (Icc a b))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E t z)))
      (Icc a b) t)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (E t (γ t)) (Icc a b) t) :
    ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, f u (γ u) = f u' (γ u') := by
  have hd := const_along_of_space hf2 hM1 hM2 hcont heq hγ
  have hc : ContinuousOn (fun t => f t (γ t)) (Icc a b) := fun t ht =>
    (hd t ht).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc fun t ht =>
    (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  intro u hu u' hu'
  rw [hconst u hu, hconst u' hu']

end KineticRiesz.Impl.LaneH.RemStab
