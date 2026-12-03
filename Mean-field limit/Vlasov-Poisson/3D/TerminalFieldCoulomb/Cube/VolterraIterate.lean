import Mathlib

/-!
# Iteration of the scalar Volterra inequality (`cube_iteration`, the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage): "Iteration of the positive scalar integral inequality (the `n`th convolution
integral is `t^{2n}/(2n)!`) gives `sup_{t ≤ T} ‖D_t‖_p ≤ C_T r exp(6J/p + C_T √p)`", from
`(cube:volterra)`: `‖D_t‖_p ≤ C_T (r e^{6J/p} + N⁻³ + p a²) + C_T p ∫₀ᵗ (t-s) ‖D_s‖_p ds`
(plus the mesh error `O(N⁻¹⁰)` of the corresponding source passage).

* `integral_sub_mul_pow_div`: `∫₀ᵗ (t-s) s^m/m! ds = t^{m+2}/(m+2)!`;
* `volterra_iterate_bound`: `u ≥ 0` a.e.-measurable and bounded on `[0,T]`,
  `u t ≤ A + c ∫₀ᵗ (t-s) u(s) ds` on `[0,T]`  ⟹  `u t ≤ A cosh(√c t)`;
* `volterra_iterate_exp`: hence `u t ≤ A exp(√c T)`;
* `volterra_sup_bound`: the source's form, `A = K₁(r e^{6J/p} + N⁻³ + p a²) + N⁻¹⁰` and
  `c = K p`: `u t ≤ (2K₁ + 1) r e^{6J/p} exp(√K √p T)`, under the source's absorption
  `N⁻³ + p a² + N⁻¹⁰ ≤ r e^{6J/p}` (the claim `p a² = o(r)`, the corresponding source passage, with `N⁻³, N⁻¹⁰ ≤ r`).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Filter Topology
open scoped Nat

/-- `∫₀ᵗ (t - s) s^m / m! ds = t^{m+2}/(m+2)!`. -/
theorem integral_sub_mul_pow_div (t : ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..t, (t - s) * (s ^ m / (m ! : ℝ)) = t ^ (m + 2) / ((m + 2) ! : ℝ) := by
  have hf1 : (((m + 1) ! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : (((m + 2) ! : ℕ) : ℝ) = ((m : ℝ) + 2) * (((m : ℝ) + 1) * (m ! : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hm0 : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  set G : ℝ → ℝ := fun s => t * s ^ (m + 1) / (((m + 1) ! : ℕ) : ℝ) -
    ((m : ℝ) + 1) * s ^ (m + 2) / (((m + 2) ! : ℕ) : ℝ) with hG
  have hder : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt G ((t - s) * (s ^ m / (m ! : ℝ))) s := by
    intro s _
    have h1 := (hasDerivAt_pow (m + 1) s).const_mul t |>.div_const (((m + 1) ! : ℕ) : ℝ)
    have h2 := ((hasDerivAt_pow (m + 2) s).const_mul ((m : ℝ) + 1)).div_const
      (((m + 2) ! : ℕ) : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    rw [hf1, hf2]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · rw [hG]
    simp only
    rw [hf1, hf2]
    simp only [zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.add_one_ne_zero _), mul_zero,
      zero_div, sub_zero]
    field_simp
    ring
  · refine Continuous.intervalIntegrable ?_ _ _
    fun_prop

/-- **Iteration of the Volterra inequality.**  `u` a.e.-strongly measurable on `[0,T]`, `0 ≤ u ≤ M`
there, and `u t ≤ A + c ∫₀ᵗ (t-s) u(s) ds` for all `t ∈ [0,T]` (`c ≥ 0`).  Then
`u t ≤ A cosh(√c t)` on `[0,T]`. -/
theorem volterra_iterate_bound {u : ℝ → ℝ} {T A c M : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu0 : ∀ s ∈ Icc 0 T, 0 ≤ u s) (hM : ∀ s ∈ Icc 0 T, u s ≤ M)
    (hineq : ∀ t ∈ Icc 0 T, u t ≤ A + c * ∫ s in (0 : ℝ)..t, (t - s) * u s) :
    ∀ t ∈ Icc 0 T, u t ≤ A * Real.cosh (Real.sqrt c * t) := by
  have hint : IntegrableOn u (Icc 0 T) :=
    (integrable_const M).mono' hmeas
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs => by
        rw [Real.norm_of_nonneg (hu0 s hs)]; exact hM s hs))
  have hintt : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => (t - s) * u s) volume 0 t := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    have h1 : IntegrableOn u (Icc 0 t) := hint.mono_set (Icc_subset_Icc_right ht.2)
    exact h1.continuousOn_mul (by fun_prop) isCompact_Icc
  -- the induction
  set S : ℕ → ℝ → ℝ := fun n s => ∑ k ∈ Finset.range n, c ^ k * (s ^ (2 * k) / ((2 * k)! : ℝ))
    with hS
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      u t ≤ A * S n t + M * (c ^ n * (t ^ (2 * n) / ((2 * n)! : ℝ))) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa [hS] using hM t ht
    | succ n ih =>
      intro t ht
      have hle := hineq t ht
      have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
      set g : ℝ → ℝ := fun s => (t - s) * (A * S n s + M * (c ^ n * (s ^ (2 * n) /
        ((2 * n)! : ℝ)))) with hg
      have hgc : Continuous g := by rw [hg, hS]; fun_prop
      have hmono : ∫ s in (0 : ℝ)..t, (t - s) * u s ≤ ∫ s in (0 : ℝ)..t, g s := by
        refine intervalIntegral.integral_mono_on ht.1 (hintt t ht) (hgc.intervalIntegrable _ _)
          fun s hs => ?_
        exact mul_le_mul_of_nonneg_left (ih s (hsub s hs)) (sub_nonneg.2 hs.2)
      have hgval : ∫ s in (0 : ℝ)..t, g s =
          A * ∑ k ∈ Finset.range n, c ^ k * (t ^ (2 * k + 2) / ((2 * k + 2)! : ℝ)) +
            M * (c ^ n * (t ^ (2 * n + 2) / ((2 * n + 2)! : ℝ))) := by
        have e : ∀ s, g s = A * ∑ k ∈ Finset.range n,
            c ^ k * ((t - s) * (s ^ (2 * k) / ((2 * k)! : ℝ))) +
            M * c ^ n * ((t - s) * (s ^ (2 * n) / ((2 * n)! : ℝ))) := by
          intro s
          rw [hg, hS]
          simp only [mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl (fun k _ => by ring)
          · ring
        simp_rw [e]
        rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum, intervalIntegral.integral_const_mul]
        · simp_rw [intervalIntegral.integral_const_mul, integral_sub_mul_pow_div]
          ring
        · intro k _
          exact (Continuous.intervalIntegrable (by fun_prop) _ _)
        · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
        · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hS' : A * S (n + 1) t = A + c * (A * ∑ k ∈ Finset.range n,
          c ^ k * (t ^ (2 * k + 2) / ((2 * k + 2)! : ℝ))) := by
        rw [hS]; simp only
        rw [Finset.sum_range_succ']
        have hsum : ∑ k ∈ Finset.range n, c ^ (k + 1) * (t ^ (2 * (k + 1)) /
            ((2 * (k + 1))! : ℝ)) = c * ∑ k ∈ Finset.range n,
              c ^ k * (t ^ (2 * k + 2) / ((2 * k + 2)! : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
          ring
        rw [hsum]
        simp
        ring
      calc u t ≤ A + c * ∫ s in (0 : ℝ)..t, (t - s) * u s := hle
        _ ≤ A + c * ∫ s in (0 : ℝ)..t, g s := by gcongr
        _ = A * S (n + 1) t + M * (c ^ (n + 1) * (t ^ (2 * (n + 1)) /
              ((2 * (n + 1))! : ℝ))) := by
            rw [hgval, hS']
            have : 2 * (n + 1) = 2 * n + 2 := by ring
            rw [this]; ring
  intro t ht
  have hsq : ∀ k : ℕ, c ^ k * t ^ (2 * k) = (Real.sqrt c * t) ^ (2 * k) := fun k => by
    rw [mul_pow, pow_mul (Real.sqrt c) 2 k, Real.sq_sqrt hc, pow_mul t 2 k]
  have hhs := Real.hasSum_cosh (Real.sqrt c * t)
  have hterm : ∀ k : ℕ, c ^ k * (t ^ (2 * k) / ((2 * k)! : ℝ)) =
      (Real.sqrt c * t) ^ (2 * k) / ((2 * k)! : ℝ) := fun k => by
    rw [← hsq, mul_div_assoc]
  have hlim1 : Tendsto (fun n => A * S n t) atTop (𝓝 (A * Real.cosh (Real.sqrt c * t))) := by
    refine (hhs.tendsto_sum_nat.const_mul A).congr fun n => ?_
    rw [hS]; simp only [hterm]
  have hlim2 : Tendsto (fun n : ℕ => M * (c ^ n * (t ^ (2 * n) / ((2 * n)! : ℝ)))) atTop (𝓝 0) := by
    have := (hhs.summable.tendsto_atTop_zero).const_mul M
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    rw [hterm]
  have hlim := hlim1.add hlim2
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n t ht

/-- `u t ≤ A exp(√c T)` on `[0,T]`, for `A ≥ 0`. -/
theorem volterra_iterate_exp {u : ℝ → ℝ} {T A c M : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu0 : ∀ s ∈ Icc 0 T, 0 ≤ u s) (hM : ∀ s ∈ Icc 0 T, u s ≤ M)
    (hineq : ∀ t ∈ Icc 0 T, u t ≤ A + c * ∫ s in (0 : ℝ)..t, (t - s) * u s) :
    ∀ t ∈ Icc 0 T, u t ≤ A * Real.exp (Real.sqrt c * T) := by
  intro t ht
  refine (volterra_iterate_bound hc hT hmeas hu0 hM hineq t ht).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hA
  have hx : 0 ≤ Real.sqrt c * t := mul_nonneg (Real.sqrt_nonneg _) ht.1
  calc Real.cosh (Real.sqrt c * t) ≤ Real.exp (Real.sqrt c * t) := by
        rw [Real.cosh_eq]
        have : Real.exp (-(Real.sqrt c * t)) ≤ Real.exp (Real.sqrt c * t) :=
          Real.exp_le_exp.2 (by linarith)
        linarith
    _ ≤ Real.exp (Real.sqrt c * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg _))

/-- **The source's form** (the corresponding source passage--the corresponding source passage).  With `u t = ‖D_t‖_p`, the Volterra inequality
`u t ≤ K₁ (r e^{6J/p} + N⁻³ + p a²) + N⁻¹⁰ + K p ∫₀ᵗ (t-s) u(s) ds` on `[0,T]`
(`(cube:volterra)` with the mesh error of the corresponding source passage) and the source's absorption
`N⁻³ + p a² + N⁻¹⁰ ≤ r e^{6J/p}` give
`u t ≤ (2 K₁ + 1) r e^{6J/p} exp(√K √p T)`, i.e. `C_T r exp(6J/p + C_T √p)`. -/
theorem volterra_sup_bound {u : ℝ → ℝ} {T K₁ K r J p a Nm3 Nm10 M : ℝ} (hK₁ : 0 ≤ K₁)
    (hK : 0 ≤ K) (hp : 0 ≤ p) (hT : 0 ≤ T) (hr : 0 ≤ r) (hNm3 : 0 ≤ Nm3) (hNm10 : 0 ≤ Nm10)
    (hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu0 : ∀ s ∈ Icc 0 T, 0 ≤ u s) (hM : ∀ s ∈ Icc 0 T, u s ≤ M)
    (hineq : ∀ t ∈ Icc 0 T, u t ≤ K₁ * (r * Real.exp (6 * J / p) + Nm3 + p * a ^ 2) + Nm10 +
      K * p * ∫ s in (0 : ℝ)..t, (t - s) * u s)
    (habs : Nm3 + p * a ^ 2 + Nm10 ≤ r * Real.exp (6 * J / p)) :
    ∀ t ∈ Icc 0 T, u t ≤
      (2 * K₁ + 1) * r * Real.exp (6 * J / p + Real.sqrt K * Real.sqrt p * T) := by
  set E : ℝ := r * Real.exp (6 * J / p) with hE
  have hE0 : 0 ≤ E := by positivity
  have hp2 : 0 ≤ p * a ^ 2 := by positivity
  have hA : K₁ * (E + Nm3 + p * a ^ 2) + Nm10 ≤ (2 * K₁ + 1) * E := by
    have h1 : Nm3 + p * a ^ 2 ≤ E := by linarith
    have h2 : Nm10 ≤ E := by linarith
    nlinarith
  have hA0 : 0 ≤ K₁ * (E + Nm3 + p * a ^ 2) + Nm10 := by positivity
  intro t ht
  have h := volterra_iterate_exp hA0 (c := K * p) (by positivity) hT hmeas hu0 hM
    (fun t ht => by
      have := hineq t ht
      rwa [hE, mul_assoc] at this ⊢) t ht
  refine h.trans ?_
  have hex : Real.exp (Real.sqrt (K * p) * T) =
      Real.exp (Real.sqrt K * Real.sqrt p * T) := by
    rw [Real.sqrt_mul hK]
  rw [hex]
  calc (K₁ * (E + Nm3 + p * a ^ 2) + Nm10) * Real.exp (Real.sqrt K * Real.sqrt p * T)
      ≤ ((2 * K₁ + 1) * E) * Real.exp (Real.sqrt K * Real.sqrt p * T) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ = (2 * K₁ + 1) * r * Real.exp (6 * J / p + Real.sqrt K * Real.sqrt p * T) := by
        rw [hE, Real.exp_add]; ring

end TerminalFieldCoulomb.Cube
