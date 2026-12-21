module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertHit

/-!
# prop:gradient G2: occupation-square bound on one dyadic scale (PRD-52)

For the unshifted characteristics `X_u = (Z_{u,t}·).1` and a measurable moving centre `c(u)`:
`∫ ω_t² (∫_{t₀}^t 1{|X_u(p) − c(u)| ≤ ρ} du)² dp ≤ C min(H² ρ^d, H ρ^{d+1})` for `0 < H ≤ τ₀`.
`C` and `τ₀` depend only on the data (not on `ρ`, `H`, `t`, `c`). The proof is Tonelli plus `single_hit`
(the `H²` branch), and `double_hit` plus `lintegral_time_kernel_le` (the `H` branch). This is route PRD-52
(accepted by C, conditions P52-1..4); it does not use eq:occupation / eq:occint.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

section Generic

variable {W : Phase d → ℝ≥0∞} {G : Phase d → ℝ → ℝ≥0∞}

theorem occ_sq_expand (hG : Measurable (Function.uncurry G)) (I : Set ℝ) (p : Phase d) :
    W p * (∫⁻ u in I, G p u) ^ 2 = ∫⁻ u in I, ∫⁻ u' in I, W p * G p u * G p u' := by
  have hGp : Measurable (G p) := hG.comp measurable_prodMk_left
  have h1 : ∀ u, ∫⁻ u' in I, W p * G p u * G p u' = W p * G p u * ∫⁻ u' in I, G p u' := fun u =>
    lintegral_const_mul'' _ hGp.aemeasurable
  simp_rw [h1]
  rw [lintegral_mul_const'' _ (hGp.const_mul _).aemeasurable,
    lintegral_const_mul'' _ hGp.aemeasurable, sq, mul_assoc]

theorem occ_sq_swap (hW : Measurable W) (hG : Measurable (Function.uncurry G)) (I : Set ℝ) :
    ∫⁻ p, W p * (∫⁻ u in I, G p u) ^ 2 =
      ∫⁻ u in I, ∫⁻ u' in I, ∫⁻ p, W p * G p u * G p u' := by
  simp_rw [occ_sq_expand hG I]
  have hF : Measurable fun x : (Phase d × ℝ) × ℝ => W x.1.1 * G x.1.1 x.1.2 * G x.1.1 x.2 :=
    ((hW.comp measurable_fst.fst).mul (hG.comp (measurable_fst.fst.prodMk measurable_fst.snd))).mul
      (hG.comp (measurable_fst.fst.prodMk measurable_snd))
  rw [lintegral_lintegral_swap (μ := (volume : Measure (Phase d)))
    (hF.lintegral_prod_right' (ν := volume.restrict I)).aemeasurable]
  refine lintegral_congr fun u => ?_
  have hF2 : Measurable fun x : Phase d × ℝ => W x.1 * G x.1 u * G x.1 x.2 :=
    ((hW.comp measurable_fst).mul (hG.comp (measurable_fst.prodMk measurable_const))).mul
      (hG.comp (measurable_fst.prodMk measurable_snd))
  exact lintegral_lintegral_swap hF2.aemeasurable

/-- `H²` branch: `(∫_I G)² ≤ H ∫_I G`, then one hit. -/
theorem occ_sq_le_one (hW : Measurable W) (hG : Measurable (Function.uncurry G))
    (hG1 : ∀ p u, G p u ≤ 1) {a t H : ℝ} (hta : t - a ≤ H) {A : ℝ≥0∞}
    (hA : ∀ u ∈ Ioc a t, ∫⁻ p, W p * G p u ≤ A) :
    ∫⁻ p, W p * (∫⁻ u in Ioc a t, G p u) ^ 2 ≤ ENNReal.ofReal H * (ENNReal.ofReal H * A) := by
  have hvol : volume (Ioc a t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal hta
  have hS : ∀ p, ∫⁻ u in Ioc a t, G p u ≤ ENNReal.ofReal H := fun p =>
    (setLIntegral_mono' measurableSet_Ioc (fun u _ => hG1 p u)).trans (by
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul]; exact hvol)
  have hpt : ∀ p, W p * (∫⁻ u in Ioc a t, G p u) ^ 2 ≤
      ENNReal.ofReal H * ∫⁻ u in Ioc a t, W p * G p u := fun p => by
    have hGp : Measurable (G p) := hG.comp measurable_prodMk_left
    rw [lintegral_const_mul'' _ hGp.aemeasurable]
    calc W p * (∫⁻ u in Ioc a t, G p u) ^ 2
        = W p * (∫⁻ u in Ioc a t, G p u) * (∫⁻ u in Ioc a t, G p u) := by ring
      _ ≤ W p * (∫⁻ u in Ioc a t, G p u) * ENNReal.ofReal H := mul_le_mul' le_rfl (hS p)
      _ = ENNReal.ofReal H * (W p * ∫⁻ u in Ioc a t, G p u) := by ring
  refine (lintegral_mono hpt).trans ?_
  have hF : Measurable fun x : Phase d × ℝ => W x.1 * G x.1 x.2 :=
    (hW.comp measurable_fst).mul hG
  rw [lintegral_const_mul _ (hF.lintegral_prod_right' (ν := volume.restrict (Ioc a t))),
    lintegral_lintegral_swap hF.aemeasurable]
  refine mul_le_mul' le_rfl ((setLIntegral_mono' measurableSet_Ioc hA).trans ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  exact mul_le_mul' hvol le_rfl

/-- `H` branch: two hits bounded by a kernel `k u u'` off the diagonal, uniformly integrable in `u'`. -/
theorem occ_sq_le_two (hW : Measurable W) (hG : Measurable (Function.uncurry G))
    {a t H : ℝ} (hta : t - a ≤ H) {k : ℝ → ℝ → ℝ≥0∞} {Kb : ℝ≥0∞}
    (hk : ∀ u ∈ Ioc a t, ∀ u' ∈ Ioc a t, u ≠ u' → ∫⁻ p, W p * G p u * G p u' ≤ k u u')
    (hK : ∀ u, ∫⁻ u', k u u' ≤ Kb) :
    ∫⁻ p, W p * (∫⁻ u in Ioc a t, G p u) ^ 2 ≤ ENNReal.ofReal H * Kb := by
  have hvol : volume (Ioc a t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal hta
  rw [occ_sq_swap hW hG]
  have hin : ∀ u ∈ Ioc a t, ∫⁻ u' in Ioc a t, ∫⁻ p, W p * G p u * G p u' ≤ Kb := by
    intro u hu
    have hae : ∀ᵐ u' ∂(volume.restrict (Ioc a t)),
        ∫⁻ p, W p * G p u * G p u' ≤ k u u' := by
      have hne0 : ∀ᵐ u' ∂(volume : Measure ℝ), u' ≠ u := by
        rw [ae_iff]
        simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
        exact measure_singleton u
      have hne : ∀ᵐ u' ∂(volume.restrict (Ioc a t)), u' ≠ u := ae_restrict_of_ae hne0
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u' hu' hne'
      exact hk u hu u' hu' (Ne.symm hne')
    exact (lintegral_mono_ae hae).trans ((setLIntegral_le_lintegral _ _).trans (hK u))
  refine (setLIntegral_mono' measurableSet_Ioc hin).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  exact mul_le_mul' hvol le_rfl

end Generic

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem measurable_hitInd (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    (t : ℝ) {c : ℝ → Pos d} (hc : Measurable c) (ρ : ℝ) :
    Measurable (Function.uncurry fun (p : Phase d) (u : ℝ) =>
      (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1)) := by
  have hX : Continuous fun q : Phase d × ℝ => (flowAt Zf q.2 t q.1).1 :=
    (hfc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).fst
  have heq : (Function.uncurry fun (p : Phase d) (u : ℝ) =>
      (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1)) =
      {q : Phase d × ℝ | dist (flowAt Zf q.2 t q.1).1 (c q.2) ≤ ρ}.indicator 1 := by
    funext q
    by_cases h : dist (flowAt Zf q.2 t q.1).1 (c q.2) ≤ ρ
    · simp [Function.uncurry, Set.indicator, mem_closedBall, h]
    · simp [Function.uncurry, Set.indicator, mem_closedBall, h]
  rw [heq]
  exact measurable_one.indicator
    (measurableSet_le (hX.measurable.dist (hc.comp measurable_snd)) measurable_const)

/-- PRD-52 per-scale occupation bound: `∫ ω_t² occ² ≤ C min(H² ρ^d, H ρ^{d+1})` for `0 < H ≤ τ₀`. -/
theorem occ_sq_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ H : ℝ, 0 < H → H ≤ τ₀ →
      ∀ c : ℝ → Pos d, Measurable c → ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          (∫⁻ u in Ioc (max (t - H) 0) t,
            (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1)) ^ 2 ≤
        ENNReal.ofReal (C * min (H ^ 2 * ρ ^ d) (H * ρ ^ (d + 1))) := by
  obtain ⟨C₁, hC₁, h1⟩ := single_hit hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨τ₀, hτ₀, C₂, hC₂, h2⟩ := double_hit hd hK2 hs hKb hr hw hsol hZ
  have hfc := (LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1
  set Cm : ℝ := max C₁ C₂ with hCm
  have hCm0 : 0 < Cm := lt_max_of_lt_left hC₁
  refine ⟨τ₀, hτ₀, max C₁ (Cm * (2 * Real.pi)), lt_max_of_lt_left hC₁, ?_⟩
  intro t ht H hH hHτ c hc ρ hρ
  set a : ℝ := max (t - H) 0 with ha
  have hta : t - a ≤ H := by have := le_max_left (t - H) 0; linarith
  have hWm := measurable_shearWeight hw t
  have hGm := measurable_hitInd hfc t hc ρ
  have hG1 : ∀ (p : Phase d) (u : ℝ),
      (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1) ≤ 1 := fun p u => by
    by_cases h : (flowAt Zf u t p).1 ∈ closedBall (c u) ρ
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hmemT : ∀ u ∈ Ioc a t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨le_trans (le_max_right _ _) hu.1.le, hu.2.trans ht.2⟩
  have hmemW : ∀ u ∈ Ioc a t, u ∈ Icc (max (t - H) 0) t := fun u hu => ⟨hu.1.le, hu.2⟩
  have hρd : 0 ≤ ρ ^ d := pow_nonneg hρ.le d
  -- branch one
  have hone := occ_sq_le_one hWm hGm hG1 hta (A := ENNReal.ofReal (C₁ * ρ ^ d))
    (fun u hu => h1 u (hmemT u hu) t ht (c u) ρ hρ.le)
  -- branch two
  set A : ℝ := Cm * ρ ^ d with hA
  have hA0 : 0 ≤ A := mul_nonneg hCm0.le hρd
  have htwo := occ_sq_le_two hWm hGm hta
    (k := fun u u' => ENNReal.ofReal (min A (A * ρ ^ d / |u' - u| ^ d)))
    (Kb := ENNReal.ofReal (A * (2 * Real.pi * ρ))) ?_
    (fun u => lintegral_time_kernel_le hd hA0 hρ u)
  swap
  · intro u hu u' hu' hne
    have hb2 := h2 t ht H hH hHτ u (hmemW u hu) u' (hmemW u' hu') hne (c u) (c u') ρ hρ.le
    have hb1 : ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
        (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1) *
        (closedBall (c u') ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u' t p).1) ≤
        ENNReal.ofReal (C₁ * ρ ^ d) :=
      (lintegral_mono fun p => by
        calc _ ≤ ENNReal.ofReal (shearWeight w t p) *
              (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1) * 1 :=
              mul_le_mul' le_rfl (hG1 p u')
          _ = _ := mul_one _).trans (h1 u (hmemT u hu) t ht (c u) ρ hρ.le)
    have hpos : 0 < |u' - u| ^ d := pow_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) d
    have hle1 : C₁ * ρ ^ d ≤ A := mul_le_mul_of_nonneg_right (le_max_left _ _) hρd
    have hle2 : C₂ * ρ ^ (2 * d) / |u - u'| ^ d ≤ A * ρ ^ d / |u' - u| ^ d := by
      rw [abs_sub_comm u u', two_mul, pow_add, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hρd) hρd)
        hpos.le
    rcases le_total A (A * ρ ^ d / |u' - u| ^ d) with hm | hm
    · simp only [min_eq_left hm]
      exact hb1.trans (ENNReal.ofReal_le_ofReal hle1)
    · simp only [min_eq_right hm]
      exact hb2.trans (ENNReal.ofReal_le_ofReal hle2)
  -- combine
  have hH0 := hH.le
  have e1 : ENNReal.ofReal H * (ENNReal.ofReal H * ENNReal.ofReal (C₁ * ρ ^ d)) =
      ENNReal.ofReal (C₁ * (H ^ 2 * ρ ^ d)) := by
    rw [← ENNReal.ofReal_mul hH0, ← ENNReal.ofReal_mul hH0]; congr 1; ring
  have e2 : ENNReal.ofReal H * ENNReal.ofReal (A * (2 * Real.pi * ρ)) =
      ENNReal.ofReal (Cm * (2 * Real.pi) * (H * ρ ^ (d + 1))) := by
    rw [← ENNReal.ofReal_mul hH0]; congr 1; rw [hA, pow_succ]; ring
  rw [e1] at hone
  rw [e2] at htwo
  have hx : 0 ≤ H ^ 2 * ρ ^ d := by positivity
  have hy : 0 ≤ H * ρ ^ (d + 1) := by positivity
  rcases le_total (H ^ 2 * ρ ^ d) (H * ρ ^ (d + 1)) with hm | hm
  · rw [min_eq_left hm]
    exact hone.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
  · rw [min_eq_right hm]
    exact htwo.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
