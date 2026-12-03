import Mathlib

/-!
# Equi-Lipschitz families with weakly continuous pairings are pointwise continuous

(Support lemma for `hier_smooth_regularity`, time regularity via the weak equation, the corresponding source passage.)
If `g s` are `L`-Lipschitz for `s ∈ S` and `s ↦ ∫ ψ g_s` is continuous on `S` for every smooth
compactly supported `ψ`, then `(s, z) ↦ g s z` is continuous on `S × X`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory Set Filter Topology Metric

theorem continuousOn_uncurry_of_lipschitz_weak {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {S : Set ℝ} {g : ℝ → X → ℝ} {L : ℝ}
    (hL : ∀ s ∈ S, ∀ z z', |g s z - g s z'| ≤ L * ‖z - z'‖)
    (hweak : ∀ ψ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ContinuousOn (fun s => ∫ z, ψ z * g s z ∂μ) S) :
    ContinuousOn (Function.uncurry g) (S ×ˢ univ) := by
  set L' : ℝ := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have hL1 : ∀ s ∈ S, ∀ z z', |g s z - g s z'| ≤ L' * ‖z - z'‖ := fun s hs z z' =>
    (hL s hs z z').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rintro ⟨s₀, z₀⟩ ⟨hs₀, -⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε / (16 * (L' + 1)) with hη
  have hη0 : 0 < η := by positivity
  let f : ContDiffBump z₀ := ⟨η / 2, η, by positivity, by linarith⟩
  set ψ : X → ℝ := f.normed μ with hψ
  have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := f.contDiff_normed
  have hψs : HasCompactSupport ψ := f.hasCompactSupport_normed
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => f.nonneg_normed z
  have hψ1 : ∫ z, ψ z ∂μ = 1 := f.integral_normed
  have hψsupp : ∀ z, ψ z ≠ 0 → z ∈ ball z₀ η := by
    intro z hz
    have : z ∈ Function.support ψ := hz
    rw [hψ, f.support_normed_eq] at this
    exact this
  have hψi : Integrable ψ μ := hψc.continuous.integrable_of_hasCompactSupport hψs
  have hgc : ∀ s ∈ S, Continuous (g s) := fun s hs =>
    (LipschitzWith.of_dist_le_mul (K := L'.toNNReal) fun z z' => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL'0]; exact hL1 s hs z z').continuous
  have hmi : ∀ s ∈ S, Integrable (fun z => ψ z * g s z) μ := fun s hs =>
    (hψc.continuous.mul (hgc s hs)).integrable_of_hasCompactSupport hψs.mul_right
  -- the averaging estimate
  have key : ∀ s ∈ S, ∀ z ∈ ball z₀ η,
      |g s z - ∫ z', ψ z' * g s z' ∂μ| ≤ 2 * L' * η := by
    intro s hs z hz
    have e1 : g s z - ∫ z', ψ z' * g s z' ∂μ = ∫ z', ψ z' * (g s z - g s z') ∂μ := by
      have : ∫ z', ψ z' * (g s z - g s z') ∂μ =
          g s z * ∫ z', ψ z' ∂μ - ∫ z', ψ z' * g s z' ∂μ := by
        simp only [mul_sub]
        rw [integral_sub (hψi.mul_const _) (hmi s hs)]
        simp only [mul_comm (ψ _) (g s z)]
        rw [integral_const_mul]
      rw [this, hψ1, mul_one]
    rw [e1]
    have hb : ∀ z', |ψ z' * (g s z - g s z')| ≤ ψ z' * (2 * L' * η) := by
      intro z'
      rw [abs_mul, abs_of_nonneg (hψ0 z')]
      by_cases h0 : ψ z' = 0
      · simp [h0]
      · refine mul_le_mul_of_nonneg_left ?_ (hψ0 z')
        have hz' := hψsupp z' h0
        have hd : ‖z - z'‖ ≤ 2 * η := by
          have h1 : ‖z - z₀‖ < η := by simpa [dist_eq_norm] using hz
          have h2 : ‖z' - z₀‖ < η := by simpa [dist_eq_norm] using hz'
          calc ‖z - z'‖ = ‖(z - z₀) - (z' - z₀)‖ := by congr 1; abel
            _ ≤ ‖z - z₀‖ + ‖z' - z₀‖ := norm_sub_le _ _
            _ ≤ 2 * η := by linarith
        calc |g s z - g s z'| ≤ L' * ‖z - z'‖ := hL1 s hs z z'
          _ ≤ L' * (2 * η) := mul_le_mul_of_nonneg_left hd hL'0
          _ = 2 * L' * η := by ring
    calc |∫ z', ψ z' * (g s z - g s z') ∂μ|
        ≤ ∫ z', |ψ z' * (g s z - g s z')| ∂μ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z', ψ z' * (2 * L' * η) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hψi.mul_const _) (Eventually.of_forall hb)
      _ = 2 * L' * η := by rw [integral_mul_const, hψ1, one_mul]
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousWithinAt_iff.1 (hweak ψ hψc hψs s₀ hs₀) (ε / 2)
    (by positivity)
  have hLη : 4 * L' * η ≤ ε / 4 := by
    rw [hη]
    have : 4 * L' * (ε / (16 * (L' + 1))) = ε / 4 * (L' / (L' + 1)) := by
      field_simp; ring
    rw [this]
    have h1 : L' / (L' + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  refine ⟨min δ₁ η, lt_min hδ₁ hη0, ?_⟩
  rintro ⟨s, z⟩ ⟨hs, -⟩ hd
  have hd' : dist s s₀ < δ₁ ∧ dist z z₀ < η := by
    have := hd
    rw [Prod.dist_eq] at this
    simp only [lt_min_iff, max_lt_iff] at this
    exact ⟨this.1.1, this.2.2⟩
  have h1 := key s hs z (by simpa using hd'.2)
  have h2 := key s₀ hs₀ z₀ (mem_ball_self hη0)
  have h3 := hcont hs hd'.1
  rw [Real.dist_eq] at h3 ⊢
  simp only [Function.uncurry]
  calc |g s z - g s₀ z₀|
      = |(g s z - ∫ z', ψ z' * g s z' ∂μ) + ((∫ z', ψ z' * g s z' ∂μ) -
          ∫ z', ψ z' * g s₀ z' ∂μ) + ((∫ z', ψ z' * g s₀ z' ∂μ) - g s₀ z₀)| := by
        congr 1; ring
    _ ≤ |g s z - ∫ z', ψ z' * g s z' ∂μ| + |(∫ z', ψ z' * g s z' ∂μ) -
          ∫ z', ψ z' * g s₀ z' ∂μ| + |(∫ z', ψ z' * g s₀ z' ∂μ) - g s₀ z₀| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ < ε := by
        rw [abs_sub_comm (∫ z', ψ z' * g s₀ z' ∂μ) (g s₀ z₀)] at *
        linarith

end TerminalFieldCoulomb.Hierarchy
