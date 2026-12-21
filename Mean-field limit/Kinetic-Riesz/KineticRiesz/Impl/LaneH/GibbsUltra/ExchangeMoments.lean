module

public import KineticRiesz.Impl.LaneH.GibbsUltra.MeanTest

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

theorem integral_one_exch {d N : ℕ} (hN : 1 ≤ N) {P : Measure (Config d N)}
    (hP : IsSymmetric P) {g : Phase d → ℝ} (hgm : Measurable g) (i : Fin N) :
    ∫ Z, g (Z i) ∂P = ∫ W, g (W 0) ∂(margLE 1 hN P) := by
  have hF : Measurable fun W : Config d 1 => g (W 0) := hgm.comp (measurable_pi_apply 0)
  rw [integral_margLE hN P hF]
  exact integral_comp_eq_of_isSymmetric hP hF
    (f := fun _ => i) (fun _ _ _ => Subsingleton.elim _ _) (Fin.castLE_injective hN)

theorem integral_one_prod {d : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    {g : Phase d → ℝ} (hgm : Measurable g) :
    ∫ W, g (W 0) ∂(prodLaw f₀ 1) = ∫ z, g z ∂(densMeas f₀) := by
  have := KineticRiesz.Impl.LaneF.restore_densMeas_isProb hf
  have h := Measure.pi_map_eval (μ := fun _ : Fin 1 => densMeas f₀) (0 : Fin 1)
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hgm.aestronglyMeasurable,
    show (prodLaw f₀ 1).map (fun W => W 0) = densMeas f₀ from h]

/-- Each one-label term has exactly the physical coefficient (1/2) after summing. -/
theorem one_expectation {d N : ℕ} (hN : 1 ≤ N) {P : Measure (Config d N)}
    (hP : IsSymmetric P) {g : Phase d → ℝ} (hgm : Measurable g)
    (hgi : ∀ i : Fin N, Integrable (fun Z : Config d N => g (Z i)) P) :
    ∫ Z, (2 * (N : ℝ))⁻¹ * ∑ i, g (Z i) ∂P =
      (∫ W, g (W 0) ∂(margLE 1 hN P)) / 2 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hgi i]
  simp_rw [integral_one_exch hN hP hgm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The average over distinct pairs keeps its exact finite-`N` coefficient. -/
theorem pair_expectation {d N : ℕ} (hN : 2 ≤ N) {P : Measure (Config d N)}
    (hP : IsSymmetric P) {g : Phase d × Phase d → ℝ} (hgm : Measurable g)
    (hgi : ∀ i j : Fin N, i < j → Integrable (fun Z : Config d N => g (Z i, Z j)) P) :
    ∫ Z, ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p => p.1 < p.2), g (Z p.1, Z p.2) ∂P =
      ((N : ℝ) - 1) / (2 * (N : ℝ)) * ∫ W, g (W 0, W 1) ∂(margLE 2 hN P) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2) with hS
  rw [integral_const_mul, integral_finsetSum _ fun p hp => hgi p.1 p.2 (Finset.mem_filter.1 hp).2]
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, ∫ Z, g (Z p.1, Z p.2) ∂P
      = ((N : ℝ) ^ 2)⁻¹ * ∑ _p ∈ S, ∫ W, g (W 0, W 1) ∂(margLE 2 hN P) := by
        congr 1
        exact Finset.sum_congr rfl fun p hp => integral_pair_exch hN hP hgm
          (Finset.mem_filter.1 hp).2.ne
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hS, card_pairs_lt]
      field_simp

theorem tendsto_pair_factor :
    Tendsto (fun N : ℕ => ((N : ℝ) - 1) / (2 * (N : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (1 - (N : ℝ)⁻¹) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hi).div_const 2
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Lower-limit argument for the first and second projection of the same exchangeable law.
Approximation only on the limit law is enough: the truncated tests lie below the observed moment. -/
theorem eventually_gt_projected_lower {d k : ℕ} {f₀ : Phase d → ℝ}
    [IsProbabilityMeasure (densMeas f₀)] (Q : (N : ℕ) → Measure (Config d N))
    [∀ N, IsProbabilityMeasure (Q N)] (hinit : KineticRiesz.LaneH.InitEntropyCond f₀ Q)
    (hk : 1 ≤ k) {g : Config d k → ℝ} (hgm : Measurable g)
    (hgi : Integrable g (prodLaw f₀ k)) (hg0 : ∀ W, 0 ≤ g W)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 (1 / 2 : ℝ)))
    {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, ∀ᶠ N in atTop,
      a N * (∫ W, min (g W) (j : ℝ) ∂(projection f₀ Q k N)) ≤ u N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (∫ W, g W ∂(prodLaw f₀ k)) / 2 - ε < u N := by
  have hL := (tendsto_integral_clip hgm hgi hg0).div_const 2
  have he : (∫ W, g W ∂(prodLaw f₀ k)) / 2 - ε / 2 <
      (∫ W, g W ∂(prodLaw f₀ k)) / 2 := by linarith
  obtain ⟨j, hj⟩ := (hL.eventually (lt_mem_nhds he)).exists
  have htest := tendsto_projected_test Q hinit hk (hgm.min measurable_const)
    (Nat.cast_nonneg j) (fun W => by
      rw [abs_of_nonneg (le_min (hg0 W) (Nat.cast_nonneg _))]
      exact min_le_right _ _)
  have hval : (∫ W, g W ∂(prodLaw f₀ k)) / 2 - ε <
      1 / 2 * ∫ W, min (g W) (j : ℝ) ∂(prodLaw f₀ k) := by linarith
  filter_upwards [hu j, (ha.mul htest).eventually (lt_mem_nhds hval)] with N h1 h2
  exact h2.trans_le h1

end KineticRiesz.Impl.LaneH.GibbsUltra
