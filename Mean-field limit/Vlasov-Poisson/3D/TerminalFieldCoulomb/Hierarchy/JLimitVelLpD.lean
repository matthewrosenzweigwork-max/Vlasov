import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqAbsorbGlue

/-!
# Convergence of the mark constants `D(u) = ‖∇_v w(u)‖_{L^p(σ)}` and of their time integrals
(`hier_j_limit`, barrier branch; the corresponding source passage)

Source (the corresponding source passage): "Thus the normalizers, terminal mass and the bounded test gradients used below pass
to the limit at fixed `N, ζ`." The barrier bound eq:barrier contains
`exp(C N ∫₀ˢ D(u)(κ + b(u)) du)`; this file passes it to the limit.

* `tendsto_velLpD_filter`: `∇_v w_n → ∇_v w` pointwise with a uniform bound gives
  `velLpD p w_n → velLpD p w` (dominated convergence in `∫⁻`, any countably generated filter);
* `continuousOn_velLpD_of_isC12On`: for a `C^{1,2}` mark with bounded `∇_v w`,
  `u ↦ velLpD p (w u)` is continuous on `[0, t]`;
* `tendsto_intervalIntegral_velLpD`: `∫₀ˢ velLpD p (w_j u) (κ + b u) du →
  ∫₀ˢ velLpD p (w u) (κ + b u) du`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-- **`D` passes to the limit** under pointwise convergence of `∇_v w` with a uniform bound. -/
theorem tendsto_velLpD_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ℝ}
    (hp : 0 < p) {wn : ι → Phase1 → ℝ} {w : Phase1 → ℝ} {A : ℝ}
    (hb : ∀ᶠ n in l, ∀ z, velDerivNorm (wn n) z ≤ A)
    (hconv : ∀ z, Tendsto (fun n => velGradVec (wn n) z) l (𝓝 (velGradVec w z))) :
    Tendsto (fun n => velLpD p (wn n)) l (𝓝 (velLpD p w)) := by
  rcases l.eq_or_neBot with hl | hl
  · subst hl; exact tendsto_bot
  have hbw : ∀ z, velDerivNorm w z ≤ A := fun z => by
    rw [← norm_velGradVec]
    exact le_of_tendsto (hconv z).norm (hb.mono fun n hn => by rw [norm_velGradVec]; exact hn z)
  set F : (Phase1 → ℝ) → Phase → ℝ≥0∞ := fun v z =>
    ‖velGradVec v (WithLp.ofLp z)‖ₑ ^ p * ENNReal.ofReal (Comparison.sigmaW z) with hF
  have hFm : ∀ v, Measurable (F v) := fun v =>
    ((measurable_velGradVec_ofLp v).enorm.pow_const p).mul
      Comparison.measurable_sigmaW.ennreal_ofReal
  have hlim : Tendsto (fun n => ∫⁻ z, F (wn n) z) l (𝓝 (∫⁻ z, F w z)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun z => ENNReal.ofReal A ^ p * ENNReal.ofReal (Comparison.sigmaW z))
      (Eventually.of_forall fun n => hFm (wn n)) (hb.mono fun n hn => ae_of_all _ fun z => ?_)
      ?_ (ae_of_all _ fun z => ?_)
    · simp only [hF]
      gcongr
      rw [← ofReal_norm, norm_velGradVec]
      exact ENNReal.ofReal_le_ofReal (hn _)
    · rw [lintegral_const_mul _ Comparison.measurable_sigmaW.ennreal_ofReal]
      exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        integrable_sigmaW.lintegral_lt_top).ne
    · refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
      exact (ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_enorm.tendsto _).comp (hconv _))
  have hfin : ∫⁻ z, F w z ≠ ⊤ := (lintegral_velGrad_lt_top hp hbw).ne
  unfold velLpD
  exact ((ENNReal.tendsto_toReal hfin).comp hlim).rpow_const (Or.inr (by positivity))

/-- **Continuity of `u ↦ D(u)`** on `[0, t]` for a `C^{1,2}` mark with bounded `∇_v w`. -/
theorem continuousOn_velLpD_of_isC12On {p : ℝ} (hp : 0 < p) {t : ℝ} {w : ℝ → Phase1 → ℝ}
    (hw : HRS.IsC12On t univ w) {A : ℝ} (hA : ∀ u ∈ Icc 0 t, ∀ z, velDerivNorm (w u) z ≤ A) :
    ContinuousOn (fun u => velLpD p (w u)) (Icc 0 t) := by
  intro u hu
  refine tendsto_velLpD_filter hp (eventually_nhdsWithin_of_forall hA) fun z => ?_
  have h1 : ContinuousWithinAt (fun r => fderiv ℝ (w r) z) (Icc 0 t) u :=
    (hw.cont_fderiv.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr, mem_univ _⟩) u hu
  exact ((InnerProductSpace.toDual ℝ Space).symm.continuous.tendsto _).comp
    (((ContinuousLinearMap.compL ℝ Space Phase1 ℝ).flip
      (ContinuousLinearMap.inr ℝ Space Space)).continuous.tendsto _ |>.comp h1)

/-- **The time integrals in eq:barrier pass to the limit** (the corresponding source passage). -/
theorem tendsto_intervalIntegral_velLpD {p : ℝ} (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s)
    {wj : ℕ → ℝ → Phase1 → ℝ} {w : ℝ → Phase1 → ℝ} {A : ℝ}
    (hmeas : ∀ j, AEStronglyMeasurable (fun u => velLpD p (wj j u)) (volume.restrict (Ioc 0 s)))
    (hb : ∀ j, ∀ u ∈ Icc 0 s, ∀ z, velDerivNorm (wj j u) z ≤ A)
    (hconv : ∀ u ∈ Icc 0 s, ∀ z, Tendsto (fun j => velGradVec (wj j u) z) atTop
      (𝓝 (velGradVec (w u) z)))
    {κ : ℝ} (hκ : 0 ≤ κ) {b : ℝ → ℝ} (hb0 : ∀ u, 0 ≤ b u) (hbc : Continuous b) :
    Tendsto (fun j => ∫ u in (0 : ℝ)..s, velLpD p (wj j u) * (κ + b u)) atTop
      (𝓝 (∫ u in (0 : ℝ)..s, velLpD p (w u) * (κ + b u))) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ((norm_velGradVec _ _).symm ▸ hb 0 0 ⟨le_rfl, hs⟩ 0)
  set D : ℝ := (∫⁻ z : Phase, ENNReal.ofReal A ^ p *
    ENNReal.ofReal (Comparison.sigmaW z)).toReal ^ (1 / p) with hD
  have hDb : ∀ j, ∀ u ∈ Icc 0 s, velLpD p (wj j u) ≤ D := by
    intro j u hu
    unfold velLpD
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
    refine ENNReal.toReal_mono ?_ (lintegral_mono fun z => ?_)
    · rw [lintegral_const_mul _ Comparison.measurable_sigmaW.ennreal_ofReal]
      exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        integrable_sigmaW.lintegral_lt_top).ne
    · gcongr
      rw [← ofReal_norm, norm_velGradVec]
      exact ENNReal.ofReal_le_ofReal (hb j u hu _)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun u => D * (κ + b u)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun j => ?_
    rw [uIoc_of_le hs]
    exact (hmeas j).mul ((continuous_const.add hbc).aestronglyMeasurable)
  · refine Eventually.of_forall fun j => ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le hs] at hu
    have hu' : u ∈ Icc 0 s := Ioc_subset_Icc_self hu
    rw [norm_mul, Real.norm_of_nonneg (velLpD_nonneg _ _),
      Real.norm_of_nonneg (by linarith [hb0 u])]
    exact mul_le_mul_of_nonneg_right (hDb j u hu') (by linarith [hb0 u])
  · exact (continuous_const.mul (continuous_const.add hbc)).intervalIntegrable _ _
  · refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le hs] at hu
    have hu' : u ∈ Icc 0 s := Ioc_subset_Icc_self hu
    exact (tendsto_velLpD_filter hp (Eventually.of_forall (hb · u hu'))
      (hconv u hu')).mul_const _

end TerminalFieldCoulomb.Hierarchy
