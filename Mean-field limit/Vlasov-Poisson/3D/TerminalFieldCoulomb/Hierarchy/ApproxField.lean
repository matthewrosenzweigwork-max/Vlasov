import Mathlib
import TerminalFieldCoulomb.Prescribed.MollifyVP

/-!
# Uniform convergence of the mollified prescribed field (supporting estimate `approx_convergence`, field
input; manuscript the corresponding source passage, the corresponding source passage; advisories A6, A19)

Source (the corresponding source passage). "For the calculation at fixed `N, ζ` use `E_j` throughout (eq:aux) and in the
prescribed tests". (the corresponding source passage) "The prescribed flows and their first variations converge as well,
since `E_j, D_xE_j` converge uniformly and `D_xE` is uniformly continuous."

Formal content.
* `IsMollifierSeq ρ`: `ρ j` is a `C¹`, compactly supported probability density on `ℝ³` whose
  support shrinks to the origin as `j → ∞` (the source's spatial mollifiers);
  `exists_isMollifierSeq`: smooth such sequences exist (normed bump functions on `B(0, 1/(j+1))`).
* `tendstoUniformlyOn_mollify`: if `G(r, ·)` is continuous and uniformly continuous in space,
  uniformly for `r ∈ S`, then `∫ ρ_j(y) G(r, x - y) dy → G(r, x)` uniformly on `S × ℝ³`. The
  target space is any Banach space, so the same lemma serves `E` and `D_x E`.
* `approx_field_convergence`: the instance at the source's prescribed field, the VP field
  `E = K * ρ_f` time-clamped outside `[0, T]` (`clampField 1 f T`, advisory A4). There are a
  spatial derivative `DE`, uniform bounds `M ≥ sup|E|`, `B ≥ sup|D_xE|`, `D_xE` is uniformly
  continuous in space uniformly in time (from `vp_regularity`; the clamp only reparametrizes
  time), and for every mollifier sequence `ρ`, `E_j = spaceMollify (ρ j) E` is a `C¹` space field
  with derivative `D_xE_j = spaceMollifyDeriv (ρ j) DE`, the same bounds `M, B`, and
  `E_j → E`, `D_xE_j → D_xE` uniformly on all of `ℝ × ℝ³` (in particular on `[0, T] × ℝ³`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey
open scoped ContDiff

/-- A sequence of spatial mollifiers: `C¹`, compactly supported, nonnegative, unit mass, with
support shrinking to the origin. -/
structure IsMollifierSeq (ρ : ℕ → Space → ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ 1 (ρ j)
  hasCompactSupport : ∀ j, HasCompactSupport (ρ j)
  nonneg : ∀ j y, 0 ≤ ρ j y
  integral_eq_one : ∀ j, ∫ y, ρ j y = 1
  support_shrink : ∀ δ > 0, ∀ᶠ j in atTop, ∀ y, ρ j y ≠ 0 → ‖y‖ < δ

/-- Smooth mollifier sequences exist. -/
theorem exists_isMollifierSeq :
    ∃ ρ : ℕ → Space → ℝ, IsMollifierSeq ρ ∧ ∀ j, ContDiff ℝ ∞ (ρ j) := by
  let φ : ℕ → ContDiffBump (0 : Space) := fun j =>
    ⟨1 / (2 * ((j : ℝ) + 1)), 1 / ((j : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith⟩
  refine ⟨fun j => (φ j).normed volume, ⟨fun j => (φ j).contDiff_normed,
    fun j => (φ j).hasCompactSupport_normed, fun j y => (φ j).nonneg_normed y,
    fun j => (φ j).integral_normed, fun δ hδ => ?_⟩, fun j => (φ j).contDiff_normed (n := ⊤)⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hδ)
  filter_upwards [h] with j hj y hy
  have hy' : y ∈ Function.support ((φ j).normed volume) := hy
  rw [(φ j).support_normed_eq, mem_ball_zero_iff] at hy'
  exact hy'.trans hj

theorem IsMollifierSeq.integrable {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ) (j : ℕ) :
    Integrable (ρ j) :=
  (hρ.contDiff j).continuous.integrable_of_hasCompactSupport (hρ.hasCompactSupport j)

/-- **Uniform convergence of mollifications** of a field that is uniformly continuous in space,
uniformly for `r ∈ S`. -/
theorem tendstoUniformlyOn_mollify {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ) {G : ℝ → Space → V}
    {S : Set ℝ} (hG : ∀ r, Continuous (G r))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ S, ∀ x x', dist x x' < δ → ‖G r x - G r x'‖ < ε) :
    TendstoUniformlyOn (fun j (p : ℝ × Space) => ∫ y, ρ j y • G p.1 (p.2 - y)) (uncurry G)
      atTop (S ×ˢ univ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := huc (ε / 2) (half_pos hε)
  filter_upwards [hρ.support_shrink δ hδ] with j hj p hp
  have hρc := (hρ.contDiff j).continuous
  have hint : Integrable (fun y => ρ j y • G p.1 (p.2 - y)) :=
    (hρc.smul ((hG p.1).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hρ.hasCompactSupport j).smul_right
  have hconst : ∫ y, ρ j y • G p.1 p.2 = G p.1 p.2 := by
    rw [integral_smul_const, hρ.integral_eq_one j, one_smul]
  have hcint : Integrable (fun y => ρ j y • G p.1 p.2) := (hρ.integrable j).smul_const _
  have hbound : ∀ y, ‖ρ j y • (G p.1 p.2 - G p.1 (p.2 - y))‖ ≤ ρ j y * (ε / 2) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg j y)]
    by_cases h0 : ρ j y = 0
    · rw [h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (hρ.nonneg j y)
      refine (hu p.1 hp.1 p.2 (p.2 - y) ?_).le
      rw [dist_eq_norm, sub_sub_cancel]
      exact hj y h0
  rw [dist_eq_norm, uncurry_apply_pair, ← hconst, ← integral_sub hcint hint]
  simp_rw [← smul_sub]
  calc ‖∫ y, ρ j y • (G p.1 p.2 - G p.1 (p.2 - y))‖ ≤ ∫ y, ρ j y * (ε / 2) :=
        norm_integral_le_of_norm_le ((hρ.integrable j).mul_const _) (ae_of_all _ hbound)
    _ = ε / 2 := by rw [integral_mul_const, hρ.integral_eq_one j, one_mul]
    _ < ε := half_lt_self hε

/-- **`E_j → E` and `D_xE_j → D_xE` uniformly** for the source's prescribed field (the VP field,
time-clamped outside `[0, T]`), for every mollifier sequence. -/
theorem approx_field_convergence {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ (DE : ℝ → Space → Space →L[ℝ] Space) (M B : ℝ), 0 ≤ M ∧ 0 ≤ B ∧
      IsC1SpaceField (clampField 1 f T) DE ∧ (∀ r x, ‖clampField 1 f T r x‖ ≤ M) ∧
      (∀ r x, ‖DE r x‖ ≤ B) ∧ (∀ r ∈ Icc 0 T, ∀ x, clampField 1 f T r x = coulombField f r x) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε) ∧
      ∀ ρ : ℕ → Space → ℝ, IsMollifierSeq ρ →
        (∀ j, IsC1SpaceField (spaceMollify (ρ j) (clampField 1 f T)) (spaceMollifyDeriv (ρ j) DE) ∧
          (∀ r x, ‖spaceMollify (ρ j) (clampField 1 f T) r x‖ ≤ M) ∧
          (∀ r x, ‖spaceMollifyDeriv (ρ j) DE r x‖ ≤ B)) ∧
        TendstoUniformly (fun j (p : ℝ × Space) => spaceMollify (ρ j) (clampField 1 f T) p.1 p.2)
          (uncurry (clampField 1 f T)) atTop ∧
        TendstoUniformly (fun j (p : ℝ × Space) => spaceMollifyDeriv (ρ j) DE p.1 p.2)
          (uncurry DE) atTop := by
  obtain ⟨DE, M, B, hM0, hB0, hDE, hM, hB, heq, hmol⟩ := vpField_mollify_C2 hT hf hfs
  obtain ⟨-, -, ⟨DEv, hDEv, -, -, hucv⟩, -⟩ := vp_regularity hT hf hfs
  -- `DE r = DEv (clamp r)`: uniqueness of the derivative
  have hclamp : ∀ r x, DE r x = DEv (max 0 (min T r)) x := by
    intro r x
    have hfun : clampField 1 f T r = coulombField f (max 0 (min T r)) := by
      funext y; simp only [clampField, one_smul]
    have h2 := hDEv _ (clamp_mem hT r) x
    rw [← hfun] at h2
    exact (hDE.hasFDerivAt r x).unique h2
  have huc : ∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hucv ε hε
    exact ⟨δ, hδ, fun r x x' hxx' => by
      rw [hclamp r x, hclamp r x']; exact h _ (clamp_mem hT r) x x' hxx'⟩
  have hEc : ∀ r, Continuous (clampField 1 f T r) := fun r =>
    hDE.continuous.comp (continuous_const.prodMk continuous_id)
  have hDEc : ∀ r, Continuous (DE r) := fun r =>
    hDE.continuous_deriv.comp (continuous_const.prodMk continuous_id)
  -- `E(r, ·)` is `B`-Lipschitz, hence uniformly continuous uniformly in `r`
  have hlip : ∀ r x x', ‖clampField 1 f T r x - clampField 1 f T r x'‖ ≤ B * ‖x - x'‖ :=
    fun r x x' => convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (hDE.hasFDerivAt r y).hasFDerivWithinAt) (fun y _ => hB r y) trivial trivial
  have hucE : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ (univ : Set ℝ), ∀ x x', dist x x' < δ →
      ‖clampField 1 f T r x - clampField 1 f T r x'‖ < ε := by
    intro ε hε
    refine ⟨ε / (B + 1), by positivity, fun r _ x x' hxx' => ?_⟩
    rw [dist_eq_norm] at hxx'
    calc _ ≤ B * ‖x - x'‖ := hlip r x x'
      _ ≤ (B + 1) * ‖x - x'‖ := by nlinarith [norm_nonneg (x - x')]
      _ < (B + 1) * (ε / (B + 1)) := by gcongr
      _ = ε := by field_simp
  refine ⟨DE, M, B, hM0, hB0, hDE, hM, hB, heq, huc, fun ρ hρ => ⟨fun j => ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := hmol (ρ j) (hρ.contDiff j) (hρ.hasCompactSupport j)
      (hρ.nonneg j) (hρ.integral_eq_one j)
    exact ⟨h1, h2, h3⟩
  · rw [← tendstoUniformlyOn_univ, ← univ_prod_univ]
    exact tendstoUniformlyOn_mollify hρ hEc hucE
  · have : CompleteSpace (Space →L[ℝ] Space) := FiniteDimensional.complete ℝ _
    rw [← tendstoUniformlyOn_univ, ← univ_prod_univ]
    exact tendstoUniformlyOn_mollify hρ hDEc fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := huc ε hε
      exact ⟨δ, hδ, fun r _ => h r⟩

end TerminalFieldCoulomb.Hierarchy
