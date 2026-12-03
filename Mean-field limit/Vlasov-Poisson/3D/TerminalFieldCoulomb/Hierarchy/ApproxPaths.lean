import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Glassey.Classical.Flow

/-!
# Stability of additive-noise path solutions under drift perturbation (supporting estimate
`approx_convergence`, second clause; manuscript the corresponding source passage)

Source (the corresponding source passage). "From a common initial point and noise, the regularized auxiliary paths converge
uniformly by Gronwall."

Formal content (general HRS path layer, any Banach phase space).
* `norm_sub_le_of_isPathSolution`: two pathwise solutions `y, y'` of
  `y = y₀ + ∫₀ᵗ b(s, y) ds + ∑ₖ wᵏ σₖ`, `y' = y₀ + ∫₀ᵗ b'(s, y') ds + ∑ₖ wᵏ σₖ` (same initial
  point, same noise path), alive on `[0, T]`, with jointly continuous drifts, `b(s, ·)`
  `L`-Lipschitz for `s ∈ [0, T]` and `‖b'(s, y'(s)) − b(s, y'(s))‖ ≤ ε` along `y'`, satisfy
  `‖y'(t) − y(t)‖ ≤ ε T e^{L T}` on `[0, T]` (Grönwall for `y' − y`, the noise cancels).
* `tendstoUniformlyOn_of_isPathSolution`: if drifts `b_j` are uniformly `ε_j`-close to `b` along
  their own paths with `ε_j → 0`, the paths converge uniformly on `[0, T]`. Only the limit drift
  needs the Lipschitz bound, so no uniformity of the regularizations' Lipschitz constants is used.
The instantiation at the regularized auxiliary system (`E_j`, ζ-regularized kernel) is left to the
consumer: it needs `sup |E_j − E| → 0` on `[0, T]` (A19, not supplied here).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι]

/-- **Grönwall stability** of additive-noise path solutions. -/
theorem norm_sub_le_of_isPathSolution {b b' : ℝ → E → E} (hbc : Continuous (uncurry b))
    (hb'c : Continuous (uncurry b')) {σ : ι → E} {w : ℝ≥0 → ι → ℝ} {y₀ : E}
    {τ τ' : WithTop ℝ} {y y' : ℝ → E} (hy : HRS.IsPathSolution b σ w y₀ τ y)
    (hy' : HRS.IsPathSolution b' σ w y₀ τ' y') {T : ℝ} (hT : 0 ≤ T)
    (hTτ : (T : WithTop ℝ) < τ) (hTτ' : (T : WithTop ℝ) < τ') {L ε : ℝ} (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hLip : ∀ s ∈ Icc 0 T, ∀ u v, ‖b s u - b s v‖ ≤ L * ‖u - v‖)
    (hclose : ∀ s ∈ Icc 0 T, ‖b' s (y' s) - b s (y' s)‖ ≤ ε) :
    ∀ t ∈ Icc 0 T, ‖y' t - y t‖ ≤ ε * T * Real.exp (L * T) := by
  obtain ⟨hyc, -, -⟩ := hy.2 T hT hTτ
  obtain ⟨hy'c, -, -⟩ := hy'.2 T hT hTτ'
  set g : ℝ → E := fun s => b' s (y' s) - b s (y s) with hgdef
  have hgc : ContinuousOn g (Icc 0 T) := by
    have h1 : ContinuousOn (fun s => b' s (y' s)) (Icc 0 T) :=
      hb'c.comp_continuousOn (continuousOn_id.prodMk hy'c)
    have h2 : ContinuousOn (fun s => b s (y s)) (Icc 0 T) :=
      hbc.comp_continuousOn (continuousOn_id.prodMk hyc)
    exact h1.sub h2
  set G : ℝ → E := fun s => g (projIcc 0 T hT s) with hGdef
  have hGc : Continuous G :=
    hgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => (projIcc 0 T hT s).2
  have hGg : ∀ s ∈ Icc 0 T, G s = g s := fun s hs => by
    simp only [hGdef, projIcc_of_mem hT hs]
  -- the difference is the integral of `g`
  have hdiff : ∀ t ∈ Icc 0 T, y' t - y t = ∫ s in (0 : ℝ)..t, G s := by
    intro t ht
    have hτt : (t : WithTop ℝ) < τ := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hTτ
    have hτt' : (t : WithTop ℝ) < τ' := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hTτ'
    obtain ⟨-, hi, he⟩ := hy.2 t ht.1 hτt
    obtain ⟨-, hi', he'⟩ := hy'.2 t ht.1 hτt'
    rw [he, he', intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    rw [setIntegral_congr_fun measurableSet_Icc (fun s hs => hGg s (hsub hs)),
      integral_sub hi' hi]
    abel
  set γ : ℝ → E := fun t => ∫ s in (0 : ℝ)..t, G s with hγdef
  have hγd : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (G t) (Icc 0 T) t := fun t _ =>
    (intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 t)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt).hasDerivWithinAt
  have hb : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ L * ‖γ t‖ + ε := by
    intro t ht
    rw [hGg t ht, show γ t = y' t - y t from (hdiff t ht).symm]
    have e : g t = (b' t (y' t) - b t (y' t)) + (b t (y' t) - b t (y t)) := by
      simp only [hgdef]; abel
    rw [e]
    calc ‖(b' t (y' t) - b t (y' t)) + (b t (y' t) - b t (y t))‖
        ≤ ‖b' t (y' t) - b t (y' t)‖ + ‖b t (y' t) - b t (y t)‖ := norm_add_le _ _
      _ ≤ ε + L * ‖y' t - y t‖ := add_le_add (hclose t ht) (hLip t ht _ _)
      _ = L * ‖y' t - y t‖ + ε := add_comm _ _
  have h0 : ‖γ 0‖ ≤ 0 := by simp [hγdef]
  intro t ht
  have hg := Glassey.norm_le_gronwallBound_Icc (left_mem_Icc.2 hT) hγd h0 hb t ht
  rw [sub_zero, abs_of_nonneg ht.1, show γ t = y' t - y t from (hdiff t ht).symm] at hg
  have hg2 := hg.trans (Glassey.gronwallBound_le_mul_exp hε hL)
  have h3 : (0 + ε * t) * Real.exp (L * t) ≤ ε * T * Real.exp (L * T) := by
    rw [zero_add]
    have : Real.exp (L * t) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL)
    have : ε * t ≤ ε * T := mul_le_mul_of_nonneg_left ht.2 hε
    gcongr
  exact hg2.trans h3

/-- **Uniform convergence of the regularized paths** (the corresponding source passage): drifts `b_j` that are `ε_j`-close to
`b` along their own paths on `[0, T]`, `ε_j → 0`, from a common initial point and noise. -/
theorem tendstoUniformlyOn_of_isPathSolution {b : ℝ → E → E} {bj : ℕ → ℝ → E → E}
    (hbc : Continuous (uncurry b)) (hbjc : ∀ j, Continuous (uncurry (bj j))) {σ : ι → E}
    {w : ℝ≥0 → ι → ℝ} {y₀ : E} {τ : WithTop ℝ} {τj : ℕ → WithTop ℝ} {y : ℝ → E}
    {yj : ℕ → ℝ → E} (hy : HRS.IsPathSolution b σ w y₀ τ y)
    (hyj : ∀ j, HRS.IsPathSolution (bj j) σ w y₀ (τj j) (yj j)) {T : ℝ} (hT : 0 ≤ T)
    (hTτ : (T : WithTop ℝ) < τ) (hTτj : ∀ j, (T : WithTop ℝ) < τj j) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Icc 0 T, ∀ u v, ‖b s u - b s v‖ ≤ L * ‖u - v‖) {ε : ℕ → ℝ}
    (hε0 : ∀ j, 0 ≤ ε j) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ j, ∀ s ∈ Icc 0 T, ‖bj j s (yj j s) - b s (yj j s)‖ ≤ ε j) :
    TendstoUniformlyOn yj y atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hK : 0 < T * Real.exp (L * T) + 1 := by positivity
  have hev := hε.eventually (gt_mem_nhds (div_pos hδ hK))
  filter_upwards [hev] with j hj t ht
  have h := norm_sub_le_of_isPathSolution hbc (hbjc j) hy (hyj j) hT hTτ (hTτj j) hL (hε0 j)
    hLip (hclose j) t ht
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖yj j t - y t‖ ≤ ε j * T * Real.exp (L * T) := h
    _ ≤ ε j * (T * Real.exp (L * T) + 1) := by nlinarith [hε0 j]
    _ < δ := by rw [lt_div_iff₀ hK] at hj; linarith
