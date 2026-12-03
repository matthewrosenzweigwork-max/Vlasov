import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaAux

/-!
# Convergence of the inverse path maps as `j → ∞` (`hier_j_limit`, edge
`approx_convergence`; the corresponding source passage)

Source (the corresponding source passage): "From a common initial point and noise, the regularized auxiliary paths converge
uniformly by Gronwall."

* `norm_sub_le_exp_of_isPathSolution_same`: two-sided Grönwall for two path solutions of one
  drift with the same noise; in particular the flow-Lipschitz lower bound
  `‖y₀ − y₀'‖ ≤ e^{L t} ‖Φ_t y₀ − Φ_t y₀'‖`.
* `tendsto_flowInv_zetaAux`, `tendsto_pathInv_zetaAux`: `Ψ_j(s, ω) z → Ψ(s, ω) z` when
  `E_j → E` uniformly on `[0, T] × ℝ³` with a `j`-uniform Lipschitz constant of `E_j(t, ·)`
  (the `hΨ` input of `tendsto_auxDens`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι]

/-- **Two-sided Grönwall for the difference of two path solutions of the same drift** (same
noise, different initial points): `‖y(s) − y'(s)‖ ≤ ‖y(t) − y'(t)‖ e^{L |s − t|}` on `[0, T]`.
At `s = 0` this is the flow-Lipschitz lower bound `‖y₀ − y₀'‖ ≤ e^{L t} ‖Φ_t y₀ − Φ_t y₀'‖`. -/
theorem norm_sub_le_exp_of_isPathSolution_same {b : ℝ → E → E} (hbc : Continuous (uncurry b))
    {σ : ι → E} {w : ℝ≥0 → ι → ℝ} {y₀ y₀' : E} {τ τ' : WithTop ℝ} {y y' : ℝ → E}
    (hy : HRS.IsPathSolution b σ w y₀ τ y) (hy' : HRS.IsPathSolution b σ w y₀' τ' y') {T : ℝ}
    (hT : 0 ≤ T) (hTτ : (T : WithTop ℝ) < τ) (hTτ' : (T : WithTop ℝ) < τ') {L : ℝ}
    (hLip : ∀ s ∈ Icc 0 T, ∀ u v, ‖b s u - b s v‖ ≤ L * ‖u - v‖) :
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ‖y s - y' s‖ ≤ ‖y t - y' t‖ * Real.exp (L * |s - t|) := by
  obtain ⟨hyc, -, -⟩ := hy.2 T hT hTτ
  obtain ⟨hy'c, -, -⟩ := hy'.2 T hT hTτ'
  set g : ℝ → E := fun s => b s (y s) - b s (y' s) with hgdef
  have hgc : ContinuousOn g (Icc 0 T) := by
    have h1 : ContinuousOn (fun s => b s (y s)) (Icc 0 T) :=
      hbc.comp_continuousOn (continuousOn_id.prodMk hyc)
    have h2 : ContinuousOn (fun s => b s (y' s)) (Icc 0 T) :=
      hbc.comp_continuousOn (continuousOn_id.prodMk hy'c)
    exact h1.sub h2
  set G : ℝ → E := fun s => g (projIcc 0 T hT s) with hGdef
  have hGc : Continuous G :=
    hgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s =>
      (projIcc 0 T hT s).2
  have hGg : ∀ s ∈ Icc 0 T, G s = g s := fun s hs => by
    simp only [hGdef, projIcc_of_mem hT hs]
  set γ : ℝ → E := fun t => (y₀ - y₀') + ∫ s in (0 : ℝ)..t, G s with hγdef
  have hdiff : ∀ t ∈ Icc 0 T, y t - y' t = γ t := by
    intro t ht
    have hτt : (t : WithTop ℝ) < τ := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hTτ
    have hτt' : (t : WithTop ℝ) < τ' := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hTτ'
    obtain ⟨-, hi, he⟩ := hy.2 t ht.1 hτt
    obtain ⟨-, hi', he'⟩ := hy'.2 t ht.1 hτt'
    rw [he, he', hγdef]
    simp only
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    rw [setIntegral_congr_fun measurableSet_Icc (fun s hs => hGg s (hsub hs)),
      integral_sub hi hi']
    abel
  have hγd : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (G t) (Icc 0 T) t := fun t _ =>
    ((intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 t)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt).const_add _).hasDerivWithinAt
  have hb : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ L * ‖γ t‖ + 0 := by
    intro t ht
    rw [hGg t ht, ← hdiff t ht, add_zero]
    exact hLip t ht _ _
  intro t ht s hs
  have hg := Glassey.norm_le_gronwallBound_Icc ht hγd le_rfl hb s hs
  rw [gronwallBound_ε0, ← hdiff s hs, ← hdiff t ht] at hg
  exact hg

end General

open TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Convergence of the inverse flow maps** (the corresponding source passage): if `E_j → E` uniformly on `[0, T] × ℝ³` and
the `E_j(t, ·)` are Lipschitz with a constant `K_E` independent of `j`, then for any inverses
`Φ, Φ_j` of the time-`t` flow maps of the ζ-regularized auxiliary systems (`t ∈ [0, T]`, common
continuous noise path), `Φ_j z → Φ z` for every `z`. Proof: with `x = Φ z`, `x_j = Φ_j z`, the
flow-Lipschitz lower bound for the `j`-th flow (`L` uniform in `j`) gives
`‖x_j − x‖ ≤ e^{L t} ‖z − Φ_t^j x‖ = e^{L t} ‖Φ_t x − Φ_t^j x‖ → 0` by forward convergence. -/
theorem tendsto_flowInv_zetaAux (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {Ej : ℕ → ℝ → Space → Space}
    (hEj : ∀ j, IsLipSpaceField (Ej j)) {T : ℝ} (hT : 0 ≤ T) {KE : ℝ≥0}
    (hKE : ∀ j, ∀ t ∈ Icc 0 T, LipschitzWith KE (Ej j t))
    (hconv : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    {N : ℕ} {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {Φ : PS N ≃ₜ PS N} {Φj : ℕ → PS N ≃ₜ PS N}
    (hΦ : ∀ y, Φ (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) = y)
    (hΦj : ∀ j y, Φj j (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (Ej j) N) (noiseVec N ν) w y t) = y)
    (z : PS N) : Tendsto (fun j => Φj j z) atTop (𝓝 (Φ z)) := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_zetaAuxDrift hψ hξ hζ ha N
  set Y : PS N → ℝ → PS N := HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w
    with hYdef
  set Yj : ℕ → PS N → ℝ → PS N := fun j =>
    HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (Ej j) N) (noiseVec N ν) w with hYjdef
  have hYs : ∀ y, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y ⊤ (Y y) :=
    fun y => HRS.isPathSolution_picardLim _
      (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) _ hw hw0 y
  have hYjs : ∀ j y, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b (Ej j) N) (noiseVec N ν) w y ⊤
      (Yj j y) := fun j y => HRS.isPathSolution_picardLim _
    (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos (hEj j) N) _ hw hw0 y
  set x := Φ z
  have hx : Y x t = z := Φ.injective (by rw [hΦ])
  have hxj : ∀ j, Yj j (Φj j z) t = z := fun j => (Φj j).injective (by rw [hΦj])
  -- forward convergence at the single point `x`
  have hfw : Tendsto (fun j => Yj j x t) atTop (𝓝 z) := by
    have h := zeta_aux_paths_tendsto hψ hξ hζ ha hb hbpos hE (fun j => (hEj j).continuous) hT
      hconv (hYs x) (fun j => hYjs j x) (WithTop.coe_lt_top T) (fun _ => WithTop.coe_lt_top T)
    rw [← hx]; exact h.tendsto_at ht
  -- flow-Lipschitz lower bound, uniform in `j`
  have hLip : ∀ j, ∀ s ∈ Icc 0 T, ∀ u v, ‖zetaAuxDrift ψ ξ ζ a b (Ej j) N s u -
      zetaAuxDrift ψ ξ ζ a b (Ej j) N s v‖ ≤ (C KE : ℝ) * ‖u - v‖ := fun j s hs u v => by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hC b (Ej j) s KE (hbpos s) (hKE j s hs)).dist_le_mul u v
  have hrev : ∀ j, ‖Φj j z - x‖ ≤ ‖z - Yj j x t‖ * Real.exp (C KE * t) := fun j => by
    have h := norm_sub_le_exp_of_isPathSolution_same
      (continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos (hEj j).continuous N) (hYjs j (Φj j z))
      (hYjs j x) hT (WithTop.coe_lt_top T) (WithTop.coe_lt_top T) (hLip j) t ht 0
      ⟨le_rfl, hT⟩
    rw [(hYjs j _).1, (hYjs j _).1, hxj j, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) hrev ?_
  have h0 : Tendsto (fun j => ‖z - Yj j x t‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hfw)
    simpa only [norm_sub_rev] using this
  simpa using h0.mul_const (Real.exp (C KE * t))

/-- **Convergence of the inverse path maps** `Ψ_j(s, ω) z → Ψ(s, ω) z` (the corresponding source passage), in the form
produced by `lem_comparison_GL_full_unif` and consumed by `tendsto_auxDens`: for every noise
`ω` with a continuous path started at `0`, every `s ∈ [0, T]` and every `z`. -/
theorem tendsto_pathInv_zetaAux {Ω : Type*} (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {Ej : ℕ → ℝ → Space → Space}
    (hEj : ∀ j, IsLipSpaceField (Ej j)) {T : ℝ} (hT : 0 ≤ T) {KE : ℝ≥0}
    (hKE : ∀ j, ∀ t ∈ Icc 0 T, LipschitzWith KE (Ej j t))
    (hconv : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    {N : ℕ} {ν : ℝ} {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hWc : ∀ ω, Continuous fun s => W' s ω) (hW0 : ∀ ω, W' 0 ω = 0)
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N} {Ψj : ℕ → ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hΨj : ∀ j, ∀ t, 0 ≤ t → ∀ ω y, Ψj j t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (Ej j) N)
      (noiseVec N ν) (fun s => W' s ω) y t) = y) :
    ∀ s ∈ Icc 0 T, ∀ ω z, Tendsto (fun j => Ψj j s ω z) atTop (𝓝 (Ψ s ω z)) :=
  fun s hs ω z => tendsto_flowInv_zetaAux hψ hξ hζ ha hb hbpos hE hEj hT hKE hconv (hWc ω)
    (hW0 ω) hs (hΨ s hs.1 ω) (fun j => hΨj j s hs.1 ω) z

end TerminalFieldCoulomb.Hierarchy
