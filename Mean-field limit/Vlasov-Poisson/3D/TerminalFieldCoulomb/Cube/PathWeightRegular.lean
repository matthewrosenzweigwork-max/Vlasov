import Mathlib
import TerminalFieldCoulomb.Cube.C2Algebra
import TerminalFieldCoulomb.Cube.WeightedFamily

/-!
# `cube_smooth_regularity`: the path-weighted density at fixed approximation (`cube_smooth_regularity`, the corresponding source passage; density `F_N` of the corresponding source passage)

Source the corresponding source passage: for the law with the local Newton potential regularized at `0 < ζ < a`, paths are
weighted until time `s` by `exp[-d ∑ⱼ ∫₀ˢ cⱼ(σ)·∇_v u(σ, Zⱼ(σ)) dσ]`; this positive bounded
functional "defines a density `F_N(s)` by endpoint evaluation".
Source the corresponding source passage: "At fixed `j, N, ζ` the path potential is bounded with bounded phase derivatives.
Conditional on the noise the endpoint density is the transported prepared density times the
exponential time integral along the flow ending there. Its first two derivatives are bounded at this
fixed approximation by the chain rule, and the translated support boxes still give all polynomial
moments needed for integration by parts."

* `pathAction b σn V w s y = ∫₀ˢ V(σ, Φ^w_σ(y)) dσ` and
  `pathWeightedDens P G₀ Ψ b σn V W' d s z = ∫ G₀(Ψ_ω z) exp(-d · pathAction … (Ψ_ω z)) dP(ω)`:
  the explicit endpoint density of the corresponding source passage for the scalar potential `V` (for the corresponding source passage,
  `V σ y = ∑ⱼ cⱼ(σ, y) · ∇_v u(σ, zⱼ)`).
* `zetaAux_picardLim_eq_flow`, `exists_zetaAux_forward_C2`: the forward path map is the
  noise-shifted flow plus the noise, `C²` with the bounds `e^{B₁ t}`, `B₂ t e^{3B₁ t}`.
* `exists_pathAction_C2`: the path action is `C²` with bounded first two derivatives, uniformly in
  the noise path and `s ∈ [0, T]`, when the potential `V σ` is `C²` with bounded first two
  derivatives (`contDiff_two_comp_bounds`, `expect_contDiff_two_dom` over `σ`).
* `measurable_pathAction`: joint measurability in `(ω, y)`.
* `cube_smooth_regularity_marked`: the marked marginals `H_k` of `pathWeightedDens` are `C²` with
  bounded `H_k, DH_k, D²H_k` and bounded polynomial-weighted masses of `|H_k|, ‖DH_k‖, ‖D²H_k‖`,
  uniformly in `t ∈ [0, T]` (via the `ω`-family theorems of `WeightedFamily`, with
  `Gf ω = G₀ · exp(-d I_ω)` bounded in `C²` by `contDiff_two_exp_bounds`, `contDiff_two_mul_bounds`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section ForwardFlow

variable {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **The forward path map is the noise-shifted flow plus the noise** (the corresponding source passage: "the transported
prepared density"): `Φ^w_t(y) = flow_{0 → t}(y) + noise(t)`. -/
theorem zetaAux_picardLim_eq_flow (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0)
    (hC : IsC1Field (noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N) (noiseVel ν w))
      (noiseShiftDeriv (zetaAuxForceDeriv ψ ξ ζ a b E DE N))) (y : PS N) {t : ℝ} (ht : 0 ≤ t) :
    HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t =
      hC.lip.flow 0 y t + HRS.addNoise (noiseVec N ν) w t := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
  have hy := HRS.isPathSolution_picardLim _ hbL (noiseVec N ν) hw hw0 y
  have hFc : Continuous (uncurry (zetaAuxForceVec ψ ξ ζ a b E N)) := by
    have := hC.lip.continuous
    exact continuous_snd.comp (this.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)) :
        Continuous fun p : ℝ × Cfg N => noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N)
          (noiseVel ν w) p.1 (p.2, 0))
  exact pathSolution_eq_flow_add_noise hFc hw hC hy ht (WithTop.coe_lt_top t)

/-- **Second-order regularity of the forward path map, uniform in the noise**: for `t ∈ [0, T]`,
`y ↦ Φ^w_t(y)` is `C²`, `‖DΦ_t‖ ≤ e^{B₁ t}` and `‖D²Φ_t‖ ≤ B₂ t e^{3B₁ t}`, `B₁, B₂` depending
only on `ψ, ξ, ζ, a, b, E, N, T`. -/
theorem exists_zetaAux_forward_C2 (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hE : IsC1SpaceField E DE)
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x) (hD2Ec : Continuous (uncurry D2E))
    {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁) (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) (N : ℕ)
    (T : ℝ) :
    ∃ B₁ B₂ : ℝ, ∀ {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ}, Continuous w → w 0 = 0 →
      ∀ {t : ℝ}, t ∈ Icc 0 T →
        ContDiff ℝ 2 (fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) ∧
        (∀ y, ‖fderiv ℝ (fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) y‖
          ≤ Real.exp (B₁ * t)) ∧
        ∀ y, ‖fderiv ℝ (fderiv ℝ (fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
          (noiseVec N ν) w y t)) y‖ ≤ B₂ * t * Real.exp (3 * B₁ * t) := by
  obtain ⟨B₁, B₂, hB⟩ := exists_zetaFlow_C2_bounds hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ N T
  refine ⟨B₁, B₂, fun {ν w} hw hw0 {t} ht => ?_⟩
  have hC := isC1Field_zetaNoiseShift hψ hξ hζ ha hb hbpos hE N (continuous_noiseVel ν hw)
  set n := HRS.addNoise (noiseVec N ν) w t with hn
  obtain ⟨h1, h2, h3⟩ := hB (noiseVel ν w) hC 0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht
  have habs : |t - (0 : ℝ)| = t := by rw [sub_zero, abs_of_nonneg ht.1]
  rw [habs] at h2 h3
  have hfun : (fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) =
      fun y => hC.lip.flow 0 y t + n :=
    funext fun y => zetaAux_picardLim_eq_flow hψ hξ hζ ha hb hbpos hE hw hw0 hC y ht.1
  have hd1 : fderiv ℝ (fun y => hC.lip.flow 0 y t + n) = fderiv ℝ (fun u => hC.lip.flow 0 u t) :=
    funext fun y => fderiv_add_const n
  rw [hfun]
  refine ⟨h1.add contDiff_const, fun y => ?_, fun y => ?_⟩
  · rw [hd1]; exact h2 y
  · rw [hd1]; exact h3 y

end ForwardFlow

section PathAction

variable {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **The path action** `I_w(s, y) = ∫₀ˢ V(σ, Φ^w_σ(y)) dσ` of a scalar potential `V` along the
path of the auxiliary dynamics started at `y` with noise path `w` (the corresponding source passage: the exponent of the path
weight is `-d` times this action for `V = ∑ⱼ cⱼ · ∇_v u(σ, Zⱼ)`). -/
noncomputable def pathAction (b : ℝ → PS N → PS N) (σn : Fin N × Fin 3 → PS N)
    (V : ℝ → PS N → ℝ) (w : ℝ≥0 → Fin N × Fin 3 → ℝ) (s : ℝ) (y : PS N) : ℝ :=
  ∫ σ in (0 : ℝ)..s, V σ (HRS.picardLim b σn w y σ)

/-- **Regularity of the path action at fixed approximation** (the corresponding source passage: "the path potential is bounded
with bounded phase derivatives. Conditional on the noise … Its first two derivatives are bounded
… by the chain rule"): if the potential `V σ` is `C²` with `|V|, ‖DV‖, ‖D²V‖ ≤ c₀, c₁, c₂` for
`σ ∈ [0, T]`, then `y ↦ I_w(s, y)` is `C²` with bounds uniform in the noise path and `s ∈ [0, T]`. -/
theorem exists_pathAction_C2 (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hE : IsC1SpaceField E DE)
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x) (hD2Ec : Continuous (uncurry D2E))
    {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁) (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V))
    (hVC : ∀ σ ∈ Icc 0 T, ContDiff ℝ 2 (V σ)) {c₀ c₁ c₂ : ℝ}
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀) (hV1 : ∀ σ ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (V σ) y‖ ≤ c₁)
    (hV2 : ∀ σ ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (fderiv ℝ (V σ)) y‖ ≤ c₂) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ}, Continuous w → w 0 = 0 →
      ∀ {s : ℝ}, s ∈ Icc 0 T →
        ContDiff ℝ 2 (pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V w s) ∧
        (∀ y, |pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V w s y| ≤ M₀) ∧
        (∀ y, ‖fderiv ℝ (pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V w s) y‖ ≤ M₁) ∧
        ∀ y, ‖fderiv ℝ (fderiv ℝ (pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V w s)) y‖
          ≤ M₂ := by
  obtain ⟨B₁, B₂, hF⟩ := exists_zetaAux_forward_C2 hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ N T
  set Abar : ℝ := Real.exp (|B₁| * T) with hAbar
  set Lbar : ℝ := |B₂| * T * Real.exp (3 * |B₁| * T) with hLbar
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hV0 0 ⟨le_rfl, hT⟩ 0)
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans (hV1 0 ⟨le_rfl, hT⟩ 0)
  have hc₂ : 0 ≤ c₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hV2 0 ⟨le_rfl, hT⟩ 0)
  have hAbar0 : 0 ≤ Abar := (Real.exp_pos _).le
  have hLbar0 : 0 ≤ Lbar := by positivity
  refine ⟨T * c₀, T * (c₁ * Abar), T * (c₂ * Abar * Abar + c₁ * Lbar), by positivity,
    by positivity, by positivity, ?_⟩
  intro ν w hw hw0 s hs
  set cl : ℝ → ℝ := fun σ => max 0 (min σ T) with hcl
  have hclm : ∀ σ, cl σ ∈ Icc 0 T := fun σ =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hcl_eq : ∀ σ ∈ Icc 0 T, cl σ = σ := fun σ hσ => by
    simp only [hcl, min_eq_left hσ.2, max_eq_right hσ.1]
  set Φ : ℝ → PS N → PS N := fun σ y =>
    HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y σ with hΦ
  set g : ℝ → PS N → ℝ := fun σ y => V (cl σ) (Φ (cl σ) y) with hg
  have hper : ∀ σ, ContDiff ℝ 2 (Φ (cl σ)) ∧ (∀ y, ‖fderiv ℝ (Φ (cl σ)) y‖ ≤ Abar) ∧
      ∀ y, ‖fderiv ℝ (fderiv ℝ (Φ (cl σ))) y‖ ≤ Lbar := fun σ => by
    obtain ⟨c1, c2, c3⟩ := hF hw hw0 (hclm σ)
    have hexp1 : Real.exp (B₁ * cl σ) ≤ Abar := Real.exp_le_exp.2 (by
      have := (hclm σ).1; have := (hclm σ).2
      nlinarith [le_abs_self B₁, abs_nonneg B₁])
    have hexp3 : Real.exp (3 * B₁ * cl σ) ≤ Real.exp (3 * |B₁| * T) := Real.exp_le_exp.2 (by
      have := (hclm σ).1; have := (hclm σ).2
      nlinarith [le_abs_self B₁, abs_nonneg B₁])
    have hLt : B₂ * cl σ * Real.exp (3 * B₁ * cl σ) ≤ Lbar := by
      have h1 : B₂ * cl σ ≤ |B₂| * T := by
        have := (hclm σ).1; have := (hclm σ).2
        nlinarith [le_abs_self B₂, abs_nonneg B₂]
      calc B₂ * cl σ * Real.exp (3 * B₁ * cl σ) ≤ |B₂| * T * Real.exp (3 * B₁ * cl σ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ Lbar := mul_le_mul_of_nonneg_left hexp3 (by positivity)
    exact ⟨c1, fun y => (c2 y).trans hexp1, fun y => (c3 y).trans hLt⟩
  have hcomp : ∀ σ, ContDiff ℝ 2 (g σ) ∧ (∀ y, ‖fderiv ℝ (g σ) y‖ ≤ c₁ * Abar) ∧
      ∀ y, ‖fderiv ℝ (fderiv ℝ (g σ)) y‖ ≤ c₂ * Abar * Abar + c₁ * Lbar := fun σ =>
    contDiff_two_comp_bounds (hper σ).1 (hVC _ (hclm σ)) (hper σ).2.1 (hper σ).2.2
      (hV1 _ (hclm σ)) (hV2 _ (hclm σ))
  have hg0 : ∀ σ y, ‖g σ y‖ ≤ c₀ := fun σ y => by
    simpa [Real.norm_eq_abs] using hV0 _ (hclm σ) (Φ (cl σ) y)
  -- joint measurability
  have hΦc : ∀ y, Continuous fun σ => Φ σ y := fun y =>
    HRS.continuous_picardLim _ (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos
      hE.toIsLipSpaceField N) _ hw y
  have hΦm : ∀ σ, Measurable (Φ σ) := fun σ => by
    have := measurable_picardLim_param (Θ := PS N) (zetaAuxDrift ψ ξ ζ a b E N)
      (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N) (noiseVec N ν)
      (w := fun _ => w) (fun _ => hw) (fun _ => measurable_const) (y := id) measurable_id σ
    exact this
  have hΦj : Measurable (uncurry Φ) := measurable_uncurry_of_continuous_of_measurable hΦc hΦm
  have hclmeas : Measurable cl := (measurable_const.max (measurable_id.min measurable_const))
  have hgm : Measurable fun p : ℝ × PS N => g p.1 p.2 :=
    hVm.comp ((hclmeas.comp measurable_fst).prodMk
      (hΦj.comp ((hclmeas.comp measurable_fst).prodMk measurable_snd)))
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) s) with hμ
  have hfin : IsFiniteMeasure μ := inferInstance
  obtain ⟨e1, -, -, e4, e5⟩ := expect_contDiff_two_dom (P := μ) (g := g) hgm
    (fun σ => (hcomp σ).1) (b₀ := fun _ => c₀) (b₁ := fun _ => c₁ * Abar)
    (b₂ := fun _ => c₂ * Abar * Abar + c₁ * Lbar) (integrable_const _) (integrable_const _)
    (integrable_const _) (fun σ y => hg0 σ y) (fun σ y => (hcomp σ).2.1 y)
    (fun σ y => (hcomp σ).2.2 y)
  have hμr : μ.real univ = s := by
    rw [hμ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hs.1]
  have hfun : pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V w s =
      fun y => ∫ σ, g σ y ∂μ := by
    funext y
    unfold pathAction
    rw [intervalIntegral.integral_of_le hs.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    have hσ' : σ ∈ Icc 0 T := ⟨hσ.1.le, hσ.2.trans hs.2⟩
    simp only [hg, hΦ, hcl_eq σ hσ']
  have hsT : s ≤ T := hs.2
  have hs0 : 0 ≤ s := hs.1
  rw [hfun]
  refine ⟨e1, fun y => ?_, fun y => (e4 y).trans ?_, fun y => (e5 y).trans ?_⟩
  · have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun σ => g σ y) (C := c₀)
      (Eventually.of_forall fun σ => hg0 σ y)
    rw [hμr, Real.norm_eq_abs] at this
    nlinarith
  · rw [integral_const, hμr, smul_eq_mul]
    nlinarith [mul_nonneg hc₁ hAbar0]
  · rw [integral_const, hμr, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hc₂ hAbar0) hAbar0, mul_nonneg hc₁ hLbar0]

end PathAction


section WeightedDensity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **The path-weighted endpoint density `F_N(s)`** (the corresponding source passage, the corresponding source passage): conditional on the noise the
endpoint density is the transported prepared density times the exponential time integral along the
flow ending there; `Ψ ω` is the inverse of the time-`s` path map, `d = ±ϑ/N`, and
`pathAction … V` integrates the scalar potential `V` along the path. -/
noncomputable def pathWeightedDens {N : ℕ} (P : Measure Ω) (G₀ : PS N → ℝ)
    (Ψ : Ω → PS N ≃ₜ PS N) (b : ℝ → PS N → PS N) (σn : Fin N × Fin 3 → PS N)
    (V : ℝ → PS N → ℝ) (W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ) (d s : ℝ) (z : PS N) : ℝ :=
  ∫ ω, G₀ (Ψ ω z) * Real.exp (-d * pathAction b σn V (fun t => W' t ω) s (Ψ ω z)) ∂P

/-- Joint measurability of the path action in `(ω, y)`. -/
theorem measurable_pathAction [IsProbabilityMeasure P] {N : ℕ}
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) (ν : ℝ) {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V))
    {s : ℝ} (hs : 0 ≤ s) :
    Measurable fun q : Ω × PS N =>
      pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V (fun t => W' t q.1) s q.2 := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N
  set Φ : ℝ → Ω × PS N → PS N := fun σ q =>
    HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) (fun t => W' t q.1) q.2 σ with hΦ
  have hΦc : ∀ q, Continuous fun σ => Φ σ q := fun q =>
    HRS.continuous_picardLim _ hbL _ (hW'.cont q.1) q.2
  have hΦm : ∀ σ, Measurable (Φ σ) := fun σ =>
    measurable_picardLim_uncurry (Θ := Ω) (zetaAuxDrift ψ ξ ζ a b E N) hbL (noiseVec N ν)
      (w := fun ω t => W' t ω) (fun ω => hW'.cont ω)
      (fun t => (hW'.adapted t).mono (ℱ.le _) le_rfl) σ
  have hΦj : Measurable (uncurry Φ) := measurable_uncurry_of_continuous_of_measurable hΦc hΦm
  have hF : Measurable fun p : (Ω × PS N) × ℝ => V p.2 (Φ p.2 p.1) :=
    hVm.comp (measurable_snd.prodMk (hΦj.comp (measurable_snd.prodMk measurable_fst)))
  have hint := hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) s))
  have hfun : (fun q : Ω × PS N =>
      pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V (fun t => W' t q.1) s q.2) =
      fun x => ∫ y in Ioc (0 : ℝ) s, V (x, y).2 (Φ (x, y).2 (x, y).1) := by
    funext q
    unfold pathAction
    rw [intervalIntegral.integral_of_le hs]
  rw [hfun]
  exact hint.measurable

set_option maxHeartbeats 1600000 in
/-- **`cube_smooth_regularity` (the corresponding source passage), regularity and moments.** At fixed approximation
(`N = k + m`, `ζ`, the smooth field `E` and `G₀ ∈ C²_c`), for a scalar potential `V` that is `C²`
with bounded first two phase derivatives (the source's "bounded path potential with bounded phase
derivatives", here the explicit antecedents `hVC, hV0, hV1, hV2`), the marked marginals `H_k` of the
path-weighted endpoint density `F_N(t) = pathWeightedDens` are `C²` with bounded `H_k, DH_k, D²H_k`
and bounded `(1+‖Z_k‖)^p`-weighted masses of `|H_k|, ‖DH_k‖, ‖D²H_k‖`, uniformly in `t ∈ [0, T]`,
the inverse path maps `Ψ`, the weight coefficient being fixed, and marks `|w| ≤ B`. -/
theorem cube_smooth_regularity_marked [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀) (d : ℝ)
    {T : ℝ} (hT : 0 ≤ T) {V : ℝ → PS (k + m) → ℝ} (hVm : Measurable (uncurry V))
    (hVC : ∀ σ ∈ Icc 0 T, ContDiff ℝ 2 (V σ)) {c₀ c₁ c₂ : ℝ}
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀) (hV1 : ∀ σ ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (V σ) y‖ ≤ c₁)
    (hV2 : ∀ σ ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (fderiv ℝ (V σ)) y‖ ≤ c₂) (B : ℝ) (p : ℕ) :
    ∃ e₀ e₁ e₂ f₀ f₁ f₂ : ℝ, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m)),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun q : Ω × PS (k + m) => Ψ q.1 q.2) →
      ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, |w z| ≤ B) →
        (ContDiff ℝ 2 (markedMarginal k m (pathWeightedDens P G₀ Ψ
            (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) V W' d t) w) ∧
          (∀ Zk, ‖markedMarginal k m (pathWeightedDens P G₀ Ψ
            (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) V W' d t) w Zk‖ ≤ e₀) ∧
          (∀ Zk, ‖fderiv ℝ (markedMarginal k m (pathWeightedDens P G₀ Ψ
            (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) V W' d t) w) Zk‖ ≤ e₁) ∧
          (∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (pathWeightedDens P G₀ Ψ
            (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) V W' d t) w)) Zk‖ ≤ e₂)) ∧
        ((∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) * ‖markedMarginal k m (pathWeightedDens P G₀ Ψ
            (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) V W' d t) w Zk‖ₑ ≤
              ENNReal.ofReal f₀) ∧
          (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) * ‖fderiv ℝ (markedMarginal k m
            (pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
              V W' d t) w) Zk‖ₑ ≤ ENNReal.ofReal f₁) ∧
          (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) * ‖fderiv ℝ (fderiv ℝ (markedMarginal k m
            (pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
              V W' d t) w)) Zk‖ₑ ≤ ENNReal.ofReal f₂)) := by
  obtain ⟨a₀, a₁, a₂, h₀, h₁, h₂⟩ := exists_bound_contDiff_two_compactSupport hG₀ hG₀s
  obtain ⟨R, hR0, hRsupp⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := hG₀s.isCompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun y hy =>
      (hR y (subset_tsupport _ hy)).trans (le_max_left _ _)⟩
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hI⟩ := exists_pathAction_C2 hψ hξ hζ ha hb hbpos hE hE2
    hD2Ec hBE₁ hBE₂ (k + m) hT hVm hVC hV0 hV1 hV2
  have ha₀ : 0 ≤ a₀ := (norm_nonneg (G₀ 0)).trans (h₀ 0)
  have ha₁ : 0 ≤ a₁ := (norm_nonneg (fderiv ℝ G₀ 0)).trans (h₁ 0)
  have ha₂ : 0 ≤ a₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (h₂ 0)
  set E0 : ℝ := Real.exp (|d| * M₀) with hE0
  set E1 : ℝ := E0 * (|d| * M₁) with hE1
  set E2 : ℝ := E0 * (|d| * M₂) + E0 * (|d| * M₁) * (|d| * M₁) with hE2'
  have hE0p : 0 < E0 := Real.exp_pos _
  have hE1p : 0 ≤ E1 := by positivity
  have hE2p : 0 ≤ E2 := by positivity
  set A0 : ℝ := a₀ * E0 with hA0
  set A1 : ℝ := a₀ * E1 + E0 * a₁ with hA1
  set A2 : ℝ := (a₀ * E2 + a₁ * E1) + (E0 * a₂ + E1 * a₁) with hA2
  have hA0p : 0 ≤ A0 := by positivity
  have hA1p : 0 ≤ A1 := by positivity
  have hA2p : 0 ≤ A2 := by positivity
  obtain ⟨e₀, e₁, e₂, hC⟩ := zetaAux_family_markedMarginal_C2 (P := P) k m hW' hψ hξ hζ ha hb hbpos
    hE hE2 hD2Ec hBE₁ hBE₂ hEM ν (a₀ := A0) (a₁ := A1) (a₂ := A2) hR0 hT B
  obtain ⟨f₀, f₁, f₂, hP⟩ := zetaAux_family_markedMarginal_polyWeight_unif (P := P) k m hW' hψ hξ hζ
    ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν (a₀ := A0) (a₁ := A1) (a₂ := A2) hA0p hA1p hA2p hR0 hT B p
  refine ⟨e₀, e₁, e₂, f₀, f₁, f₂, fun {t} ht Ψ hΨ hjm w hw hwB => ?_⟩
  set Gf : Ω → PS (k + m) → ℝ := fun ω y => G₀ y * Real.exp (-d * pathAction
    (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) V (fun s => W' s ω) t y) with hGf
  have hper : ∀ ω, ContDiff ℝ 2 (Gf ω) ∧ (∀ z, ‖Gf ω z‖ ≤ A0) ∧
      (∀ z, ‖fderiv ℝ (Gf ω) z‖ ≤ A1) ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ (Gf ω)) z‖ ≤ A2 := by
    intro ω
    obtain ⟨hIc, hI0, hI1, hI2⟩ := hI (hW'.cont ω) (hW'.zero ω) ht
    set I := pathAction (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) V
      (fun s => W' s ω) t with hIdef
    have hId : Differentiable ℝ I := hIc.differentiable (by norm_num)
    have hI1c : ContDiff ℝ 1 (fderiv ℝ I) := hIc.fderiv_right (m := 1) (by norm_num)
    have hId1 : Differentiable ℝ (fderiv ℝ I) := hI1c.differentiable (by norm_num)
    have hφ : ContDiff ℝ 2 (fun y => -d * I y) := contDiff_const.mul hIc
    have hφ1 : fderiv ℝ (fun y => -d * I y) = fun y => (-d) • fderiv ℝ I y :=
      funext fun y => fderiv_const_mul (hId y) (-d)
    have hφ0 : ∀ y, |(-d * I y)| ≤ |d| * M₀ := fun y => by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hI0 y) (abs_nonneg _)
    have hφ1b : ∀ y, ‖fderiv ℝ (fun y => -d * I y) y‖ ≤ |d| * M₁ := fun y => by
      rw [hφ1, norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left (hI1 y) (abs_nonneg _)
    have hφ2b : ∀ y, ‖fderiv ℝ (fderiv ℝ (fun y => -d * I y)) y‖ ≤ |d| * M₂ := fun y => by
      have h2' : fderiv ℝ (fun y => (-d) • fderiv ℝ I y) y = (-d) • fderiv ℝ (fderiv ℝ I) y :=
        ((hId1 y).hasFDerivAt.const_smul (-d)).fderiv
      rw [hφ1, h2']
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left (hI2 y) (abs_nonneg _)
    obtain ⟨x1, x2, x3, x4⟩ := contDiff_two_exp_bounds hφ hφ0 hφ1b hφ2b
    obtain ⟨y1, y2, y3, y4⟩ := contDiff_two_mul_bounds hG₀ x1 (f0 := a₀) (f1 := a₁) (f2 := a₂)
      (g0 := E0) (g1 := E1) (g2 := E2) (fun z => by simpa [Real.norm_eq_abs] using h₀ z) h₁ h₂ x2 x3 x4
    exact ⟨y1, fun z => by rw [Real.norm_eq_abs]; exact y2 z, y3, y4⟩
  have hGm : Measurable fun q : Ω × PS (k + m) => Gf q.1 q.2 :=
    (hG₀.continuous.measurable.comp measurable_snd).mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_pathAction hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField ν
        hVm ht.1)))
  have hGs : ∀ ω y, Gf ω y ≠ 0 → ‖y‖ ≤ R := fun ω y hy =>
    hRsupp y (left_ne_zero_of_mul hy)
  exact ⟨hC ht Ψ hΨ hjm Gf hGm (fun ω => (hper ω).1) (fun ω z => (hper ω).2.1 z)
      (fun ω z => (hper ω).2.2.1 z) (fun ω z => (hper ω).2.2.2 z) hGs hw hwB,
    hP ht Ψ hΨ hjm Gf hGm (fun ω => (hper ω).1) (fun ω z => (hper ω).2.1 z)
      (fun ω z => (hper ω).2.2.1 z) (fun ω z => (hper ω).2.2.2 z) hGs hw hwB⟩

end WeightedDensity

end TerminalFieldCoulomb.Hierarchy
