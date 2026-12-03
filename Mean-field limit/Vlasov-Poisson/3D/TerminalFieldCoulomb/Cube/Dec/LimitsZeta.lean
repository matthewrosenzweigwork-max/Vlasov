import Mathlib
import TerminalFieldCoulomb.Cube.PathWeightEndpoint
import TerminalFieldCoulomb.Hierarchy.ZetaAgreement

/-!
# `cube_limits` (the corresponding source passage), part 2: removal of `ζ` at fixed `N` for the path weight

Source the corresponding source passage: "Finally remove `ζ` at fixed `N` using pathwise agreement on the compact time
interval. The compensator is bounded independently of `ζ` for fixed `N`."  The path weight is a
path functional (A80), so the time-marginal `tendsto_integral_zeta` does not apply; here the
path functional `pathWeightObs V g d s y = g(y(s)) exp(-d ∫₀ˢ V(σ, y(σ)) dσ)` is passed to the
exact auxiliary law by `zeta_pathwise_agreement_seq` and bounded convergence.  `V` and `g` do not
depend on `ζ` (the clip and test use `a`, not `ζ`), and the bound `|V| ≤ c₀` on `[0, s]` is the
`ζ`-independent compensator bound.

* `pathWeightObs`, `abs_pathWeightObs_le`, `pathWeightObs_congr`,
  `aestronglyMeasurable_pathWeightObs` (strong solutions of globally Lipschitz systems);
* `tendsto_integral_zeta_pathWeight`, `integral_pathWeightObs_le_of_zeta`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}
  {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- The path-weighted observable `g(y(s)) exp(-d ∫₀ˢ V(σ, y(σ)) dσ)` of a path `y`. -/
noncomputable def pathWeightObs (V : ℝ → PS N → ℝ) (g : PS N → ℝ) (d s : ℝ) (y : ℝ → PS N) : ℝ :=
  g (y s) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (y σ))

theorem abs_pathWeightObs_le {V : ℝ → PS N → ℝ} {c₀ : ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hV0 : ∀ σ ∈ Icc 0 s, ∀ y, |V σ y| ≤ c₀) {g : PS N → ℝ} {c : ℝ} (hc : ∀ y, |g y| ≤ c)
    (d : ℝ) (y : ℝ → PS N) :
    |pathWeightObs V g d s y| ≤ c * Real.exp (|d| * (c₀ * s)) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  unfold pathWeightObs
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (hc _) (Real.exp_le_exp.2 ((le_abs_self _).trans ?_)) (Real.exp_pos _).le hc0
  rw [abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := c₀)
    (f := fun σ => V σ (y σ)) fun σ hσ => by
      rw [uIoc_of_le hs] at hσ
      exact hV0 σ ⟨hσ.1.le, hσ.2⟩ _
  simpa [Real.norm_eq_abs, abs_of_nonneg hs, mul_comm] using this

/-- Two paths that agree on `[0, s]` have the same path-weighted observable. -/
theorem pathWeightObs_congr {V : ℝ → PS N → ℝ} {g : PS N → ℝ} {d s : ℝ} (hs : 0 ≤ s)
    {y y' : ℝ → PS N} (h : ∀ σ ∈ Icc 0 s, y σ = y' σ) :
    pathWeightObs V g d s y = pathWeightObs V g d s y' := by
  unfold pathWeightObs
  rw [h s ⟨hs, le_rfl⟩]
  congr 3
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hs] at hσ
  simp only [h σ hσ]

/-- Measurability of the path-weighted observable of a strong solution of a globally Lipschitz
additive-noise system (through the pathwise Picard solution). -/
theorem aestronglyMeasurable_pathWeightObs [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b)
    {σn : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σn Y₀ (fun _ => ⊤) Y)
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {g : PS N → ℝ} (hg : Measurable g)
    (d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    AEStronglyMeasurable (fun ω => pathWeightObs V g d s fun σ => Y σ ω) P := by
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  have hpath : ∀ᵐ ω ∂P, ∀ σ, 0 ≤ σ →
      Y σ ω = HRS.picardLim b σn (fun t => W t ω) (Y₀ ω) σ := by
    filter_upwards [hY.isPathSolution] with ω hω σ hσ
    exact HRS.ode_additive_unique univ isOpen_univ b hb.toLoc σn _ (hW.cont ω) (Y₀ ω) hω
      (HRS.isPathSolution_picardLim b hb σn (hW.cont ω) (hW.zero ω) (Y₀ ω))
      (fun _ _ _ => mem_univ _) (fun _ _ _ => mem_univ _) σ hσ (by simp)
  have hwm : ∀ t, Measurable fun ω => W t ω := fun t => (hW.adapted t).mono (ℱ.le _) le_rfl
  have hΦ := measurable_picardLim_uncurry (Θ := Ω) b hb σn (w := fun ω t => W t ω)
    (fun ω => hW.cont ω) hwm s
  have hA := measurable_pathAction_param (Θ := Ω) hb (σn := σn) (w := fun ω t => W t ω)
    (fun ω => hW.cont ω) hwm hVm hs
  have hF : Measurable fun q : Ω × PS N =>
      g (HRS.picardLim b σn (fun t => W t q.1) q.2 s) *
        Real.exp (-d * pathAction b σn V (fun t => W t q.1) s q.2) :=
    (hg.comp hΦ).mul (Real.measurable_exp.comp (measurable_const.mul hA))
  refine (hF.comp (measurable_id.prodMk hY₀m)).aestronglyMeasurable.congr ?_
  filter_upwards [hpath] with ω hω
  simp only [comp_apply, id]
  rw [pathWeightObs_congr hs (y' := fun σ => HRS.picardLim b σn (fun t => W t ω) (Y₀ ω) σ)
    fun σ hσ => hω σ hσ.1]
  rfl

/-- **Removal of `ζ` at fixed `N` for the path weight** (the corresponding source passage: "Finally remove `ζ` at fixed `N`
using pathwise agreement on the compact time interval"; A80: the path weight is a path
functional, not a time marginal).  For the exact auxiliary system and the `ζₙ`-regularized
systems with the same launch and noise, a bounded measurable `g`, and a measurable potential `V`
bounded on `[0, s]`:
`E[g(Yₙ(s)) e^{-d∫₀ˢ V(σ, Yₙ(σ))dσ}] → E[g(Y(s)) e^{-d∫₀ˢ V(σ, Y(σ))dσ}]`. -/
theorem tendsto_integral_zeta_pathWeight [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} (hY₀ : Measurable[ℱ 0] Y₀)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hζ0 : Tendsto ζ atTop (𝓝 0)) {Yn : ℕ → ℝ → Ω → PS N}
    (hYn : ∀ n, HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ (ζ n) a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) (Yn n))
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {c₀ : ℝ}
    {s : ℝ} (hs : 0 ≤ s) (hV0 : ∀ σ ∈ Icc 0 s, ∀ y, |V σ y| ≤ c₀)
    {g : PS N → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ y, |g y| ≤ c) (d : ℝ) :
    Tendsto (fun n => ∫ ω, pathWeightObs V g d s (fun σ => Yn n σ ω) ∂P) atTop
      (𝓝 (∫ ω, pathWeightObs V g d s (fun σ => Y σ ω) ∂P)) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω => pathWeightObs V g d s fun σ => Yn n σ ω) P :=
    fun n => aestronglyMeasurable_pathWeightObs hW
      (isLipschitzDrift_zetaAuxDrift hψ hξ (hζ n) ha hb hbpos hE N) hY₀ (hYn n) hVm hg d hs
  refine tendsto_integral_of_dominated_convergence (fun _ => c * Real.exp (|d| * (c₀ * s))) hmeas
    (integrable_const _)
    (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_pathWeightObs_le hs hV0 hc d _) ?_
  filter_upwards [zeta_pathwise_agreement_seq hW hψ hξ ha hb hbpos hE hY hτ hYU hζ hζ0 hYn]
    with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω s hs] with n hn
  exact pathWeightObs_congr hs fun σ hσ => (hn σ hσ).symm

/-- The bound passes to the exact law: if every `ζₙ`-system satisfies `E[obs] ≤ K`, so does the
exact auxiliary system (`tendsto_integral_zeta_pathWeight`). -/
theorem integral_pathWeightObs_le_of_zeta [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} (hY₀ : Measurable[ℱ 0] Y₀)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hζ0 : Tendsto ζ atTop (𝓝 0)) {Yn : ℕ → ℝ → Ω → PS N}
    (hYn : ∀ n, HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ (ζ n) a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) (Yn n))
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {c₀ : ℝ}
    {s : ℝ} (hs : 0 ≤ s) (hV0 : ∀ σ ∈ Icc 0 s, ∀ y, |V σ y| ≤ c₀)
    {g : PS N → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ y, |g y| ≤ c) (d : ℝ) {K : ℝ}
    (hK : ∀ n, ∫ ω, pathWeightObs V g d s (fun σ => Yn n σ ω) ∂P ≤ K) :
    ∫ ω, pathWeightObs V g d s (fun σ => Y σ ω) ∂P ≤ K :=
  le_of_tendsto' (tendsto_integral_zeta_pathWeight hW hψ hξ ha hb hbpos hE hY₀ hY hτ hYU hζ hζ0
    hYn hVm hs hV0 hg hc d) hK

end TerminalFieldCoulomb.Cube
