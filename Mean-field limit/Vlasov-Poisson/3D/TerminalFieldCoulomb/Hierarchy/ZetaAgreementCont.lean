import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaAgreement

/-!
# ζ → 0 pathwise agreement under path continuity only (advisory A27 (a), (b))

The four strong-solution theorems of `ZetaAgreement` use the Brownian-filtration hypothesis only
through continuity of the noise paths.  Here they are restated with the hypothesis
`hWc : ∀ ω, Continuous fun t => W t ω` (so they apply under the conditioned law
`Q = P(· | 𝒜)`, where a complete Brownian filtration may be unavailable); the proofs are the same.
`tendsto_integral_zeta_path_of_cont` is the path-functional version of the bounded-convergence
statement: for a bounded measurable functional `G` of the path restricted to `[0, T]`,
`E G(Yₙ|[0,T]) → E G(Y|[0,T])`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {N : ℕ}

section Strong

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

theorem zeta_pathwise_agreement_of_cont (hWc : ∀ ω, Continuous fun t => W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∃ ζ₀ > 0, ∀ ζ, 0 < ζ → ζ < ζ₀ →
      ∀ (τζ : WithTop ℝ) (yζ : ℝ → PS N),
        HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) (fun t => W t ω) (Y₀ ω)
          τζ yζ →
        (T : WithTop ℝ) < τζ → ∀ t ∈ Icc 0 T, yζ t = Y t ω := by
  filter_upwards [hY.isPathSolution, hτ] with ω hω hτω T hT
  exact zeta_path_agree hψ hξ ha hb hbpos hE (hWc ω) hω (hYU ω) hT
    (by rw [hτω]; exact WithTop.coe_lt_top T)

/-- Along any sequence `ζₙ → 0⁺` of regularization parameters and any global strong solutions
`Yₙ` of the ζₙ-regularized systems (same `Y₀`, same `W`): almost surely, for every `T ≥ 0`,
eventually in `n` the regularized path equals the exact path on `[0, T]`. -/
theorem zeta_pathwise_agreement_seq_of_cont (hWc : ∀ ω, Continuous fun t => W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hζ0 : Tendsto ζ atTop (𝓝 0)) {Yn : ℕ → ℝ → Ω → PS N}
    (hYn : ∀ n, HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ (ζ n) a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) (Yn n)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, Yn n t ω = Y t ω := by
  have hn : ∀ᵐ ω ∂P, ∀ n, HRS.IsPathSolution (zetaAuxDrift ψ ξ (ζ n) a b E N) (noiseVec N ν)
      (fun t => W t ω) (Y₀ ω) ⊤ (fun t => Yn n t ω) :=
    ae_all_iff.2 fun n => (hYn n).isPathSolution
  filter_upwards [zeta_pathwise_agreement_of_cont hWc hψ hξ ha hb hbpos hE hY hτ hYU, hn]
    with ω hω hnω T hT
  obtain ⟨ζ₀, hζ₀, hagree⟩ := hω T hT
  filter_upwards [hζ0.eventually (eventually_lt_nhds hζ₀)] with n hn t ht
  exact hagree (ζ n) (hζ n) hn ⊤ _ (hnω n) (WithTop.coe_lt_top T) t ht

/-- **Bounded convergence at fixed `N`** (the corresponding source passage: "the terminal mass estimate passes to the exact
law by bounded convergence at fixed `N`"): for every bounded measurable observable `g` of the
phase configuration and every `t ≥ 0`, `E g(Yₙ(t)) → E g(Y(t))` as `ζₙ → 0⁺`. -/
theorem tendsto_integral_zeta_of_cont (hWc : ∀ ω, Continuous fun t => W t ω) [IsFiniteMeasure P]
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hζ0 : Tendsto ζ atTop (𝓝 0)) {Yn : ℕ → ℝ → Ω → PS N}
    (hYn : ∀ n, HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ (ζ n) a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) (Yn n))
    {g : PS N → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ y, ‖g y‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, g (Yn n t ω) ∂P) atTop (𝓝 (∫ ω, g (Y t ω) ∂P)) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω => g (Yn n t ω)) P := fun n =>
    (hg.comp (((hYn n).adapted t).mono (ℱ.le t) le_rfl)).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun _ => C) hmeas (integrable_const C)
    (fun n => Eventually.of_forall fun ω => hgC _) ?_
  filter_upwards [zeta_pathwise_agreement_seq_of_cont hWc hψ hξ ha hb hbpos hE hY hτ hYU hζ hζ0 hYn]
    with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω t ht] with n hn
  rw [hn t ⟨ht, le_rfl⟩]

/-- **Pathwise identification** (A26 c). If `Y` is a strong solution of `eq:aux` under `P` with
respect to `W`, collision-free before its lifetime `τ`, then for `P`-a.e. `ω` the path `Y(·, ω)`
is a pathwise solution of `auxDrift` driven by `W(·, ω)` from `Y₀(ω)`, and it coincides, before
the common lifetime, with every collision-free pathwise solution from the same data. -/
theorem aux_strong_eq_pathSolution_of_cont (hWc : ∀ ω, Continuous fun t => W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) :
    ∀ᵐ ω ∂P, HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν) (fun t => W t ω) (Y₀ ω)
        (τ ω) (fun t => Y t ω) ∧
      ∀ (τ' : WithTop ℝ) (y : ℝ → PS N),
        HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν) (fun t => W t ω) (Y₀ ω) τ' y →
        (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' → y t ∈ noColl N) →
        ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < min (τ ω) τ' → Y t ω = y t := by
  filter_upwards [hY.isPathSolution] with ω hω
  exact ⟨hω, fun τ' y hy hyU t ht htlt =>
    HRS.ode_additive_unique (noColl N) (isOpen_noColl N) _
      (isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N) _ _ (hWc ω) _ hω hy (hYU ω) hyU
      t ht htlt⟩

/-- **Path-functional bounded convergence at fixed `N`** (A27 b): for every bounded measurable
functional `G` of the path on `[0, T]`, `E G(Yₙ|[0,T]) → E G(Y|[0,T])` as `ζₙ → 0⁺`. -/
theorem tendsto_integral_zeta_path_of_cont (hWc : ∀ ω, Continuous fun t => W t ω)
    [IsFiniteMeasure P]
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hζ0 : Tendsto ζ atTop (𝓝 0)) {Yn : ℕ → ℝ → Ω → PS N}
    (hYn : ∀ n, HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ (ζ n) a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) (Yn n))
    {T : ℝ} (hT : 0 ≤ T) {G : (Icc 0 T → PS N) → ℝ} (hG : Measurable G) {C : ℝ}
    (hGC : ∀ y, ‖G y‖ ≤ C) :
    Tendsto (fun n => ∫ ω, G (fun s : Icc 0 T => Yn n s ω) ∂P) atTop
      (𝓝 (∫ ω, G (fun s : Icc 0 T => Y s ω) ∂P)) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω => G (fun s : Icc 0 T => Yn n s ω)) P := fun n =>
    (hG.comp (measurable_pi_iff.2 fun s =>
      ((hYn n).adapted s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun _ => C) hmeas (integrable_const C)
    (fun n => Eventually.of_forall fun ω => hGC _) ?_
  filter_upwards [zeta_pathwise_agreement_seq_of_cont hWc hψ hξ ha hb hbpos hE hY hτ hYU hζ hζ0
    hYn] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω T hT] with n hn
  congr 1
  funext s
  exact (hn s s.2).symm

end Strong

end TerminalFieldCoulomb.Hierarchy
