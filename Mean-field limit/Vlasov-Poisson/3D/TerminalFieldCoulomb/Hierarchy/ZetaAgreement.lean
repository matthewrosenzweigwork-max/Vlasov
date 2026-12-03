import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaAux
import TerminalFieldCoulomb.Hierarchy.AuxGlobal

/-!
# Pathwise agreement as `ζ → 0` (supporting estimate `zeta_pathwise_agreement`, manuscript the corresponding source passage)

Source (the corresponding source passage). "At each fixed `N`, couple the exact auxiliary and regularized local systems with
the same initial state and noise. Almost surely the exact path has a positive minimum separation
on `[0,T]`. For smaller `ζ` the paths coincide by uniqueness. Thus the terminal mass estimate
passes to the exact law by bounded convergence at fixed `N`."

Formal content (any `IsLipSpaceField` prescribed field `E`, `0 < a`, continuous positive `b`):
* `exists_minSep`: a continuous collision-free path has a positive minimum separation on `[0,T]`;
* `zeta_path_agree` (deterministic): for an exact pathwise solution of `eq:aux`, collision-free
  before its lifetime `τ > T`, there is `ζ₀ > 0` such that every pathwise solution of the
  ζ-regularized system (`zetaAuxDrift`) from the same initial point and noise path, alive beyond
  `T`, coincides with it on `[0,T]` for all `0 < ζ < ζ₀` (drift agreement off `|x| ≤ ζ` from
  `zetaAuxDrift_eq_auxDrift`, then `HRS.ode_additive_unique`);
* `zeta_pathwise_agreement` (a.s. form for strong solutions, `τ = ⊤` a.s. as provided by
  `aux_exists_global`), `zeta_pathwise_agreement_seq` (along `ζₙ → 0⁺`, eventual equality on
  `[0,T]`), `tendsto_integral_zeta` (bounded convergence: `E g(Yₙ(t)) → E g(Y(t))` for bounded
  measurable `g`);
* `exists_zetaAux_strong`: global strong solutions of the ζ-systems exist;
* `aux_strong_eq_pathSolution` (advisory A26 c): a strong collision-free solution of `eq:aux` is,
  for a.e. `ω`, the pathwise solution driven by `W(·, ω)` from `Y₀(ω)`, and equals every
  collision-free pathwise solution from the same data before the common lifetime.

Not covered here: the weak-`L^q` identification of the `w = 1` limiting marginal (the corresponding source passage, second
half: weights agree off retained diagonals, weak compactness, exhaustion).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {N : ℕ}

/-- **Positive minimum separation** of a continuous collision-free path on a compact interval. -/
theorem exists_minSep {T : ℝ} {y : ℝ → PS N} (hc : ContinuousOn y (Icc 0 T))
    (hy : ∀ t ∈ Icc 0 T, y t ∈ noColl N) :
    ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → δ < ‖(y t).1 i - (y t).1 j‖ := by
  have hpair : ∀ i j : Fin N, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      i ≠ j → ∀ t ∈ Icc 0 T, δ < ‖(y t).1 i - (y t).1 j‖ := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    rcases (Icc 0 T).eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall fun _ _ t ht => by rw [he] at ht; exact ht.elim
    have hg : ContinuousOn (fun t => ‖(y t).1 i - (y t).1 j‖) (Icc 0 T) :=
      (((continuous_apply i).comp continuous_fst).continuousOn.comp hc (mapsTo_univ _ _)).sub
        (((continuous_apply j).comp continuous_fst).continuousOn.comp hc (mapsTo_univ _ _))
        |>.norm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg
    have hm : 0 < ‖(y t₀).1 i - (y t₀).1 j‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (hy t₀ ht₀ i j hij))
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hm)] with δ hδ _ t ht
    exact hδ.trans_le (hmin ht)
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc 0 T, δ < ‖(y t).1 i - (y t).1 j‖ := by
    filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => eventually_all.2 (hpair i)]
      with δ h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hsep⟩ := hall.exists
  exact ⟨δ, hδ, fun t ht i j hij => hsep i j hij t ht⟩

theorem exists_real_between {T : ℝ} {τ : WithTop ℝ} (h : (T : WithTop ℝ) < τ) :
    ∃ T₁ : ℝ, T < T₁ ∧ (T₁ : WithTop ℝ) < τ := by
  induction τ using WithTop.recTopCoe with
  | top => exact ⟨T + 1, by linarith, WithTop.coe_lt_top _⟩
  | coe c =>
    have hc : T < c := WithTop.coe_lt_coe.1 h
    exact ⟨(T + c) / 2, by linarith, WithTop.coe_lt_coe.2 (by linarith)⟩

/-- **Pathwise ζ-agreement** (the corresponding source passage). Let `y` be a pathwise solution of the exact auxiliary system
`eq:aux` (drift `auxDrift`, local force `K_L = K − K_a`) which is collision-free before its
lifetime `τ > T`. Then there is `ζ₀ > 0` such that for every `0 < ζ < ζ₀`, every pathwise solution
of the ζ-regularized system from the same initial point and the same noise path, alive beyond
`T`, coincides with `y` on `[0, T]`. -/
theorem zeta_path_agree (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w)
    {y₀ : PS N} {τ : WithTop ℝ} {y : ℝ → PS N}
    (hy : HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν) w y₀ τ y)
    (hyU : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ → y t ∈ noColl N) {T : ℝ} (hT : 0 ≤ T)
    (hTτ : (T : WithTop ℝ) < τ) :
    ∃ ζ₀ > 0, ∀ ζ, 0 < ζ → ζ < ζ₀ → ∀ (τζ : WithTop ℝ) (yζ : ℝ → PS N),
      HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y₀ τζ yζ →
      (T : WithTop ℝ) < τζ → ∀ t ∈ Icc 0 T, yζ t = y t := by
  obtain ⟨T₁, hTT₁, hT₁τ⟩ := exists_real_between hTτ
  have hT₁ : 0 ≤ T₁ := hT.trans hTT₁.le
  obtain ⟨δ, hδ, hsep⟩ := exists_minSep (hy.2 T₁ hT₁ hT₁τ).1 fun t ht =>
    hyU t ht.1 ((WithTop.coe_le_coe.2 ht.2).trans_lt hT₁τ)
  refine ⟨min δ a, lt_min hδ ha, fun ζ hζ hζ₀ τζ yζ hyζ hTτζ t ht => ?_⟩
  have hagree : ∀ s ∈ Icc 0 T₁, zetaAuxDrift ψ ξ ζ a b E N s (y s) =
      auxDrift ψ ξ a b E N s (y s) := fun s hs =>
    zetaAuxDrift_eq_auxDrift hψ hζ (hζ₀.trans_le (min_le_right _ _)) fun i j hij =>
      (hζ₀.trans_le (min_le_left _ _)).trans (hsep s hs i j hij)
  -- `y` solves the ζ-system up to `T₁`.
  have hyz : HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y₀ (T₁ : WithTop ℝ)
      y := by
    refine ⟨hy.1, fun s hs hsT => ?_⟩
    have hsT' : s ≤ T₁ := (WithTop.coe_lt_coe.1 hsT).le
    obtain ⟨h1, h2, h3⟩ := hy.2 s hs (hsT.trans hT₁τ)
    have heq : EqOn (fun r => zetaAuxDrift ψ ξ ζ a b E N r (y r))
        (fun r => auxDrift ψ ξ a b E N r (y r)) (Icc 0 s) := fun r hr =>
      hagree r ⟨hr.1, hr.2.trans hsT'⟩
    refine ⟨h1, h2.congr_fun heq.symm measurableSet_Icc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Icc heq]
    exact h3
  have hlip := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N
  exact HRS.ode_additive_unique univ isOpen_univ _ hlip.toLoc _ w hw y₀ hyζ hyz
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) t ht.1
    (lt_min ((WithTop.coe_le_coe.2 ht.2).trans_lt hTτζ)
      ((WithTop.coe_le_coe.2 ht.2).trans_lt (WithTop.coe_lt_coe.2 hTT₁)))

/-! ### Strong solutions -/

section Strong

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- **`zeta_pathwise_agreement`** (the corresponding source passage), almost-sure form. Couple the exact auxiliary system
`eq:aux` and the ζ-regularized local systems with the same initial state `Y₀` and the same noise
`W`. If `Y` is a strong solution of `eq:aux` which is collision-free before its lifetime `τ`,
and `τ = ⊤` almost surely (as `aux_exists_global` provides), then almost surely, for every
horizon `T ≥ 0` there is `ζ₀ > 0` such that for all `0 < ζ < ζ₀` every pathwise solution of the
ζ-regularized system driven by the same initial point and noise path, alive beyond `T`,
coincides with the exact path on `[0, T]`. -/
theorem zeta_pathwise_agreement (hW : HRS.IsBrownianFiltration P ℱ W)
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
  exact zeta_path_agree hψ hξ ha hb hbpos hE (hW.cont ω) hω (hYU ω) hT
    (by rw [hτω]; exact WithTop.coe_lt_top T)

/-- Along any sequence `ζₙ → 0⁺` of regularization parameters and any global strong solutions
`Yₙ` of the ζₙ-regularized systems (same `Y₀`, same `W`): almost surely, for every `T ≥ 0`,
eventually in `n` the regularized path equals the exact path on `[0, T]`. -/
theorem zeta_pathwise_agreement_seq (hW : HRS.IsBrownianFiltration P ℱ W)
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
  filter_upwards [zeta_pathwise_agreement hW hψ hξ ha hb hbpos hE hY hτ hYU, hn]
    with ω hω hnω T hT
  obtain ⟨ζ₀, hζ₀, hagree⟩ := hω T hT
  filter_upwards [hζ0.eventually (eventually_lt_nhds hζ₀)] with n hn t ht
  exact hagree (ζ n) (hζ n) hn ⊤ _ (hnω n) (WithTop.coe_lt_top T) t ht

/-- **Bounded convergence at fixed `N`** (the corresponding source passage: "the terminal mass estimate passes to the exact
law by bounded convergence at fixed `N`"): for every bounded measurable observable `g` of the
phase configuration and every `t ≥ 0`, `E g(Yₙ(t)) → E g(Y(t))` as `ζₙ → 0⁺`. -/
theorem tendsto_integral_zeta (hW : HRS.IsBrownianFiltration P ℱ W) [IsFiniteMeasure P]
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
  filter_upwards [zeta_pathwise_agreement_seq hW hψ hξ ha hb hbpos hE hY hτ hYU hζ hζ0 hYn]
    with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω t ht] with n hn
  rw [hn t ⟨ht, le_rfl⟩]

/-- Existence of the global strong solutions of the ζ-regularized systems (globally Lipschitz
drift), for `ℱ₀`-measurable initial data. -/
theorem exists_zetaAux_strong [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) (ν : ℝ) (Y₀ : Ω → PS N) (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) :
    ∃ Y : ℝ → Ω → PS N, HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y :=
  ⟨_, (HRS.exists_sde_solution_global hW _ (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos
    hE N) _ Y₀ hY₀).choose_spec.1⟩

/-- **Pathwise identification** (A26 c). If `Y` is a strong solution of `eq:aux` under `P` with
respect to `W`, collision-free before its lifetime `τ`, then for `P`-a.e. `ω` the path `Y(·, ω)`
is a pathwise solution of `auxDrift` driven by `W(·, ω)` from `Y₀(ω)`, and it coincides, before
the common lifetime, with every collision-free pathwise solution from the same data. -/
theorem aux_strong_eq_pathSolution (hW : HRS.IsBrownianFiltration P ℱ W)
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
      (isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N) _ _ (hW.cont ω) _ hω hy (hYU ω) hyU
      t ht htlt⟩

end Strong

end TerminalFieldCoulomb.Hierarchy
