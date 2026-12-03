import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaAgreement
import TerminalFieldCoulomb.Prescribed.MollifyVP
import TerminalFieldCoulomb.Potential.SelfConvolution

/-!
# `wellposed_full`: all variants (the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage)

* `aux_wellposed`: `eq:aux` (any mollifier, clip profile, `a > 0`, continuous positive threshold,
  Lipschitz prescribed field bounded on compact time intervals, `ν ≥ 0`): global collision-free
  strong existence and pathwise uniqueness among collision-free solutions (from the registered
  `aux_exists_global`, `aux_pathwise_unique`).
* `zetaAux_wellposed`: the ζ-regularized system (globally Lipschitz drift): global strong existence
  and pathwise uniqueness among strong solutions of any lifetime.
* `vpField_lip_bounded`: the VP field `E = K * ρ_{f⁰}` (`clampField 1 f T`) and its spatial
  mollifications `E_j` are Lipschitz and bounded (A15 AD-1).
* Instances `aux_wellposed_vp`, `aux_wellposed_section6` (`ψ = φ * φ`, constant threshold,
  `E = K * ρ_{f⁰}`, the corresponding source passage), `zetaAux_wellposed_vp`; assembly `wellposed_full`.

Semantic note: for the ζ-regularized system the drift is globally Lipschitz on all of phase
space, and the statement is global existence and uniqueness on all of phase space; no
collision-freeness is asserted for it (the corresponding source passage asserts collision-freeness for `eq:system` and
`eq:aux` only).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **Well-posedness of `eq:aux`** (the corresponding source passage) for every mollifier `ψ`, clip profile `ξ`, `a > 0`,
continuous positive threshold `b`, Lipschitz prescribed field `E` bounded on `[0, T] × ℝ³` for
every `T`, and `ν ≥ 0`: a global collision-free strong solution exists, and it is pathwise unique
among collision-free solutions. -/
theorem aux_wellposed (hW : HRS.IsBrownianFiltration P ℱ W) (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    (hE : IsLipSpaceField E) (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C)
    {ν : ℝ} (hν : 0 ≤ ν) (Y₀ : Ω → PS N) (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    (hY₀U : ∀ ω, Y₀ ω ∈ noColl N) :
    ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N), IsStoppingTime ℱ τ ∧ (∀ᵐ ω ∂P, τ ω = ⊤) ∧
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) ∧
      ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < min (τ ω) (τ' ω) → Y t ω = Y' t ω := by
  obtain ⟨τ, Y, hτ, hτtop, hsol, hU⟩ :=
    aux_exists_global hW hψ hξ ha hb hbpos hE hEb hν Y₀ hY₀ hY₀U
  exact ⟨τ, Y, hτ, hτtop, hsol, hU, fun τ' Y' hY' hY'U =>
    aux_pathwise_unique hW hψ hξ ha hb hbpos hE ν Y₀ hsol hY' (Eventually.of_forall hU) hY'U⟩

theorem isLocLipschitzDrift_univ_of_lipschitz {E' : Type*} [NormedAddCommGroup E']
    {f : ℝ → E' → E'} (hf : HRS.IsLipschitzDrift f) : HRS.IsLocLipschitzDrift univ f :=
  ⟨hf.cont, fun _ _ _ T => by
    obtain ⟨L, hL⟩ := hf.lip T
    exact ⟨L, fun t ht => (hL t ht).lipschitzOnWith⟩⟩

/-- **Well-posedness of the ζ-regularized auxiliary system** (the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage): for
`0 < ζ`, `0 < a`, the drift `zetaAuxDrift` is globally Lipschitz; a global strong solution exists
(lifetime `⊤`) for every `ℱ₀`-measurable datum, and any two strong solutions (of arbitrary
lifetimes) agree a.s. on their common lifetime. -/
theorem zetaAux_wellposed (hW : HRS.IsBrownianFiltration P ℱ W) (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) {ζ : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E) (ν : ℝ) (Y₀ : Ω → PS N)
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) :
    ∃ Y : ℝ → Ω → PS N,
      HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀ (fun _ => ⊤)
        Y ∧
      ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀ τ' Y' →
        ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y t ω = Y' t ω := by
  have hL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N
  obtain ⟨Y, hY, -⟩ := HRS.exists_sde_solution_global hW _ hL (noiseVec N ν) Y₀ hY₀
  refine ⟨Y, hY, fun τ' Y' hY' => ?_⟩
  filter_upwards [HRS.sde_pathwise_unique hW univ isOpen_univ _
    (isLocLipschitzDrift_univ_of_lipschitz hL) _ Y₀ hY hY' (Eventually.of_forall fun _ _ _ _ =>
      mem_univ _) (Eventually.of_forall fun _ _ _ _ => mem_univ _)] with ω hω t ht htlt
  exact hω t ht (by simpa using htlt)

/-! ### The prescribed fields of the source -/

/-- The prescribed fields used in the auxiliary systems: the Vlasov–Poisson field
`E = K * ρ_{f⁰}` (as `clampField 1 f T`, equal to `coulombField f` on `[0, T]`; the corresponding source passage, the corresponding source passage) and
its spatial mollifications `E_j = ρ_j * E` (the corresponding source passage, the corresponding source passage) are Lipschitz in space and uniformly
bounded. -/
theorem vpField_lip_bounded {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {E : ℝ → Space → Space}
    (hEj : E = clampField 1 f T ∨ ∃ ρ : Space → ℝ, ContDiff ℝ 1 ρ ∧ HasCompactSupport ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧ E = spaceMollify ρ (clampField 1 f T)) :
    IsLipSpaceField E ∧ ∃ M, ∀ s x, ‖E s x‖ ≤ M := by
  obtain ⟨DE, M, B, -, -, hDE, hM, -, -, hmol⟩ := vpField_mollify_C2 hT hf hfs
  rcases hEj with rfl | ⟨ρ, hρ, hρc, hρ0, hρ1, rfl⟩
  · exact ⟨hDE.toIsLipSpaceField, M, hM⟩
  · obtain ⟨h1, h2, -⟩ := hmol ρ hρ hρc hρ0 hρ1
    exact ⟨h1.toIsLipSpaceField, M, h2⟩

/-- **`eq:aux` with the source's prescribed fields** (the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage): for the VP
field or any of its spatial mollifications, every mollifier `ψ` (in particular `ψ = φ * φ` of
Section 6, `aux_wellposed_section6`), clip profile `ξ`, `a > 0`, continuous positive threshold
`b` (in particular a constant threshold) and `ν ≥ 0`. -/
theorem aux_wellposed_vp (hW : HRS.IsBrownianFiltration P ℱ W) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (hEj : E = clampField 1 f T ∨ ∃ ρ : Space → ℝ, ContDiff ℝ 1 ρ ∧ HasCompactSupport ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧ E = spaceMollify ρ (clampField 1 f T))
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) {ν : ℝ} (hν : 0 ≤ ν) (Y₀ : Ω → PS N)
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N) :
    ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N), IsStoppingTime ℱ τ ∧ (∀ᵐ ω ∂P, τ ω = ⊤) ∧
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) ∧
      ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < min (τ ω) (τ' ω) → Y t ω = Y' t ω := by
  obtain ⟨hE, M, hM⟩ := vpField_lip_bounded hT hf hfs hEj
  exact aux_wellposed hW hψ hξ ha hb hbpos hE (fun _ => ⟨M, fun s _ x => hM s x⟩) hν Y₀ hY₀ hY₀U

/-- **The Section 6 auxiliary system** (the corresponding source passage): interaction splitting with `ψ = φ * φ`
(`φ` smooth, radial, nonnegative, of integral one, supported in `B_{1/2}`), constant clip
threshold `b > 0`, and `E = K * ρ_{f⁰}` (or a mollification `E_j`, the corresponding source passage). -/
theorem aux_wellposed_section6 (hW : HRS.IsBrownianFiltration P ℱ W) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (hEj : E = clampField 1 f T ∨ ∃ ρ : Space → ℝ, ContDiff ℝ 1 ρ ∧ HasCompactSupport ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧ E = spaceMollify ρ (clampField 1 f T))
    {φ : Space → ℝ} (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφr : ∀ x y : Space, ‖x‖ = ‖y‖ → φ x = φ y)
    (hφn : ∀ x, 0 ≤ φ x) (hφ1 : ∫ x, φ x = 1) (hφsupp : tsupport φ ⊆ Metric.closedBall 0 (1 / 2))
    (hξ : IsClipProfile ξ) (ha : 0 < a) {b₀ : ℝ} (hb₀ : 0 < b₀) {ν : ℝ} (hν : 0 ≤ ν)
    (Y₀ : Ω → PS N) (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N) :
    ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N), IsStoppingTime ℱ τ ∧ (∀ᵐ ω ∂P, τ ω = ⊤) ∧
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift (selfConv φ) ξ a (fun _ => b₀) E N)
        (noiseVec N ν) Y₀ τ Y ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) ∧
      ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift (selfConv φ) ξ a (fun _ => b₀) E N)
          (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < min (τ ω) (τ' ω) → Y t ω = Y' t ω :=
  aux_wellposed_vp hW hT hf hfs hEj (isRadialMollifier_selfConv hφs hφr hφn hφ1 hφsupp) hξ ha
    continuous_const (fun _ => hb₀) hν Y₀ hY₀ hY₀U

/-- **The ζ-regularized system with the source's prescribed fields** (the corresponding source passage, the corresponding source passage, the corresponding source passage). -/
theorem zetaAux_wellposed_vp (hW : HRS.IsBrownianFiltration P ℱ W) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (hEj : E = clampField 1 f T ∨ ∃ ρ : Space → ℝ, ContDiff ℝ 1 ρ ∧ HasCompactSupport ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧ E = spaceMollify ρ (clampField 1 f T))
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (ν : ℝ) (Y₀ : Ω → PS N)
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) :
    ∃ Y : ℝ → Ω → PS N,
      HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀ (fun _ => ⊤)
        Y ∧
      ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀ τ' Y' →
        ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y t ω = Y' t ω :=
  zetaAux_wellposed hW hψ hξ hζ ha hb hbpos (vpField_lip_bounded hT hf hfs hEj).1 ν Y₀ hY₀

/-! ### Assembly -/

/-- **`wellposed_full`** (the corresponding source passage; contract: `eq:system` and the auxiliary systems, with their
regularization and parameter variants including Section 6, have global, collision-free, pathwise
unique strong solutions):
1. `eq:system` under the standard launch, `N ≥ 1`, `ν > 0` (`Existence.wellposed_eqSystem`);
2. `eq:aux` with the VP field `E = K * ρ_{f⁰}` or any spatial mollification `E_j`, every mollifier
   `ψ` (including `ψ = φ * φ` of Section 6), clip profile, `a > 0`, continuous positive threshold
   (including constant thresholds) and `ν ≥ 0`, from any adapted collision-free datum: global
   collision-free existence and pathwise uniqueness among collision-free solutions;
3. the ζ-regularized system (`0 < ζ`, same parameters): global existence on all of phase space and
   pathwise uniqueness among all strong solutions. -/
theorem wellposed_full :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ),
      1 ≤ N → ∀ (ν : ℝ), 0 < ν → ∀ (f₀ : Phase → ℝ), IsAdmissibleDatum f₀ →
      ∀ (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
      IsStandardLaunch P N f₀ X₀ V₀ W →
      (∃ X V, IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) ∧
        PathwiseUnique P N ν X₀ V₀ W) ∧
    (∀ {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
      {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space},
      HRS.IsBrownianFiltration P ℱ W → ∀ {T : ℝ}, 0 ≤ T →
      ∀ {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}, IsC1VlasovPoissonSolution 1 f₀ f →
      HasLocallyBoundedSupport f →
      (E = clampField 1 f T ∨ ∃ ρ : Space → ℝ, ContDiff ℝ 1 ρ ∧ HasCompactSupport ρ ∧
        (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧ E = spaceMollify ρ (clampField 1 f T)) →
      IsRadialMollifier ψ → IsClipProfile ξ → 0 < a → Continuous b → (∀ s, 0 < b s) →
      ∀ {ν : ℝ}, 0 ≤ ν → ∀ (Y₀ : Ω → PS N), (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      (∀ ω, Y₀ ω ∈ noColl N) →
      ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N), IsStoppingTime ℱ τ ∧ (∀ᵐ ω ∂P, τ ω = ⊤) ∧
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y ∧
        (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) ∧
        ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
          HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
          (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
          ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < min (τ ω) (τ' ω) → Y t ω = Y' t ω) ∧
    (∀ {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
      {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space},
      HRS.IsBrownianFiltration P ℱ W → ∀ {T : ℝ}, 0 ≤ T →
      ∀ {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}, IsC1VlasovPoissonSolution 1 f₀ f →
      HasLocallyBoundedSupport f →
      (E = clampField 1 f T ∨ ∃ ρ : Space → ℝ, ContDiff ℝ 1 ρ ∧ HasCompactSupport ρ ∧
        (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧ E = spaceMollify ρ (clampField 1 f T)) →
      IsRadialMollifier ψ → IsClipProfile ξ → ∀ {ζ : ℝ}, 0 < ζ → 0 < a → Continuous b →
      (∀ s, 0 < b s) → ∀ (ν : ℝ) (Y₀ : Ω → PS N), (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      ∃ Y : ℝ → Ω → PS N,
        HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
          (fun _ => ⊤) Y ∧
        ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
          HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀ τ' Y' →
          ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y t ω = Y' t ω) :=
  ⟨fun P _ N hN ν hν f₀ hf₀ X₀ V₀ W hL => wellposed_eqSystem P N hN ν hν f₀ hf₀ X₀ V₀ W hL,
    fun hW _ hT _ _ hf hfs hEj hψ hξ ha hb hbpos _ hν Y₀ hY₀ hY₀U =>
      aux_wellposed_vp hW hT hf hfs hEj hψ hξ ha hb hbpos hν Y₀ hY₀ hY₀U,
    fun hW _ hT _ _ hf hfs hEj hψ hξ _ hζ ha hb hbpos ν Y₀ hY₀ =>
      zetaAux_wellposed_vp hW hT hf hfs hEj hψ hξ hζ ha hb hbpos ν Y₀ hY₀⟩

end TerminalFieldCoulomb.Hierarchy
