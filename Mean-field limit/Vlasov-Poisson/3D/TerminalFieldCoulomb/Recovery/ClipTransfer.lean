import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Hierarchy.AuxDynamics
import TerminalFieldCoulomb.Existence.PathBridge
import TerminalFieldCoulomb.Existence.Smooth
import TerminalFieldCoulomb.Existence.FrozenSDEBridge
import TerminalFieldCoulomb.Frozen.ParticlePath

/-!
# Exact/auxiliary cross-system transfer up to the first clip (advisory A41(i))

Source: the corresponding source passage ("By uniqueness the exact and auxiliary paths with the accepted initial state and
the same noise agree throughout `[0,T]` on that event"), the corresponding source passage (the clipping-failure split of the
original-law argument) and the corresponding source passage (the same argument under the Section 6 threshold).

Pathwise (fixed noise path): if `y` solves `eq:system` (drift `drift N`) and `y'` solves `eq:aux`
(drift `auxDrift ψ ξ a b E N`) from the same initial state with the same continuous noise, both
collision-free before their lifetimes, then they agree on `[0, t₀]` for every `t₀` below both
lifetimes on which the unclipped argument `(K_a * μ_s^x)(xᵢ) - E(s, xᵢ)` stays in the identity
ball `|·| ≤ b(s)` (`NoClipOn`). Equivalently: they agree up to (and including) the first clip time,
intersected with the lifetimes. Mechanism: along the unclipped part the drifts agree
(`auxDrift_eq_drift`), so `y'` is a path solution of `eq:system` up to `t₀`
(`isPathSolution_congr_drift`), and `HRS.ode_additive_unique` plus continuity at `t₀` close the
interval (`eqOn_Icc_of_isPathSolution`). No stopping-time property of the clip time is needed: the
statements are pathwise and a.s. over the solutions' good sets.

Exports.
* `eqOn_exact_aux_of_noClip` (no clip along the auxiliary path, as in `eq:noclip`, which is a
  `P_aux` event) and `eqOn_exact_aux_of_noClip_exact` (no clip along the exact path).
* `ae_eqOn_exact_aux_of_noClip`: HRS strong-solution form.
* `frozen_eqOn_aux_of_noClip`: against a frozen `IsGlobalCollisionFreeSolution` (via
  `isAdditiveSDESolution_of_frozen` for the noise continuity), the auxiliary path living on any
  space with a quasi-measure-preserving map to `Ω`.
* `hag_of_noClip`: the `hag` hypothesis of `rec_transfer_generic_ord` (enlarged space, conditioned
  on acceptance) on any event `G ⊆ {T < τ'} ∩ {no clip on [0,T]}`.
-/

namespace TerminalFieldCoulomb.Recovery

open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Glassey

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ι : Type*} [Fintype ι]

/-- A path solution of drift `b₁` is a path solution of drift `b₂` up to `min τ t₀` if the drifts
agree along the path on `[0, t₀]`. -/
theorem isPathSolution_congr_drift {b₁ b₂ : ℝ → E' → E'} {σ : ι → E'} {w : ℝ≥0 → ι → ℝ}
    {y₀ : E'} {τ : WithTop ℝ} {y : ℝ → E'} (hy : HRS.IsPathSolution b₁ σ w y₀ τ y) {t₀ : ℝ}
    (hb : ∀ s ∈ Icc 0 t₀, b₁ s (y s) = b₂ s (y s)) :
    HRS.IsPathSolution b₂ σ w y₀ (min τ (t₀ : WithTop ℝ)) y := by
  refine ⟨hy.1, fun t ht htτ => ?_⟩
  have h1 : (t : WithTop ℝ) < τ := lt_of_lt_of_le htτ (min_le_left _ _)
  have h2 : t ≤ t₀ := by
    have := lt_of_lt_of_le htτ (min_le_right _ _)
    exact (WithTop.coe_lt_coe.1 this).le
  obtain ⟨hc, hi, he⟩ := hy.2 t ht h1
  have hEq : EqOn (fun s => b₁ s (y s)) (fun s => b₂ s (y s)) (Icc 0 t) := fun s hs =>
    hb s ⟨hs.1, hs.2.trans h2⟩
  refine ⟨hc, hi.congr_fun hEq measurableSet_Icc, ?_⟩
  rw [he, setIntegral_congr_fun measurableSet_Icc hEq]

/-- Two path solutions of a locally Lipschitz drift agree on the closed interval `[0, t₀]` when
`t₀` is below one lifetime and the other solution is defined up to `min τ' t₀` with `t₀ < τ'`. -/
theorem eqOn_Icc_of_isPathSolution [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    {t₀ : ℝ} {U : Set E'} (hU : IsOpen U) {b : ℝ → E' → E'}
    (hbL : HRS.IsLocLipschitzDrift U b) {σ : ι → E'} {w : ℝ≥0 → ι → ℝ} (hw : Continuous w)
    {y₀ : E'} {τ τ' : WithTop ℝ} {y y' : ℝ → E'} (hy : HRS.IsPathSolution b σ w y₀ τ y)
    (hy' : HRS.IsPathSolution b σ w y₀ (min τ' (t₀ : WithTop ℝ)) y')
    (hyU : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ → y t ∈ U)
    (hy'U : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' → y' t ∈ U)
    (ht₀ : 0 ≤ t₀) (hτ : (t₀ : WithTop ℝ) < τ) (hτ' : (t₀ : WithTop ℝ) < τ')
    (hc' : ContinuousOn y' (Icc 0 t₀)) :
    EqOn y y' (Icc 0 t₀) := by
  have key := HRS.ode_additive_unique U hU b hbL σ w hw y₀ hy hy' hyU
    (fun t ht h => hy'U t ht (lt_of_lt_of_le h (min_le_left _ _)))
  have hIco : EqOn y y' (Ico 0 t₀) := fun s hs => by
    refine key s hs.1 (lt_min (lt_trans (WithTop.coe_lt_coe.2 hs.2) hτ) (lt_min ?_ ?_))
    · exact lt_trans (WithTop.coe_lt_coe.2 hs.2) hτ'
    · exact WithTop.coe_lt_coe.2 hs.2
  rcases eq_or_lt_of_le ht₀ with h0 | h0
  · intro s hs
    have : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
    subst this
    rw [hy.1, hy'.1]
  · refine hIco.of_subset_closure (hy.2 t₀ ht₀ hτ).1 hc' Ico_subset_Icc_self ?_
    rw [closure_Ico h0.ne]


/-! ### The no-clip condition and the exact/auxiliary agreement -/

/-- **No clipping on `[0, t₀]` along a phase path `y`**: for every `s ∈ [0, t₀]` and every label
`i`, the unclipped argument `(K_a * μ_s^x)(xᵢ) - E(s, xᵢ)` of `c_{b(s)}` lies in the identity ball
`|·| ≤ b(s)` (the complement of the event in `eq:noclip`, the corresponding source passage, on `[0, t₀]`). -/
def NoClipOn (ψ : Space → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space) (N : ℕ)
    (y : ℝ → PS N) (t₀ : ℝ) : Prop :=
  ∀ s ∈ Icc 0 t₀, ∀ i, ‖empSmoothField ψ a N (y s).1 ((y s).1 i) - E s ((y s).1 i)‖ ≤ b s

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {N : ℕ}
  {ν : ℝ}

/-- **Cross-system transfer, pathwise (no clip along the auxiliary path).** A collision-free path
solution `y` of `eq:system` and a collision-free path solution `y'` of `eq:aux`, with the same
initial state and the same continuous noise path, agree on `[0, t₀]` whenever `t₀` is below both
lifetimes and the auxiliary path is not clipped on `[0, t₀]` (the corresponding source passage, the corresponding source passage, the corresponding source passage). -/
theorem eqOn_exact_aux_of_noClip (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w) {y₀ : PS N} {τ τ' : WithTop ℝ}
    {y y' : ℝ → PS N}
    (hy : HRS.IsPathSolution (drift N) (noiseVec N ν) w y₀ τ y)
    (hy' : HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν) w y₀ τ' y')
    (hyU : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ → y t ∈ noColl N)
    (hy'U : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' → y' t ∈ noColl N)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : (t₀ : WithTop ℝ) < τ) (hτ' : (t₀ : WithTop ℝ) < τ')
    (hbpos : ∀ s ∈ Icc 0 t₀, 0 < b s) (hnc : NoClipOn ψ a b E N y' t₀) :
    EqOn y y' (Icc 0 t₀) := by
  have hy'' := isPathSolution_congr_drift hy' (b₂ := drift N) fun s hs =>
    auxDrift_eq_drift hψ hξ (hbpos s hs) (hnc s hs)
  exact eqOn_Icc_of_isPathSolution (isOpen_noColl N) (isLocLipschitzDrift_drift N) hw hy hy''
    hyU hy'U ht₀ hτ hτ' (hy'.2 t₀ ht₀ hτ').1

/-- **Cross-system transfer, pathwise (no clip along the exact path).** Same conclusion when the
unclipped argument is controlled along the exact path instead; here the auxiliary drift's local
Lipschitz property is used (`a > 0`, continuous positive `b`, `IsLipSpaceField E`). -/
theorem eqOn_exact_aux_of_noClip_exact (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E)
    {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w) {y₀ : PS N} {τ τ' : WithTop ℝ}
    {y y' : ℝ → PS N}
    (hy : HRS.IsPathSolution (drift N) (noiseVec N ν) w y₀ τ y)
    (hy' : HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν) w y₀ τ' y')
    (hyU : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ → y t ∈ noColl N)
    (hy'U : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' → y' t ∈ noColl N)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : (t₀ : WithTop ℝ) < τ) (hτ' : (t₀ : WithTop ℝ) < τ')
    (hnc : NoClipOn ψ a b E N y t₀) :
    EqOn y y' (Icc 0 t₀) := by
  have hy'' := isPathSolution_congr_drift hy (b₂ := auxDrift ψ ξ a b E N) fun s _ =>
    (auxDrift_eq_drift hψ hξ (hbpos s) (hnc s ‹_›)).symm
  exact (eqOn_Icc_of_isPathSolution (isOpen_noColl N)
    (isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N) hw hy' hy'' hy'U hyU ht₀ hτ' hτ
    (hy.2 t₀ ht₀ hτ).1).symm

/-- **Cross-system transfer for HRS strong solutions.** For strong solutions of `eq:system` and
`eq:aux` (any filtrations) driven by the same a.s. continuous noise `W` from the same initial
datum, almost surely the two paths agree on every `[0, t₀]` below both lifetimes on which the
auxiliary path is not clipped. -/
theorem ae_eqOn_exact_aux_of_noClip {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ ℱ' : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hWc : ∀ᵐ ω ∂Q, Continuous fun t => W t ω)
    {Y₀ : Ω → PS N} {τ τ' : Ω → WithTop ℝ} {Y Y' : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution Q ℱ W (drift N) (noiseVec N ν) Y₀ τ Y)
    (hY' : HRS.IsAdditiveSDESolution Q ℱ' W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y')
    (hYU : ∀ᵐ ω ∂Q, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hY'U : ∀ᵐ ω ∂Q, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) :
    ∀ᵐ ω ∂Q, ∀ t₀ : ℝ, 0 ≤ t₀ → (t₀ : WithTop ℝ) < τ ω → (t₀ : WithTop ℝ) < τ' ω →
      (∀ s ∈ Icc 0 t₀, 0 < b s) → NoClipOn ψ a b E N (fun s => Y' s ω) t₀ →
      EqOn (fun s => Y s ω) (fun s => Y' s ω) (Icc 0 t₀) := by
  filter_upwards [hY.isPathSolution, hY'.isPathSolution, hYU, hY'U, hWc] with ω h1 h2 h3 h4 hw
    t₀ ht₀ hτ hτ' hbpos hnc
  exact eqOn_exact_aux_of_noClip hψ hξ hw h1 h2 h3 h4 ht₀ hτ hτ' hbpos hnc

/-- **Cross-system transfer against a frozen solution (A41(i)).** Let `(X, V)` be a frozen global
collision-free solution of `eq:system` for a standard launch on `(Ω, P)`, and let `Y'` be a
collision-free path solution of `eq:aux` on a space `Ω'` with a quasi-measure-preserving map
`π : Ω' → Ω` (for example `Prod.fst` on the enlarged space, or its conditioning on acceptance),
driven by the same noise `W ∘ π` from the same initial state `(X₀, V₀) ∘ π`. Then almost surely, on
every `[0, t₀]` below the auxiliary lifetime on which the auxiliary path is not clipped,
`Y'(s) = (X(s), V(s)) ∘ π`. -/
theorem frozen_eqOn_aux_of_noClip {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space}
    {W : Fin N → ℝ≥0 → Ω → Space} {X V : ℝ≥0 → Ω → Fin N → Space}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {π : Ω' → Ω}
    (hπ : Measure.QuasiMeasurePreserving π Q P) {τ' : Ω' → WithTop ℝ} {Y' : ℝ → Ω' → PS N}
    (hY' : ∀ᵐ ω' ∂Q, HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν)
      (noisePath fun t i => W i t (π ω')) ((X₀ (π ω'), V₀ (π ω')) : PS N) (τ' ω')
      fun t => Y' t ω')
    (hY'U : ∀ᵐ ω' ∂Q, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω' → Y' t ω' ∈ noColl N) :
    ∀ᵐ ω' ∂Q, ∀ t₀ : ℝ, 0 ≤ t₀ → (t₀ : WithTop ℝ) < τ' ω' →
      (∀ s ∈ Icc 0 t₀, 0 < b s) → NoClipOn ψ a b E N (fun s => Y' s ω') t₀ →
      ∀ s ∈ Icc 0 t₀, Y' s ω' = ((X s.toNNReal (π ω'), V s.toNNReal (π ω')) : PS N) := by
  obtain ⟨W', hW'm, Y₀, Y, hae, hBF, -⟩ := isAdditiveSDESolution_of_frozen hL hS
  have hP : ∀ᵐ ω ∂P, Continuous (fun t => noisePath (fun t i => W i t ω) t) ∧
      (X 0 ω = X₀ ω ∧ V 0 ω = V₀ ω) ∧ (∀ t i j, i ≠ j → X t ω i ≠ X t ω j) ∧
      FrozenEq N ν (fun t => X t ω) (fun t => V t ω) (fun t i => W i t ω) := by
    filter_upwards [hae, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2] with ω hw h0 hc he
    refine ⟨?_, h0, hc, he⟩
    have e : (fun t => noisePath (fun t i => W i t ω) t) = fun t => W' t ω := funext fun t =>
      (hw t).symm
    rw [e]; exact hBF.cont ω
  filter_upwards [hπ.ae hP, hY', hY'U] with ω' ⟨hw, h0, hc, he⟩ h2 h4 t₀ ht₀ hτ' hbpos hnc
  have hXc : Continuous fun t => X t (π ω') := continuous_pi fun i => (hS.2.1 (π ω') i).1
  have hVc : Continuous fun t => V t (π ω') := continuous_pi fun i => (hS.2.1 (π ω') i).2
  have hy := isPathSolution_of_frozenEq (ν := ν) (g := fun t i => W i t (π ω')) hXc hVc hc he
  rw [show ((X 0 (π ω'), V 0 (π ω')) : PS N) = (X₀ (π ω'), V₀ (π ω')) by rw [h0.1, h0.2]] at hy
  have key := eqOn_exact_aux_of_noClip hψ hξ hw hy h2 (fun s _ _ => fun i j hij => hc _ i j hij)
    h4 ht₀ (WithTop.coe_lt_top _) hτ' hbpos hnc
  intro s hs
  exact (key hs).symm

/-- A path-space element that reads the phase coordinates of `(X, V)` on `[0, T]` is the frozen
particle path. -/
theorem eq_particlePath_of_eqOn {Ω : Type*} {T : ℝ} {X V : ℝ≥0 → Ω → Fin N → Space}
    (h : ∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i)) {ω : Ω}
    {i : Fin N} {y : ℝ → PS N} {z : PathSpace T}
    (hz : ∀ s : Icc (0 : ℝ) T, z s = phase ((y s).1 i) ((y s).2 i))
    (hy : ∀ s ∈ Icc 0 T, y s = ((X s.toNNReal ω, V s.toNNReal ω) : PS N)) :
    z = particlePath T X V h ω i := by
  ext1 s
  rw [hz s, hy s s.2]
  rfl

/-- Conditioning on a measurable event: an a.e. statement for `μ[|A]` holds `μ`-a.e. on `A`. -/
theorem ae_imp_of_ae_cond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {p : Ω → Prop} (h : ∀ᵐ ω ∂(μ[|A]), p ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → p ω := by
  rcases eq_or_ne (μ A) 0 with h0 | h0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hωA
    exact absurd hωA hω
  · have hac : μ.restrict A ≪ μ[|A] := by
      rw [ProbabilityTheory.cond]
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top μ A))
    exact (ae_restrict_iff' hA).1 (hac.ae_le h)

/-- **The `hag` input of `rec_transfer_generic_ord` from the no-clip event (A41(i)(b)).** On the
enlarged space `Ω × ℝ` with acceptance event `A`, let `Y'` be a collision-free path solution of
`eq:aux` under the conditioned law `μ[|A]`, driven by `W ∘ Prod.fst` from `(X₀, V₀) ∘ Prod.fst`, and
let `Za` read its phase coordinates on `[0, T]`. Then `μ`-a.e., on acceptance and on any event `G`
contained in `{T < τ'} ∩ {no clip on [0, T]}`, `Za i = particlePath T X V hS.2.1 · i`. -/
theorem hag_of_noClip {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space}
    {W : Fin N → ℝ≥0 → Ω → Space} {X V : ℝ≥0 → Ω → Fin N → Space}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {T : ℝ} (hT : 0 ≤ T)
    (hbpos : ∀ s ∈ Icc 0 T, 0 < b s) {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
    (hμ : Measure.QuasiMeasurePreserving Prod.fst μ P) {A : Set (Ω × ℝ)} (hA : MeasurableSet A)
    {τ' : Ω × ℝ → WithTop ℝ} {Y' : ℝ → Ω × ℝ → PS N}
    (hY' : ∀ᵐ ω' ∂(μ[|A]), HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν)
      (noisePath fun t i => W i t ω'.1) ((X₀ ω'.1, V₀ ω'.1) : PS N) (τ' ω') fun t => Y' t ω')
    (hY'U : ∀ᵐ ω' ∂(μ[|A]), ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω' → Y' t ω' ∈ noColl N)
    {Za : Fin N → Ω × ℝ → PathSpace T}
    (hZa : ∀ ω' i (s : Icc (0 : ℝ) T), Za i ω' s = phase ((Y' s ω').1 i) ((Y' s ω').2 i))
    {G : Set (Ω × ℝ)}
    (hG : ∀ ω' ∈ G, (T : WithTop ℝ) < τ' ω' ∧ NoClipOn ψ a b E N (fun s => Y' s ω') T) :
    ∀ᵐ ω' ∂μ, ω' ∈ A → ω' ∈ G → ∀ i, Za i ω' = particlePath T X V hS.2.1 ω'.1 i := by
  have hcond : Measure.QuasiMeasurePreserving Prod.fst (μ[|A]) P :=
    hμ.mono_left (ProbabilityTheory.cond_absolutelyContinuous)
  have key := frozen_eqOn_aux_of_noClip hψ hξ hL hS hcond hY' hY'U
  refine ae_imp_of_ae_cond hA ?_
  filter_upwards [key] with ω' h hG' i
  obtain ⟨hτ, hnc⟩ := hG ω' hG'
  exact eq_particlePath_of_eqOn hS.2.1 (hZa ω' i) (h T hT hτ hbpos hnc)

end TerminalFieldCoulomb.Recovery
