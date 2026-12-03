import Mathlib
import TerminalFieldCoulomb.Recovery.AuxAccepted

/-!
# A `Za`-ready accepted auxiliary path (A47(i); nodes `rec_noclip`, `rec_original_transfer`,
the corresponding source passage, the corresponding source passage)

`hag_noClip_accepted` needs `Za` reading the auxiliary path at EVERY `ω'`, so the path must be
continuous on `[0, T]` everywhere, whereas `exists_aux_accepted` gives continuity only where
`T < τ'`. Here the path is modified off the event `{τ' = ⊤}` (measurable: `⋂ₙ {n < τ'}`) to the
constant `Y'(0)`; since `τ' = ⊤` a.s. under the conditioned measure, every a.s. property is kept.

* `accPath`, `measurableSet_eq_top_of`, `measurable_accPath`, `continuousOn_accPath`.
* `auxPathOf`, `measurable_auxPathOf`: the phase path `s ↦ (Y(s)_i)` as an element of `PathSpace T`,
  measurable in `ω'` (for the `haux`/`hclip` integrals).
* `exists_aux_accepted_Za`: the conclusions of `exists_aux_accepted` with continuity on every
  `[0, t]` at every `ω'`, plus measurable `Za` reading the path.
* `hag_noClip_accepted_Za`: the measurable good event and the `hag` hypothesis of
  `rec_transfer_generic_ord` for that `Za`.
-/

namespace TerminalFieldCoulomb.Recovery

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Glassey

variable {N : ℕ} {f₀ : Phase → ℝ} {χ η : ℝ → ℝ} {L R : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

section Path

variable {β : Type*} [MeasurableSpace β]

/-- The path modified off `{τ' = ⊤}` to the constant `Y'(0)`. -/
noncomputable def accPath (τ' : β → WithTop ℝ) (Y' : ℝ → β → PS N) (s : ℝ) (ω' : β) : PS N :=
  if τ' ω' = ⊤ then Y' s ω' else Y' 0 ω'

theorem measurableSet_eq_top_of {τ' : β → WithTop ℝ}
    (hτm : ∀ T : ℝ, MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω'}) :
    MeasurableSet {ω' | τ' ω' = ⊤} := by
  have e : {ω' | τ' ω' = ⊤} = ⋂ n : ℕ, {ω' | ((n : ℝ) : WithTop ℝ) < τ' ω'} := by
    ext ω'
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n; rw [h]; exact WithTop.coe_lt_top _
    · intro h
      induction h' : τ' ω' with
      | top => rfl
      | coe r =>
        exfalso
        have := h ⌈r⌉₊
        rw [h', WithTop.coe_lt_coe] at this
        exact absurd (Nat.le_ceil r) (not_le.2 this)
  rw [e]
  exact MeasurableSet.iInter fun n => hτm _

theorem measurable_accPath {τ' : β → WithTop ℝ} {Y' : ℝ → β → PS N}
    (hτm : ∀ T : ℝ, MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω'}) (hYm : ∀ s, Measurable (Y' s))
    (s : ℝ) : Measurable (accPath τ' Y' s) :=
  Measurable.ite (measurableSet_eq_top_of hτm) (hYm s) (hYm 0)

omit [MeasurableSpace β] in
theorem continuousOn_accPath {τ' : β → WithTop ℝ} {Y' : ℝ → β → PS N}
    (hYc : ∀ ω' (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < τ' ω' →
      ContinuousOn (fun s => Y' s ω') (Icc 0 t)) (ω' : β) (t : ℝ) :
    ContinuousOn (fun s => accPath τ' Y' s ω') (Icc 0 t) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [Icc_eq_empty (not_le.2 ht)]; exact continuousOn_empty _
  unfold accPath
  by_cases h : τ' ω' = ⊤
  · simp only [h, ↓reduceIte]
    exact hYc ω' t ht (by rw [h]; exact WithTop.coe_lt_top _)
  · simp only [h, ↓reduceIte]; exact continuousOn_const

theorem continuous_phase_coord (i : Fin N) : Continuous fun z : PS N => phase (z.1 i) (z.2 i) :=
  (WithLp.prod_continuous_toLp 2 Space Space).comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

/-- The phase path `s ↦ (x_i(s), v_i(s))` on `[0, T]` of a path continuous on `[0, T]`. -/
noncomputable def auxPathOf (T : ℝ) (Y : ℝ → PS N) (hY : ContinuousOn Y (Icc 0 T)) (i : Fin N) :
    PathSpace T :=
  ⟨fun s => phase ((Y s).1 i) ((Y s).2 i),
    (continuous_phase_coord i).comp (hY.comp_continuous continuous_subtype_val fun s => s.2)⟩

@[simp] theorem auxPathOf_apply (T : ℝ) (Y : ℝ → PS N) (hY : ContinuousOn Y (Icc 0 T)) (i : Fin N)
    (s : Icc (0 : ℝ) T) : auxPathOf T Y hY i s = phase ((Y s).1 i) ((Y s).2 i) := rfl

theorem measurable_auxPathOf {T : ℝ} {Y : ℝ → β → PS N} (hYm : ∀ s, Measurable (Y s))
    (hY : ∀ ω', ContinuousOn (fun s => Y s ω') (Icc 0 T)) (i : Fin N) :
    Measurable fun ω' => auxPathOf T (fun s => Y s ω') (hY ω') i :=
  ContinuousMap.measurable_iff_eval.2 fun s =>
    (continuous_phase_coord i).measurable.comp (hYm s)

end Path

/-- **The accepted auxiliary path, `Za`-ready** (A47(i)): the conclusions of
`exists_aux_accepted`, with `s ↦ Y'(s, ω')` continuous on every `[0, t]` at EVERY `ω'`, and for
every `T` measurable path-space readings `Za i` of the path on `[0, T]`. -/
theorem exists_aux_accepted_Za (hη : IsExcessCut η L) (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E)
    (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) (hν : 0 ≤ ν) :
    ∃ (τ' : Ω × ℝ → WithTop ℝ) (Y' : ℝ → Ω × ℝ → PS N),
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]),
        HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν)
          (noisePath fun t i => W i t ω'.1) ((X₀ ω'.1, V₀ ω'.1) : PS N) (τ' ω')
          fun t => Y' t ω') ∧
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]),
        ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω' → Y' t ω' ∈ noColl N) ∧
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]), τ' ω' = ⊤) ∧
      (∀ s, Measurable (Y' s)) ∧
      (∀ ω' (t : ℝ), ContinuousOn (fun s => Y' s ω') (Icc 0 t)) ∧
      (∀ T : ℝ, MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω'}) ∧
      ∀ T : ℝ, ∃ Za : Fin N → Ω × ℝ → PathSpace T, (∀ i, Measurable (Za i)) ∧
        ∀ ω' i (s : Icc (0 : ℝ) T), Za i ω' s = phase ((Y' s ω').1 i) ((Y' s ω').2 i) := by
  obtain ⟨τ', Y', hY', hY'U, htop, hYm, hYc, hτm⟩ :=
    exists_aux_accepted (P := P) (W := W) (V₀ := V₀) hη hL0 hχ hR hN hL hψ hξ ha hb hbpos hE hEb hν
  have hc := continuousOn_accPath hYc
  have hm := measurable_accPath hτm hYm
  refine ⟨τ', accPath τ' Y', ?_, ?_, htop, hm, hc, hτm, fun T =>
    ⟨fun i ω' => auxPathOf T (fun s => accPath τ' Y' s ω') (hc ω' T) i,
      fun i => measurable_auxPathOf hm (fun ω' => hc ω' T) i, fun ω' i s => rfl⟩⟩
  · filter_upwards [hY', htop] with ω' h1 h2
    simpa only [accPath, h2, ↓reduceIte] using h1
  · filter_upwards [hY'U, htop] with ω' h1 h2
    simpa only [accPath, h2, ↓reduceIte] using h1

/-- **The `hag` input of `rec_transfer_generic_ord` with a measurable `Za`** (A47(i), A44(a),(c),
the corresponding source passage, the corresponding source passage): there are an accepted auxiliary path `Y'` (lifetime `τ' = ⊤` a.s.) and measurable
path-space readings `Za` of it on `[0, T]` such that the good event
`G = {T < τ'} ∩ {no clip on [0, T]}` is measurable and, `P'`-a.e. on acceptance and on `G`,
`Za i = particlePath T X V hS.2.1 · i`. -/
theorem hag_noClip_accepted_Za {X V : ℝ≥0 → Ω → Fin N → Space} (hη : IsExcessCut η L)
    (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N)
    (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E) (hEc : Continuous (uncurry E))
    (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) (hν : 0 ≤ ν) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (τ' : Ω × ℝ → WithTop ℝ) (Y' : ℝ → Ω × ℝ → PS N) (Za : Fin N → Ω × ℝ → PathSpace T),
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]),
        HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν)
          (noisePath fun t i => W i t ω'.1) ((X₀ ω'.1, V₀ ω'.1) : PS N) (τ' ω')
          fun t => Y' t ω') ∧
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]), τ' ω' = ⊤) ∧
      (∀ i, Measurable (Za i)) ∧
      (∀ ω' i (s : Icc (0 : ℝ) T), Za i ω' s = phase ((Y' s ω').1 i) ((Y' s ω').2 i)) ∧
      MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω' ∧ NoClipOn ψ a b E N (fun s => Y' s ω') T} ∧
      ∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))),
        ω'.2 < acceptFactor χ η R N (X₀ ω'.1) →
        ω' ∈ {ω' | (T : WithTop ℝ) < τ' ω' ∧ NoClipOn ψ a b E N (fun s => Y' s ω') T} →
        ∀ i, Za i ω' = particlePath T X V hS.2.1 ω'.1 i := by
  obtain ⟨τ', Y', hY', hY'U, htop, hYm, hYc, hτm, hZa⟩ :=
    exists_aux_accepted_Za (P := P) (W := W) (V₀ := V₀) hη hL0 hχ hR hN hL hψ hξ ha hb hbpos hE
      hEb hν
  obtain ⟨Za, hZm, hZ⟩ := hZa T
  obtain ⟨hG, hag⟩ := hag_noClip_accepted hη hL0 hχ hR hN hL hS hψ hξ ha hb hbpos hEc hT hY' hY'U
    hYm (fun ω' t _ _ => hYc ω' t) (hτm T) hZ
  exact ⟨τ', Y', Za, hY', htop, hZm, hZ, hG, hag⟩

end TerminalFieldCoulomb.Recovery
