import Mathlib
import TerminalFieldCoulomb.Recovery.NoClipMeasurable
import TerminalFieldCoulomb.Hierarchy.AcceptedFiltration
import TerminalFieldCoulomb.Hierarchy.EnlargedLaunch
import TerminalFieldCoulomb.Hierarchy.WellposedFull
import TerminalFieldCoulomb.Existence.InitialData

/-!
# The accepted auxiliary path on the enlarged space (A44(c),(d); nodes `rec_noclip`,
`rec_original_transfer`, the corresponding source passage, the corresponding source passage, the corresponding source passage)

On the enlarged space `Ω × ℝ` with `P' = P ⊗ Unif[0,1]` (`enlarge_launch`) and the acceptance
event `A = {ω' | ω'.2 < acceptFactor(X₀(ω'.1))}`:

* `exists_aux_accepted` (A44(c)): there is a collision-free path solution `Y'` of `eq:aux` under
  `P'[|A]`, driven by `W ∘ fst` (through `noisePath`) from `(X₀, V₀) ∘ fst`, with lifetime `τ'`
  (`= ⊤` a.s.), every `Y'(s, ·)` measurable, `s ↦ Y'(s, ω')` continuous on `[0, t]` for every
  `t < τ'(ω')`, and `{T < τ'}` measurable. These are the inputs `hY'`, `hY'U` of
  `hag_of_noClip` and the inputs of `measurableSet_noClip_good`. Constructed from
  `accepted_brownianFiltration`, `aux_wellposed` and `IsAdditiveSDESolution.isPathSolution`
  (the initial datum is moved off the null collision set as in `FrozenSDEBridge`). If `P'(A) = 0`
  the conditioned measure is zero and a constant path serves.
* `hag_noClip_accepted`: for that path and any `Za` reading its phase coordinates on `[0, T]`,
  the good event `G = {T < τ'} ∩ {no clip on [0, T]}` is measurable and satisfies the `hag`
  hypothesis of `rec_transfer_generic_ord`.
* `accepted_law_enlarged` (A44(d)): under `P'[|A]` the launch has the accepted density
  `p_N⁻¹ f₀^{⊗N} acceptFactor` (`accepted_law` on the enlarged space).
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

/-- **The accepted auxiliary path** (A44(c), the corresponding source passage, the corresponding source passage, the corresponding source passage). -/
theorem exists_aux_accepted (hη : IsExcessCut η L) (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ)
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
      (∀ ω' (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < τ' ω' →
        ContinuousOn (fun s => Y' s ω') (Icc 0 t)) ∧
      ∀ T : ℝ, MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω'} := by
  classical
  obtain ⟨hP', -, hL', hsm, -, hind, -⟩ := enlarge_launch hL
  set P' : Measure (Ω × ℝ) := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hP'def
  set A : Set (Ω × ℝ) := {ω' | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)} with hAdef
  by_cases hp : P' A = 0
  · have hc : P'[|A] = 0 := cond_eq_zero_of_meas_eq_zero hp
    refine ⟨fun _ => ⊤, fun _ _ => refPoint N, ?_, ?_, ?_, fun _ => measurable_const,
      fun _ _ _ _ => continuousOn_const, fun T => ?_⟩
    · rw [hc]; simp
    · rw [hc]; simp
    · rw [hc]; simp
    · have : {ω' : Ω × ℝ | (T : WithTop ℝ) < ⊤} = univ := by
        ext ω'; simp [WithTop.coe_lt_top]
      rw [this]; exact MeasurableSet.univ
  obtain ⟨hQp, -, W', hW'm, hae, hBF, hY0m⟩ :=
    accepted_brownianFiltration hη hL0 hχ hR hN hL' hsm hind hp
  set Q : Measure (Ω × ℝ) := P'[|A] with hQdef
  set ℱ := HRS.generatedFiltration Q (fun ω' => ((X₀ ω'.1, V₀ ω'.1) : PS N)) hL'.1 W' hW'm
    with hℱ
  set Y0 : Ω × ℝ → PS N := fun ω' => (X₀ ω'.1, V₀ ω'.1) with hY0def
  set Y₀ : Ω × ℝ → PS N := fun ω' => if Y0 ω' ∈ noColl N then Y0 ω' else refPoint N
    with hY₀def
  have hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀ := fun t =>
    Measurable.ite (hY0m t (isOpen_noColl N).measurableSet) (hY0m t) measurable_const
  have hY₀U : ∀ ω', Y₀ ω' ∈ noColl N := fun ω' => by
    show (if Y0 ω' ∈ noColl N then Y0 ω' else refPoint N) ∈ noColl N
    by_cases h : Y0 ω' ∈ noColl N
    · simp [h]
    · simp [h, refPoint_mem N]
  have hY₀ae : ∀ᵐ ω' ∂Q, Y₀ ω' = Y0 ω' := by
    filter_upwards [cond_absolutelyContinuous.ae_le (ae_noColl_init hL')] with ω' h
    simp only [hY₀def, hY0def] at h ⊢
    simp [h]
  obtain ⟨τ, Y, hτ, hτtop, hsol, hU, -⟩ :=
    aux_wellposed (P := Q) hBF hψ hξ ha hb hbpos hE hEb hν Y₀ hY₀ hY₀U
  refine ⟨τ, Y, ?_, Eventually.of_forall hU, hτtop, fun s => ?_, hsol.cont, fun T => ?_⟩
  · filter_upwards [hsol.isPathSolution, hae, hY₀ae] with ω' h1 h2 h3
    have e : (fun t => W' t ω') = noisePath (fun t i => W i t ω'.1) := funext h2
    rw [e, h3] at h1
    exact h1
  · exact (hsol.adapted s).mono (ℱ.le s) le_rfl
  · have e : {ω' | (T : WithTop ℝ) < τ ω'} = {ω' | τ ω' ≤ T}ᶜ := by
      ext ω'; simp [not_le]
    rw [e]
    exact (ℱ.le T _ (hτ T)).compl

/-- **The `hag` input of `rec_transfer_generic_ord` on a measurable good event** (A44(a),(c),
the corresponding source passage, the corresponding source passage). For the accepted auxiliary path of `exists_aux_accepted` (any `τ'`, `Y'` with those
properties) and any `Za` reading its phase coordinates on `[0, T]`, the event
`G = {T < τ'} ∩ {no clip on [0, T]}` is measurable and, `P'`-a.e. on acceptance and on `G`,
`Za i = particlePath T X V hS.2.1 · i`. -/
theorem hag_noClip_accepted {X V : ℝ≥0 → Ω → Fin N → Space} (hη : IsExcessCut η L)
    (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N)
    (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hEc : Continuous (uncurry E)) {T : ℝ} (hT : 0 ≤ T)
    {τ' : Ω × ℝ → WithTop ℝ} {Y' : ℝ → Ω × ℝ → PS N}
    (hY' : ∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]),
        HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν)
          (noisePath fun t i => W i t ω'.1) ((X₀ ω'.1, V₀ ω'.1) : PS N) (τ' ω')
          fun t => Y' t ω')
    (hY'U : ∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]),
        ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω' → Y' t ω' ∈ noColl N)
    (hYm : ∀ s, Measurable (Y' s))
    (hYc : ∀ ω' (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < τ' ω' →
      ContinuousOn (fun s => Y' s ω') (Icc 0 t))
    (hτm : MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω'})
    {Za : Fin N → Ω × ℝ → PathSpace T}
    (hZa : ∀ ω' i (s : Icc (0 : ℝ) T), Za i ω' s = phase ((Y' s ω').1 i) ((Y' s ω').2 i)) :
    MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω' ∧ NoClipOn ψ a b E N (fun s => Y' s ω') T} ∧
      ∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))),
        ω'.2 < acceptFactor χ η R N (X₀ ω'.1) →
        ω' ∈ {ω' | (T : WithTop ℝ) < τ' ω' ∧ NoClipOn ψ a b E N (fun s => Y' s ω') T} →
        ∀ i, Za i ω' = particlePath T X V hS.2.1 ω'.1 i := by
  obtain ⟨-, hπ, -, -, -, -, -⟩ := enlarge_launch hL
  have hAm : MeasurableSet {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)} := by
    exact measurableSet_lt measurable_snd
      ((contDiff_acceptFactor hη hL0 hχ hR hN).continuous.measurable.comp
        (measurable_fst.comp (hL.1.comp measurable_fst)))
  refine ⟨measurableSet_noClip_good hψ ha hEc hb hτm hYm fun ω' h => hYc ω' T hT h, ?_⟩
  exact hag_of_noClip hψ hξ hL hS hT (fun s _ => hbpos s) hπ.quasiMeasurePreserving hAm hY' hY'U
    hZa fun ω' h => h

/-- **The accepted law on the enlarged space** (A44(d), the corresponding source passage, the corresponding source passage): with `ξ = Prod.snd` and
`p_N = P'(A) > 0`, the launch under `P'[|A]` has density `p_N⁻¹ f₀^{⊗N} acceptFactor`. -/
theorem accepted_law_enlarged (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL0 : 0 ≤ L)
    (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hp : 0 < (P.prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}) :
    ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
        {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]).map
        (fun ω' i => phase (X₀ ω'.1 i) (V₀ ω'.1 i)) =
      volume.withDensity fun z : Fin N → Phase =>
        ENNReal.ofReal (((P.prod (volume.restrict (Icc (0 : ℝ) 1))).real
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)})⁻¹ *
          (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) := by
  obtain ⟨hP', -, hL', hsm, hξl, -, hind2⟩ := enlarge_launch hL
  exact accepted_law (ξ := Prod.snd) hf₀ hη hL0 hχ hR hN hL' hsm hξl hind2 hp

end TerminalFieldCoulomb.Recovery
