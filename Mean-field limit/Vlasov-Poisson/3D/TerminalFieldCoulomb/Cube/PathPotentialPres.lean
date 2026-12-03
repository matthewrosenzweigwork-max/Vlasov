import Mathlib
import TerminalFieldCoulomb.Cube.PathPotentialBridge
import TerminalFieldCoulomb.Cube.TestHC3
import TerminalFieldCoulomb.Cube.ClipTermBridge
import TerminalFieldCoulomb.Hierarchy.PresMark
import TerminalFieldCoulomb.Prescribed.PresBackwardC3

/-!
# Discharge of the `V`-antecedents for `V = pathPotential` from `pres_backward_C3` (A57 item 4; the corresponding source passage, the corresponding source passage)

`presPathPotential … P Bm ν φ t` is `pathPotential` of the transition function
`u(σ, z) = P_{σ,t} φ (toPhaseL z)` of the prescribed process for the spatially mollified field
`E_ρ = spaceMollify ρ E`, extended to `σ ∉ [0, t]` by `uClamp` (only for the global continuity
`hVc`; on `[0, t]` it is `pathPotential` of `u`, `presPathPotential_eq_of_mem`).

`pathPotential_presTransition_hyps` obtains the constants `c₀, c₁, c₂` before `Ω, P, Bm, ν` and
discharges, for every Brownian motion and every `ν`, joint continuity (hence measurability) of
`(σ, y) ↦ V σ y` and, for `σ ∈ [0, t]`, `V σ ∈ C²` with `|V| ≤ c₀`, `‖DV‖ ≤ c₁`, `‖D²V‖ ≤ c₂`: the
hypotheses `hVm, hVc, hVC, hV0, hV1, hV2` of `cube_smooth_regularity_marked` and
`pathWeighted_forward_eq` (with `T = t`).  The `C³` input is `pres_backward_C3` with
`B₂ = B ∫‖Dρ‖`, `B₃ = B ∫‖D²ρ‖` (`spaceMollify_isC3`), transported along `toPhaseL`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- The path potential of the corresponding source passage for the transition function `u(σ, ·) = P_{σ,t} φ ∘ toPhaseL` of the
prescribed process (field `E`, diffusion `ν`, Brownian motion `Bm`), clamped to `σ ∈ [0, t]` for
global continuity. -/
noncomputable def presPathPotential {Ω : Type*} [MeasurableSpace Ω] (ψ : Space → ℝ) (ξ : ℝ → ℝ)
    (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space) (N : ℕ) (P : Measure Ω)
    (Bm : NNReal → Ω → Space) (ν : ℝ) (φ : Phase → ℝ) (t : ℝ) : ℝ → PS N → ℝ :=
  pathPotential ψ ξ a b E N
    (uClamp t fun σ z => presTransition P Bm ν E σ t φ (toPhaseL z))

theorem presPathPotential_eq_of_mem {Ω : Type*} [MeasurableSpace Ω] {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {N : ℕ} {P : Measure Ω}
    {Bm : NNReal → Ω → Space} {ν : ℝ} {φ : Phase → ℝ} {t σ : ℝ} (hσ : σ ∈ Icc 0 t) :
    presPathPotential ψ ξ a b E N P Bm ν φ t σ =
      pathPotential ψ ξ a b E N (fun σ z => presTransition P Bm ν E σ t φ (toPhaseL z)) σ := by
  funext y
  unfold presPathPotential pathPotential
  rw [uClamp_of_mem _ hσ]

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Discharge of `hVm, hVc, hVC, hV0, hV1, hV2` for `V = pathPotential`** (the corresponding source passage, the corresponding source passage), for the
transition function of the prescribed process with the mollified field `spaceMollify ρ E` and a
`C³` test `φ`. -/
theorem pathPotential_presTransition_hyps {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a) (N : ℕ) {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B)
    (A₀ A₁ A₂ A₃ : ℝ) {t : ℝ} (ht : 0 ≤ t) {b : ℝ → ℝ}
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : NNReal → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ φ : Phase → ℝ, ContDiff ℝ 3 φ → (∀ z, |φ z| ≤ A₀) → (∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A₂) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z‖ ≤ A₃) →
      Continuous (uncurry (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν φ t)) ∧
      Measurable (uncurry (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν φ t)) ∧
      (∀ σ ∈ Icc 0 t,
        ContDiff ℝ 2 (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν φ t σ)) ∧
      (∀ σ ∈ Icc 0 t, ∀ y,
        |presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν φ t σ y| ≤ c₀) ∧
      (∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν φ t σ) y‖ ≤ c₁) ∧
      ∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν φ t σ)) y‖
          ≤ c₂ := by
  obtain ⟨β₀, β₁, hβ₀, hβ⟩ := exists_two_sided_bounds_Icc hb (T := t) (fun s _ => hbpos s)
  obtain ⟨m1, -, m3, -, m5, m6, m7, m8, m9, m10⟩ :=
    spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨K₁, K₂, K₃, hK⟩ := pres_backward_C3.{u} (B := B) (B₂ := B * ∫ y, ‖fderiv ℝ ρ y‖)
    (B₃ := B * ∫ y, ‖fderiv ℝ (fderiv ℝ ρ) y‖) (T := t) (A₀ := A₀) (A₁ := A₁) (A₂ := A₂)
    (A₃ := A₃) hB0
  obtain ⟨Q₁, Q₂, hQ⟩ := clipTerm_C2_spaceMollify hψ hξ ha hβ₀ (β₁ := β₁) N hρ hρc hρ0 hρ1 hE hM hB
  set ℓ : ℝ := ‖toPhaseL‖ with hℓ
  refine ⟨N * ((K₁ * ℓ) * (2 * β₁)), N * ((K₁ * ℓ) * Q₁ + (K₂ * ℓ ^ 2) * (2 * β₁)),
    N * ((K₁ * ℓ) * Q₂ + 2 * ((K₂ * ℓ ^ 2) * Q₁) + (K₃ * ℓ ^ 3) * (2 * β₁)), ?_⟩
  intro Ω _ P _ Bm hBm ν φ hφ hA₀ hA₁ hA₂ hA₃
  obtain ⟨Du, D2u, D3u, -, hDuc, hD2uc, hD3uc, hmain⟩ := hK P Bm hBm ν m1 m5 m7 m6 m8 m3 m9 m10
    φ hφ hA₀ hA₁ hA₂ hA₃ t
  simp only [sub_self] at hDuc hD2uc hD3uc hmain
  set uP : ℝ → Phase → ℝ := fun σ => presTransition P Bm ν (spaceMollify ρ E) σ t φ with huP
  have hf1 : ∀ σ ∈ Icc 0 t, fderiv ℝ (uP σ) = Du σ := fun σ hσ =>
    funext fun z => (hmain σ hσ z).1.fderiv
  have hf2 : ∀ σ ∈ Icc 0 t, fderiv ℝ (Du σ) = D2u σ := fun σ hσ =>
    funext fun z => (hmain σ hσ z).2.1.fderiv
  have hf3 : ∀ σ ∈ Icc 0 t, fderiv ℝ (D2u σ) = D3u σ := fun σ hσ =>
    funext fun z => (hmain σ hσ z).2.2.1.fderiv
  have hUP : ∀ σ ∈ Icc 0 t, ContDiff ℝ 3 (uP σ) := fun σ hσ =>
    contDiff_three_of_hasFDerivAt (fun z => (hmain σ hσ z).1) (fun z => (hmain σ hσ z).2.1)
      (fun z => (hmain σ hσ z).2.2.1)
      (hD3uc.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hσ, mem_univ _⟩)
  have hcomp : ∀ σ ∈ Icc 0 t, ∀ (i : ℕ), i ≤ 3 → ∀ z : Phase1,
      ‖iteratedFDeriv ℝ i (fun z : Phase1 => uP σ (toPhaseL z)) z‖ ≤
        ‖iteratedFDeriv ℝ i (uP σ) (toPhaseL z)‖ * ℓ ^ i := fun σ hσ i hi z =>
    norm_iteratedFDeriv_comp_clm_le (g := uP σ) (hUP σ hσ) toPhaseL le_rfl z (i := i)
      (by exact_mod_cast hi)
  refine ?_
  have key := pathPotential_clamp_hyps (N := N) (ψ := ψ) (ξ := ξ) (a := a) (b := b)
    (E := spaceMollify ρ E) hξ hψ ha hb hbpos m1.continuous (t := t) ht
    (u := fun σ z => uP σ (toPhaseL z)) (a₀ := K₁ * ℓ) (a₁ := K₂ * ℓ ^ 2) (a₂ := K₃ * ℓ ^ 3)
    (c₀ := 2 * β₁) (c₁ := Q₁) (c₂ := Q₂)
    (fun σ hσ => (hUP σ hσ).comp toPhaseL.contDiff)
    ?_ ?_ ?_ ?_ ?_
  · obtain ⟨k1, -, k3, k4, k5, k6⟩ := key
    exact ⟨k1, k1.measurable, k3, k4, k5, k6⟩
  · have e : ∀ σ ∈ Icc 0 t, ∀ z : Phase1, fderiv ℝ (fun z : Phase1 => uP σ (toPhaseL z)) z =
        (Du σ (toPhaseL z)).comp toPhaseL := fun σ hσ z =>
      (((hmain σ hσ (toPhaseL z)).1).comp z toPhaseL.hasFDerivAt).fderiv
    have hFc : Continuous fun p : ℝ × Phase1 => (p.1, toPhaseL p.2) :=
      continuous_fst.prodMk (toPhaseL.continuous.comp continuous_snd)
    have hDu' : ContinuousOn (fun p : ℝ × Phase1 => Du p.1 (toPhaseL p.2)) (Icc 0 t ×ˢ univ) :=
      hDuc.comp hFc.continuousOn fun p hp => ⟨hp.1, mem_univ _⟩
    exact (((ContinuousLinearMap.compL ℝ Phase1 Phase ℝ).flip toPhaseL).continuous.comp_continuousOn
      hDu').congr fun p hp => by
        show fderiv ℝ (fun z : Phase1 => uP p.1 (toPhaseL z)) p.2 = _
        rw [e p.1 hp.1 p.2]; rfl
  · intro σ hσ z
    show ‖fderiv ℝ (fun z : Phase1 => uP σ (toPhaseL z)) z‖ ≤ K₁ * ℓ
    rw [← norm_iteratedFDeriv_one]
    refine (hcomp σ hσ 1 (by norm_num) z).trans ?_
    rw [norm_iteratedFDeriv_one, hf1 σ hσ, pow_one]
    exact mul_le_mul_of_nonneg_right (hmain σ hσ _).2.2.2.2.1 (norm_nonneg _)
  · intro σ hσ z
    show ‖fderiv ℝ (fderiv ℝ (fun z : Phase1 => uP σ (toPhaseL z))) z‖ ≤ K₂ * ℓ ^ 2
    rw [norm_fderiv_fderiv_eq_iter]
    refine (hcomp σ hσ 2 (by norm_num) z).trans ?_
    rw [← norm_fderiv_fderiv_eq_iter, hf1 σ hσ, hf2 σ hσ]
    exact mul_le_mul_of_nonneg_right (hmain σ hσ _).2.2.2.2.2.1 (by positivity)
  · intro σ hσ z
    show ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : Phase1 => uP σ (toPhaseL z)))) z‖ ≤ K₃ * ℓ ^ 3
    rw [norm_fderiv_fderiv_fderiv_eq_iter]
    refine (hcomp σ hσ 3 (by norm_num) z).trans ?_
    rw [← norm_fderiv_fderiv_fderiv_eq_iter, hf1 σ hσ, hf2 σ hσ, hf3 σ hσ]
    exact mul_le_mul_of_nonneg_right (hmain σ hσ _).2.2.2.2.2.2 (by positivity)
  · exact fun σ hσ j => hQ b σ j (hβ σ hσ).1 (hβ σ hσ).2

set_option maxSynthPendingDepth 4 in
/-- **Instantiation at the registered cube test** `φ = h = testH ψ a x ℓ` (the corresponding source passage): with `C` of
`testH_C3` and `A_k = C a^{-(k+2)}`, the constants `c₀, c₁, c₂` are chosen before `Ω, P, Bm, ν, x, ℓ`,
and `V = presPathPotential … (testH ψ a x ℓ) t` satisfies the hypotheses `hVm, hVc, hVC, hV0, hV1,
hV2` for every `x, ℓ`. -/
theorem pathPotential_presTransition_hyps_testH {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a) (N : ℕ)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B)
    (hB0 : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : NNReal → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ, ∀ (x : Space) (ℓ : Fin 3),
      Continuous (uncurry
        (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH ψ a x ℓ) t)) ∧
      Measurable (uncurry
        (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH ψ a x ℓ) t)) ∧
      (∀ σ ∈ Icc 0 t, ContDiff ℝ 2
        (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH ψ a x ℓ) t σ)) ∧
      (∀ σ ∈ Icc 0 t, ∀ y,
        |presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH ψ a x ℓ) t σ y| ≤ c₀) ∧
      (∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH ψ a x ℓ) t σ) y‖
          ≤ c₁) ∧
      ∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (fderiv ℝ
          (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH ψ a x ℓ) t σ)) y‖ ≤ c₂ := by
  obtain ⟨C, hC0, hC⟩ := testH_C3 hψ
  obtain ⟨c₀, c₁, c₂, h⟩ := pathPotential_presTransition_hyps.{u} hψ hξ ha N hρ hρc hρ0
    hρ1 hE hM hB hB0 (C * (a ^ 2)⁻¹) (C * (a ^ 3)⁻¹) (C * (a ^ 4)⁻¹) (C * (a ^ 5)⁻¹) ht hb hbpos
  refine ⟨c₀, c₁, c₂, ?_⟩
  intro Ω _ P _ Bm hBm ν x ℓ
  exact h P Bm hBm ν (testH ψ a x ℓ) (hC a ha x ℓ).1 (hC a ha x ℓ).2.1 (hC a ha x ℓ).2.2.1
    (hC a ha x ℓ).2.2.2.1 (hC a ha x ℓ).2.2.2.2

end TerminalFieldCoulomb.Cube
