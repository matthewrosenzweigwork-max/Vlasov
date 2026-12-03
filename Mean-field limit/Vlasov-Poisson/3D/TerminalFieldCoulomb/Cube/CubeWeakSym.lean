import Mathlib
import TerminalFieldCoulomb.Cube.CubeRelabelSym
import TerminalFieldCoulomb.Cube.CubeExpMarkedEq
import TerminalFieldCoulomb.Hierarchy.MarkedEq

/-!
# Symmetrized concrete cube level-`k` weak marked equation (A72 route steps 2 and 3)

* `cube_marked_eq_weak_exp_sym`: `cube_marked_eq_weak_exp` with `preJ`, `omSource markRet`,
  `omSource markOm` replaced by `fluxJ`, `srcS1`, `srcS2`, given the relabelling symmetry `hsym`
  of the density (via `integral_preJ_eq_fluxJ`, `integral_omSource_markRet_eq`,
  `integral_omSource_markOm_eq`).
* `cube_weak_concrete_sym`: the concrete statement for `F_N(s) = cubeDens … s` (no integrability
  antecedent, symmetrized fluxes/sources); `hsym` is `cubeDens_relabel_integral`.
  The compensator source `cubeCompSrc` and diffusion source `cubeDiffSrc` are not yet symmetrized.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

section Abstract

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {ν T : ℝ} {g : ℝ → Phase1 → ℝ}

set_option maxHeartbeats 1600000 in
/-- **The cube level-`k` weak marked equation with symmetrized fluxes and pair sources** (A72
step 3): `cube_marked_eq_weak_exp` with `preJ`, `omSource markRet`, `omSource markOm` replaced by
`fluxJ`, `srcS1`, `srcS2` using the relabelling symmetry `hsym` of `G(s)`. -/
theorem cube_marked_eq_weak_exp_sym
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν) (hT : 0 < T) {d : ℝ} (m0 : ℝ)
    (G Vp : ℝ → PS (k + m) → ℝ)
    (hforward : ∀ f : ℝ → PS (k + m) → ℝ, HRS.IsC12On T univ f → ∀ {C : ℝ},
      (∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C) → (∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
      (∀ t ∈ Icc 0 T, ∀ y, |genDrift T f (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) t y| ≤ C) → ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∫ z, G t z * f t z = (∫ z, G 0 z * f 0 z) +
        ∫ s in Icc 0 t, ∫ z, G s z * (genDrift T f (zetaAuxDrift ψ ξ ζ a b E (k + m))
          (noiseVec (k + m) ν) s z - d * Vp s z * f s z))
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hsym : ∀ s ∈ Icc 0 T, ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G s y * h (relabel σ y) = ∫ y, G s y * h y)
    (hg : HRS.IsC12On T univ g) (hbw : IsBackwardSol T ν E g) {Bg : ℝ}
    (hgB : ∀ s ∈ Icc 0 T, ∀ z, |g s z| ≤ Bg) (hDgB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg)
    (hVp : ∀ s ∈ Icc 0 T, ∀ y, Vp s y = ∑ j : Fin (k + m), fderiv ℝ (g s) (y.1 j, y.2 j)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 j))
    {ψt : (Fin k → Phase1) → ℝ} (hψt : ContDiff ℝ 2 ψt) (hψc : HasCompactSupport ψt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ Z, ψt Z * markedMarginal k m (G t) (cubeExpMark d m0 g t) Z =
      (∫ Z, ψt Z * markedMarginal k m (G 0) (cubeExpMark d m0 g 0) Z) +
        ∫ s in Icc 0 t,
          ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a (k + m) E s Z *
              markedMarginal k m (G s) (cubeExpMark d m0 g s) Z) +
            (∑ i, ∫ Z, fderiv ℝ ψt Z
              (vIn i (fluxJ ψ ζ a k m (G s) (cubeExpMark d m0 g s) Z i))) +
            (∑ i, ∫ Z, fderiv ℝ ψt Z
              (vIn i (fluxC ψ ξ a b E s (G s) (cubeExpMark d m0 g s) Z i))) +
            (∫ Z, ψt Z * srcS1 ψ ζ a k m (G s) (cubeExpMark d m0 g s) Z) +
            (∫ Z, ψt Z * srcS2 ψ ζ a k m (G s) (cubeExpMark d m0 g s) Z) +
            (∫ Z, ψt Z * cubeCompSrc ψ ξ a b E d g s (G s) (cubeExpMark d m0 g s) Z) +
            ∫ Z, ψt Z * cubeDiffSrc (G s) (cubeExpMark d m0 g s) (cubeExpSrc ν d m0 g s) Z) := by
  rw [cube_marked_eq_weak_exp hψ hξ hζ ha hb hbpos hE hEM hν hT m0 G Vp hforward hGi hg hbw hgB
    hDgB hVp hψt hψc ht]
  congr 1
  obtain ⟨B, BS, hB1, hB2, -, -⟩ := cubeExpMark_bounds hT hν hg hgB hDgB d m0
  have hwg : HRS.IsC12On T univ (cubeExpMark d m0 g) := isC12On_cubeExpMark hT hg
  set B1 := max B 1
  have hB11 : 1 ≤ B1 := le_max_right _ _
  have hψcont : Continuous ψt := hψt.continuous
  obtain ⟨Cψ, hCψ⟩ := hψcont.bounded_above_of_compact_support hψc
  have hDc : Continuous (fderiv ℝ ψt) := hψt.continuous_fderiv (by norm_num)
  have hDcs : HasCompactSupport (fderiv ℝ ψt) := hψc.fderiv (𝕜 := ℝ)
  obtain ⟨Cd, hCd⟩ := hDc.bounded_above_of_compact_support hDcs
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hw := isC12On_continuous_slice hwg hsT
  have hDw := isC12On_continuous_fderiv_slice hwg hsT
  have hwB : ∀ z, |cubeExpMark d m0 g s z| ≤ B1 := fun z => (hB1 s hsT z).trans (le_max_left _ _)
  have hDwB : ∀ z, ‖fderiv ℝ (cubeExpMark d m0 g s) z‖ ≤ B1 := fun z =>
    (hB2 s hsT z).trans (le_max_left _ _)
  have hsy := hsym s hsT
  have eJ : ∀ i, ∫ Z, fderiv ℝ ψt Z (vIn i (preJ ψ ζ a (G s) (cubeExpMark d m0 g s) Z i)) =
      ∫ Z, fderiv ℝ ψt Z (vIn i (fluxJ ψ ζ a k m (G s) (cubeExpMark d m0 g s) Z i)) := fun i => by
    have := integral_preJ_eq_fluxJ (k := k) hψ hζ ha (m := m) (hGi s hsT) hsy hw hB11 hwB
      (L := fun Z => (fderiv ℝ ψt Z).comp (vIn i)) (hDc.clm_comp continuous_const)
      (cL := Cd * ‖vIn i‖) (fun Z => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (by simpa using hCd Z) (norm_nonneg _))) i
    simpa using this
  rw [show (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (preJ ψ ζ a (G s) (cubeExpMark d m0 g s) Z i))) =
      ∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxJ ψ ζ a k m (G s) (cubeExpMark d m0 g s) Z i)) from
      Finset.sum_congr rfl fun i _ => eJ i]
  rw [integral_omSource_markRet_eq (k := k) hψ hζ ha (m := m) (hGi s hsT) hsy hw hDw hB11 hwB hDwB
      hψcont (c := Cψ) (fun Z => by simpa using hCψ Z),
    integral_omSource_markOm_eq (k := k) hψ hζ ha (m := m) (hGi s hsT) hsy hw hDw hB11 hwB hDwB
      hψcont (c := Cψ) (fun Z => by simpa using hCψ Z)]


end Abstract

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Symmetrized concrete cube level-`k` weak marked equation** (A72 steps 2–3): no integrability
antecedent; retained flux `fluxJ`, pair sources `srcS1`, `srcS2`. -/
theorem cube_weak_concrete_sym
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) {ν : ℝ}
    (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν) Y₀
      (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ k + m) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := k + m) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m),
      (∀ s, 0 ≤ s → ∀ ω, MeasurePreserving (Ψ s ω) volume volume ∧
        ∀ y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
          (noiseVec (k + m) ν) (fun r => W r ω) y s) = y) ∧
      (∀ s, 0 ≤ s → Measurable fun q : Ω × PS (k + m) => Ψ s q.1 q.2) ∧
      (∀ {ψt : (Fin k → Phase1) → ℝ}, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
        ∀ t ∈ Icc 0 T,
        ∫ Z, ψt Z * markedMarginal k m
            (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ t)
            (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
              (testH ψ a x ℓ) (toPhaseL z)) t) Z =
          (∫ Z, ψt Z * markedMarginal k m
            (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ 0)
            (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
              (testH ψ a x ℓ) (toPhaseL z)) 0) Z) +
            ∫ s in Icc 0 t,
              ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a (k + m) (spaceMollify ρ E) s Z *
                  markedMarginal k m (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                    (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                      (testH ψ a x ℓ) (toPhaseL z)) s) Z) +
                (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxJ ψ ζ a k m
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z i))) +
                (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxC ψ ξ a b (spaceMollify ρ E) s
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z i))) +
                (∫ Z, ψt Z * srcS1 ψ ζ a k m
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z) +
                (∫ Z, ψt Z * srcS2 ψ ζ a k m
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z) +
                (∫ Z, ψt Z * cubeCompSrc ψ ξ a b (spaceMollify ρ E) d
                  (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z) +
                ∫ Z, ψt Z * cubeDiffSrc
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s)
                  (cubeExpSrc ν d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z)) := by
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testH.{u} hψ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨hVc, -, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField (k + m)
  have hbc := continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField.continuous (k + m)
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  obtain ⟨hVc', hVm, -, -, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  obtain ⟨Ψ, hΨ, hΨm, -, -, -⟩ := zetaAux_marginal_density hW hψ hξ hζ ha hb hbpos m1 (hY₀ 0) hY
    hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hψ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
    ℓ hT P₂ Bm hBm hν
  have hGi : ∀ s ∈ Icc 0 T, Integrable
      (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) := fun s hs =>
    pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν hG₀m hM₀
      hR'0 hR' d hT.le hVm hV0 hs (Ψ s) (fun ω y => (hΨ s hs.1 ω).2 y) (hΨm s hs.1)
  refine ⟨Ψ, fun s hs ω => ⟨(hΨ s hs ω).1, (hΨ s hs ω).2⟩, hΨm, fun hψt hψc t ht => ?_⟩
  exact cube_marked_eq_weak_exp_sym (k := k) (m := m) hψ hξ hζ ha hb hbpos m1.continuous m2 hν hT
    m0
    (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
    (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) T)
    (fun f hf {C} hfC hDf hG {t} ht =>
      pathWeighted_forward_eq hW hbL hbc hY₀ hY hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw Ψ
        (fun s hs ω y => (hΨ s hs ω).2 y) (fun s hs ω => (hΨ s hs ω).1) hΨm hVc hT.le hV0 d hf
        hfC hDf hG ht)
    hGi
    (fun s hs σ h hh hbd => by
      obtain ⟨c, hc⟩ := hbd
      exact cubeDens_relabel_integral k m hW hψ hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0
        hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d hT Ψ hs
        (fun ω y => (hΨ s hs.1 ω).2 y) (fun ω => (hΨ s hs.1 ω).1) (hΨm s hs.1) σ hh hc)
    hgC hgbw hgB hDgB
    (fun s hs y => by rw [presPathPotential_eq_of_mem hs]; rfl) hψt hψc ht

end TerminalFieldCoulomb.Cube
