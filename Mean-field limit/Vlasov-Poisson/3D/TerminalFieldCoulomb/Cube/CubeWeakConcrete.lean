import Mathlib
import TerminalFieldCoulomb.Cube.CubeMarkConcrete
import TerminalFieldCoulomb.Cube.CubeConcreteForward

/-!
# The concrete cube level-`k` weak marked equation (the corresponding source passage; open item 1 of `hweak`)

`cube_weak_concrete`: for the concrete path-weighted density `F_N(s) = cubeDens … s` (launch
`preparedDensityPS`, drift `zetaAuxDrift` at `E_j = spaceMollify ρ E`, potential
`presPathPotential` of the cube test, inverse path maps `Ψ`), every level `k` (including `k = 0`),
the mark `w = e^{d(u − m0)}`, `u = P_{s,T} testH`, every time-independent compactly supported `C²`
test: the level-`k` weak equation with retained flux `preJ`, clip flux `fluxC`, pair sources
`omSource markRet`, `omSource markOm`, retained-compensator source `cubeCompSrc` and diffusion source
`cubeDiffSrc` (the exact cancellation for `j > k` is built in).  Integrability of `F_N(s)` is the
hypothesis `hGi`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- The concrete path-weighted density `F_N(s)` of the cube. -/
noncomputable def cubeDens {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {N : ℕ}
    (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space)
    (ν : ℝ) (χ η : ℝ → ℝ) (R p : ℝ) (f₀ : Phase → ℝ) {Ω₂ : Type u} [MeasurableSpace Ω₂]
    (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space) (x : Space) (ℓ : Fin 3) (d T : ℝ)
    (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ) (Ψ : ℝ → Ω → PS N ≃ₜ PS N) (s : ℝ) : PS N → ℝ :=
  pathWeightedDens P (preparedDensityPS (N := N) χ η R p f₀) (Ψ s)
    (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν)
    (presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH ψ a x ℓ) T) W d s

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Concrete cube level-`k` weak marked equation.** -/
theorem cube_weak_concrete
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
      ((∀ s ∈ Icc 0 T, Integrable (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)) →
        ∀ {ψt : (Fin k → Phase1) → ℝ}, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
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
                (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (preJ ψ ζ a
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z i))) +
                (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxC ψ ξ a b (spaceMollify ρ E) s
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z i))) +
                (∫ Z, ψt Z * omSource
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) (fun j y => markRet ψ ζ a j y) Z) +
                (∫ Z, ψt Z * omSource
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) (fun j y => markOm ψ ζ a j y) Z) +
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
  obtain ⟨Ψ, hΨ, hΨm, -, -, -⟩ := zetaAux_marginal_density hW hψ hξ hζ ha hb hbpos m1 (hY₀ 0) hY
    hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hψ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
    ℓ hT P₂ Bm hBm hν
  refine ⟨Ψ, fun s hs ω => ⟨(hΨ s hs ω).1, (hΨ s hs ω).2⟩, hΨm, fun hGi ψt hψt hψc t ht => ?_⟩
  exact cube_marked_eq_weak_exp (k := k) (m := m) hψ hξ hζ ha hb hbpos m1.continuous m2 hν hT m0
    (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
    (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) T)
    (fun f hf {C} hfC hDf hG {t} ht =>
      pathWeighted_forward_eq hW hbL hbc hY₀ hY hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw Ψ
        (fun s hs ω y => (hΨ s hs ω).2 y) (fun s hs ω => (hΨ s hs ω).1) hΨm hVc hT.le hV0 d hf
        hfC hDf hG ht)
    hGi hgC hgbw hgB hDgB
    (fun s hs y => by rw [presPathPotential_eq_of_mem hs]; rfl) hψt hψc ht

end TerminalFieldCoulomb.Cube
