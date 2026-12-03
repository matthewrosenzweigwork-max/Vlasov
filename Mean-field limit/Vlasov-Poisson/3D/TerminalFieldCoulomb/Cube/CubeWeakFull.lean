import Mathlib
import TerminalFieldCoulomb.Cube.CubeWeakSym
import TerminalFieldCoulomb.Cube.CubeWeakConcreteGi
import TerminalFieldCoulomb.Cube.CubeDiffSym

/-!
# The fully symmetrized concrete cube level-`k` weak marked equation (A72 route steps 4)

`cube_weak_concrete_full`: `cube_weak_concrete_sym` with the diffusion source `cubeDiffSrc`
replaced by `cubeDiffSrcSym k m = (N − k) ∫ H_{k+1}(Z_k, z) ν d² |∇_v u|² w dz`
(via `integral_cubeDiffSrc_eq`, the relabelling symmetry of `F_N(s)` and the bounds and continuity of
`cubeExpMark` / `cubeExpSrc` from `cubeExpMark_bounds`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Concrete cube level-`k` weak marked equation, fully symmetrized** (A72 steps 1-4): fluxes
`fluxJ`, `fluxC`, pair sources `srcS1`, `srcS2`, compensator `cubeCompSrc` and the symmetrized
diffusion source `cubeDiffSrcSym`. -/
theorem cube_weak_concrete_full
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
                ∫ Z, ψt Z * cubeDiffSrcSym k m
                  (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
                  (cubeExpMark d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s)
                  (cubeExpSrc ν d m0 (fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T
                    (testH ψ a x ℓ) (toPhaseL z)) s) Z)) := by
  obtain ⟨Ψ, h1, h2, h3⟩ := cube_weak_concrete_sym k m hW hψ hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM
    hB hB0 hν hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
  refine ⟨Ψ, h1, h2, fun hψt hψc t ht => ?_⟩
  rw [h3 hψt hψc t ht]
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testH.{u} hψ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hψ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
    ℓ hT P₂ Bm hBm hν
  obtain ⟨B, BS, hB1, hB2, hSB, hSc⟩ := cubeExpMark_bounds hT hν hgC hgB hDgB d m0
  have hwg := isC12On_cubeExpMark (d := d) (m := m0) hT hgC
  set B1 := max B 1
  refine congrArg _ (setIntegral_congr_fun measurableSet_Icc fun s hs => congrArg _ ?_)
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hGi : Integrable (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) :=
    pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν hG₀m hM₀
      hR'0 hR' d hT.le hVm hV0 hsT (Ψ s) (fun ω y => (h1 s hsT.1 ω).2 y) (h2 s hsT.1)
  have hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y *
        h (relabel σ y) = ∫ y, cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y * h y :=
    fun σ h hh hbd => by
      obtain ⟨c, hc⟩ := hbd
      exact cubeDens_relabel_integral k m hW hψ hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0
        hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d hT Ψ hsT
        (fun ω y => (h1 s hsT.1 ω).2 y) (fun ω => (h1 s hsT.1 ω).1) (h2 s hsT.1) σ hh hc
  obtain ⟨Cψ, hCψ⟩ := hψt.continuous.bounded_above_of_compact_support hψc
  have := integral_cubeDiffSrc_eq hGi hsym (isC12On_continuous_slice hwg hsT) (B := B1)
    (le_max_right B 1) (fun z => (hB1 s hsT z).trans (le_max_left _ _)) (hSc s hsT) (hSB s hsT)
    hψt.continuous (c := Cψ) (fun Z => by simpa using hCψ Z)
  exact this

end TerminalFieldCoulomb.Cube
