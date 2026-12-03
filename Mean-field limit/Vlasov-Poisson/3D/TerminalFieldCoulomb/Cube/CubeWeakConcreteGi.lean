import Mathlib
import TerminalFieldCoulomb.Cube.CubeWeakConcrete
import TerminalFieldCoulomb.Cube.PathWeightDensity
import TerminalFieldCoulomb.Hierarchy.PreparedC2

/-!
# Discharge of `hGi` for the concrete cube weak equation (A72 route step 1)

* `hasCompactSupport_preparedDensityPS`, `preparedDensityPS_bdd_supp`: the prepared launch density
  is continuous, bounded and compactly supported using only the `C¹` admissibility of the source
  (no `C²` hypotheses).
* `pathWeightedDens_integrable`: `F_N(s)` is integrable for `s ∈ [0,T]` (measurability from the
  joint measurability of `pathAction`, finiteness from `pathWeightedDens_polyWeight` at `p = 0`).
* `cube_weak_concrete_gi`: `cube_weak_concrete` with the antecedent `hGi` removed.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube


open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

/-- The prepared density has compact support (the corresponding source passage), without any `C²` hypothesis. -/
theorem hasCompactSupport_preparedDensityPS {N : ℕ} {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) :
    HasCompactSupport (preparedDensityPS (N := N) χ η R p f₀) := by
  have hS0 : IsCompact (phaseL ⁻¹' tsupport f₀) :=
    phaseL.toHomeomorph.isClosedEmbedding.isCompact_preimage hf₀.2.2.1
  have hKc : IsCompact (((fun z : Fin N → Space × Space => (fun i => (z i).1, fun i => (z i).2)))
      '' Set.pi univ fun _ => phaseL ⁻¹' tsupport f₀) :=
    (isCompact_univ_pi fun _ => hS0).image (by fun_prop)
  refine HasCompactSupport.intro hKc fun y hy => ?_
  by_contra hne
  apply hy
  refine ⟨fun i => (y.1 i, y.2 i), ?_, rfl⟩
  simp only [Set.mem_pi, mem_univ, true_implies]
  intro i
  by_contra hi
  apply hne
  have : f₀ (phase (y.1 i) (y.2 i)) = 0 := image_eq_zero_of_notMem_tsupport hi
  unfold preparedDensityPS
  rw [Finset.prod_eq_zero (Finset.mem_univ i) this]
  simp

/-- The prepared density is bounded and supported in a ball. -/
theorem preparedDensityPS_bdd_supp {N : ℕ} {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) :
    (∃ M₀ : ℝ, ∀ y, |preparedDensityPS (N := N) χ η R p f₀ y| ≤ M₀) ∧
      ∃ R' : ℝ, 0 ≤ R' ∧ ∀ y, preparedDensityPS (N := N) χ η R p f₀ y ≠ 0 → ‖y‖ ≤ R' := by
  have hc := continuous_preparedDensityPS (p := p) hf₀ hη hL hχ hR hN
  have hs := hasCompactSupport_preparedDensityPS (N := N) (χ := χ) (η := η) (R := R) (p := p) hf₀
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun y => by simpa [Real.norm_eq_abs] using hC y⟩
  · obtain ⟨R', hR'⟩ := hs.isCompact.isBounded.exists_norm_le
    refine ⟨max R' 0, le_max_right _ _, fun y hy => ?_⟩
    exact (hR' y (subset_tsupport _ hy)).trans (le_max_left _ _)


set_option maxHeartbeats 1600000 in
/-- **Integrability of the path-weighted endpoint density `F_N(s)`** on `[0,T]` (discharge of the
`hGi` antecedent of `cube_weak_concrete`): measurability from the joint measurability of the path
action and finiteness from `pathWeightedDens_polyWeight` with `p = 0`. -/
theorem pathWeightedDens_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ mΩ} [IsProbabilityMeasure P] {N : ℕ}
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) {M₀ : ℝ} (hG₀M : ∀ y, |G₀ y| ≤ M₀) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) (d : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {c₀ : ℝ}
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀) {s : ℝ} (hs : s ∈ Icc 0 T)
    (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun r => W' r ω) y s) = y)
    (hΨm : Measurable fun q : Ω × PS N => Ψ q.1 q.2) :
    Integrable (pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W' d s) := by
  have hpa := measurable_pathAction hW' hψ hξ hζ ha hb hbpos hE ν hVm hs.1
  have hq : Measurable fun q : Ω × PS N => (q.1, Ψ q.1 q.2) := measurable_fst.prodMk hΨm
  have hF : Measurable fun q : Ω × PS N =>
      G₀ (Ψ q.1 q.2) * Real.exp (-d * pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V
        (fun t => W' t q.1) s (Ψ q.1 q.2)) :=
    (hG₀m.comp hΨm).mul (Real.measurable_exp.comp (measurable_const.mul (hpa.comp hq)))
  have hmeas : AEStronglyMeasurable
      (pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W' d s) volume :=
    (hF.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := pathWeightedDens_polyWeight (P := P) hW' hψ hξ hζ ha hb hbpos hE hEM ν hG₀m
    hG₀M hR hsupp d hT hV0 0
  have := hC hs Ψ hΨ hΨm
  refine ⟨hmeas, ?_⟩
  simp only [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  simpa using this

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Concrete cube level-`k` weak marked equation, no integrability antecedent.** -/
theorem cube_weak_concrete_gi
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
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨Ψ, h1, h2, h3⟩ := cube_weak_concrete k m hW hψ hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB
    hB0 hν hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
  refine ⟨Ψ, h1, h2, h3 (fun s hs => ?_)⟩
  exact pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν hG₀m hM₀
    hR'0 hR' d hT.le hVm hV0 hs (Ψ s) (fun ω y => (h1 s hs.1 ω).2 y)
    (h2 s hs.1)

end TerminalFieldCoulomb.Cube
