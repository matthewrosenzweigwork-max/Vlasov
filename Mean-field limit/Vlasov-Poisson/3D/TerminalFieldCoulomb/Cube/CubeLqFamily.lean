import Mathlib
import TerminalFieldCoulomb.Cube.CubeS3Merge
import TerminalFieldCoulomb.Cube.CubeWeakFull
import TerminalFieldCoulomb.Cube.LqGeneralIdentity

/-!
# Adaptation of the concrete cube weak equation to `LqGeneralIdentity` (A72 route step 6)

* time-clamped (`tclamp T`) families `cubeHc`, `cubeJc`, `cubeCc`, `cubeS1c`, `cubeS2c`, `cubeS3c`
  (`S₃` = compensator + symmetrized diffusion source) in the shape of the `hweak` binder of
  `fixedChiIdentity_of_weak`;
* `cube_hweak_of_full`: the (symmetrized, unmerged) level-`k` weak equation on `[0,T]` gives
  `hweak` for the clamped families;
* `cube_hweak_concrete`: the concrete `hweak` at `F_N(s) = cubeDens …`, `w = cubeExpMark`,
  together with nonnegativity of the clamped `H_k`;
* `cube_lq_integrated_identity_lqRHS`: `lq_integrated_identity_lqRHS_of_weak` at the cube family.
  Remaining hypotheses are exactly the consumer obligations of A69 (regularity of `H_k`, joint
  measurability and continuous majorant of fluxes/sources, `ExhaustionData`, `hI1`–`hI4`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- The time-clamped level-`k` marked density `H_k(tclamp T s)`. -/
noncomputable def cubeHc (k m : ℕ) (T : ℝ) (G : ℝ → PS (k + m) → ℝ) (w : ℝ → Phase1 → ℝ)
    (s : ℝ) (Z : Fin k → Phase1) : ℝ :=
  markedMarginal k m (G (tclamp T s)) (w (tclamp T s)) Z

/-- The time-clamped retained-label flux `J`. -/
noncomputable def cubeJc (ψ : Space → ℝ) (ζ a : ℝ) (k m : ℕ) (T : ℝ) (G : ℝ → PS (k + m) → ℝ)
    (w : ℝ → Phase1 → ℝ) (s : ℝ) (Z : Fin k → Phase1) : Fin k → Space :=
  fluxJ ψ ζ a k m (G (tclamp T s)) (w (tclamp T s)) Z

/-- The time-clamped compensator flux `C`. -/
noncomputable def cubeCc (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space)
    (k m : ℕ) (T : ℝ) (G : ℝ → PS (k + m) → ℝ) (w : ℝ → Phase1 → ℝ) (s : ℝ)
    (Z : Fin k → Phase1) : Fin k → Space :=
  fun i => fluxC ψ ξ a b E (tclamp T s) (G (tclamp T s)) (w (tclamp T s)) Z i

/-- The time-clamped pair source `S₁`. -/
noncomputable def cubeS1c (ψ : Space → ℝ) (ζ a : ℝ) (k m : ℕ) (T : ℝ) (G : ℝ → PS (k + m) → ℝ)
    (w : ℝ → Phase1 → ℝ) (s : ℝ) (Z : Fin k → Phase1) : ℝ :=
  srcS1 ψ ζ a k m (G (tclamp T s)) (w (tclamp T s)) Z

/-- The time-clamped pair source `S₂`. -/
noncomputable def cubeS2c (ψ : Space → ℝ) (ζ a : ℝ) (k m : ℕ) (T : ℝ) (G : ℝ → PS (k + m) → ℝ)
    (w : ℝ → Phase1 → ℝ) (s : ℝ) (Z : Fin k → Phase1) : ℝ :=
  srcS2 ψ ζ a k m (G (tclamp T s)) (w (tclamp T s)) Z

/-- The time-clamped merged source `S₃` (compensator plus symmetrized diffusion source). -/
noncomputable def cubeS3c (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space)
    (d : ℝ) (g : ℝ → Phase1 → ℝ) (k m : ℕ) (T : ℝ) (G : ℝ → PS (k + m) → ℝ)
    (w : ℝ → Phase1 → ℝ) (S : ℝ → Phase1 → ℝ) (s : ℝ) (Z : Fin k → Phase1) : ℝ :=
  cubeS3 ψ ξ a b E d g (tclamp T s) k m (G (tclamp T s)) (w (tclamp T s)) (S (tclamp T s)) Z

/-- The concrete prescribed solution `u(s, z) = P_{s,T} h` used as the compensator profile. -/
noncomputable def cubeGp {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space) (ψ : Space → ℝ)
    (a : ℝ) (x : Space) (ℓ : Fin 3) (T : ℝ) : ℝ → Phase1 → ℝ :=
  fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T (testH ψ a x ℓ) (toPhaseL z)

/-- The `hweak` binder of `fixedChiIdentity_of_weak`, as a proposition: the level-`k` weak equation
with density `H`, fluxes `Jc`, `Cc` and sources `S1 S2 S3`. -/
def LevelWeakEq (k : ℕ) (ψ : Space → ℝ) (ζ a : ℝ) (N : ℕ) (E : ℝ → Space → Space) (T ν : ℝ)
    (H : ℝ → (Fin k → Phase1) → ℝ) (Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space)
    (S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ) : Prop :=
  ∀ ψt : (Fin k → Phase1) → ℝ, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
      ∀ t ∈ Icc 0 T, ∫ Z, ψt Z * H t Z = (∫ Z, ψt Z * H 0 Z) +
        ∫ s in Icc 0 t, ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H s Z) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Jc s Z i))) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Cc s Z i))) +
          (∫ Z, ψt Z * S1 s Z) + (∫ Z, ψt Z * S2 s Z) + ∫ Z, ψt Z * S3 s Z)

section Abstract

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {ν T : ℝ}

set_option maxHeartbeats 1600000 in
/-- **From the level-`k` weak equation on `[0,T]` to the `hweak` binder of `LqGeneralIdentity`**
(A72 step 6): clamping in time and merging `S₃`. -/
theorem cube_hweak_of_full (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) (hT : 0 < T) (d : ℝ)
    {G : ℝ → PS (k + m) → ℝ} {w S g : ℝ → Phase1 → ℝ}
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    {B : ℝ} (hB : 1 ≤ B) (hwc : ∀ s ∈ Icc 0 T, Continuous (w s))
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDg : ∀ s ∈ Icc 0 T, Continuous (fderiv ℝ (g s))) {Bg : ℝ}
    (hDgB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg)
    (hSc : ∀ s ∈ Icc 0 T, Continuous (S s)) {BS : ℝ} (hSB : ∀ s ∈ Icc 0 T, ∀ z, |S s z| ≤ BS)
    (hfull : ∀ {ψt : (Fin k → Phase1) → ℝ}, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
        ∀ t ∈ Icc 0 T,
        ∫ Z, ψt Z * markedMarginal k m (G t) (w t) Z =
          (∫ Z, ψt Z * markedMarginal k m (G 0) (w 0) Z) +
            ∫ s in Icc 0 t,
              ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a (k + m) E s Z *
                  markedMarginal k m (G s) (w s) Z) +
                (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxJ ψ ζ a k m (G s) (w s) Z i))) +
                (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxC ψ ξ a b E s (G s) (w s) Z i))) +
                (∫ Z, ψt Z * srcS1 ψ ζ a k m (G s) (w s) Z) +
                (∫ Z, ψt Z * srcS2 ψ ζ a k m (G s) (w s) Z) +
                (∫ Z, ψt Z * cubeCompSrc ψ ξ a b E d g s (G s) (w s) Z) +
                ∫ Z, ψt Z * cubeDiffSrcSym k m (G s) (w s) (S s) Z)) :
    ∀ ψt : (Fin k → Phase1) → ℝ, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
      ∀ t ∈ Icc 0 T, ∫ Z, ψt Z * cubeHc k m T G w t Z =
        (∫ Z, ψt Z * cubeHc k m T G w 0 Z) +
        ∫ s in Icc 0 t, ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a (k + m) E s Z *
            cubeHc k m T G w s Z) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (cubeJc ψ ζ a k m T G w s Z i))) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (cubeCc ψ ξ a b E k m T G w s Z i))) +
          (∫ Z, ψt Z * cubeS1c ψ ζ a k m T G w s Z) + (∫ Z, ψt Z * cubeS2c ψ ζ a k m T G w s Z) +
          ∫ Z, ψt Z * cubeS3c ψ ξ a b E d g k m T G w S s Z) := by
  intro ψt hψt hψc t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have key := hfull hψt hψc t ht
  obtain ⟨Cψ, hCψ⟩ := hψt.continuous.bounded_above_of_compact_support hψc
  simp only [cubeHc, tclamp_eq ht, tclamp_eq h0]
  rw [key]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have e : tclamp T s = s := tclamp_eq hsT
  simp only [cubeJc, cubeCc, cubeS1c, cubeS2c, cubeS3c, e]
  rw [integral_mul_cubeS3 hξ hψ ha hb hbpos hE (hGi s hsT) (hwc s hsT) hB (hwB s hsT)
    (hDg s hsT) (hDgB s hsT) d (hSc s hsT) (hSB s hsT) hψt.continuous (c := Cψ)
    (fun Z => by simpa using hCψ Z)]
  ring

end Abstract

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **The concrete cube level-`k` weak equation in the `hweak` shape of `LqGeneralIdentity`**
(A72 steps 4-6): for `F_N(s) = cubeDens`, `w = cubeExpMark`, compensator profile `cubeGp`, the
clamped families `cubeHc, cubeJc, cubeCc, cubeS1c, cubeS2c, cubeS3c` satisfy `LevelWeakEq`, and
`H_k ≥ 0` on `[0,T]`. -/
theorem cube_hweak_concrete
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
      (∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ cubeHc k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) s Z) ∧
      LevelWeakEq k ψ ζ a (k + m) (spaceMollify ρ E) T ν
        (cubeHc k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
        (cubeJc ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
        (cubeCc ψ ξ a b (spaceMollify ρ E) k m T
          (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
        (cubeS1c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
        (cubeS2c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
        (cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) k m T
          (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T))
          (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T))) := by
  obtain ⟨Ψ, h1, h2, h3⟩ := cube_weak_concrete_full k m hW hψ hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM
    hB hB0 hν hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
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
  refine ⟨Ψ, h1, h2, fun s hs Z => ?_, ?_⟩
  · have hsT : tclamp T s ∈ Icc 0 T := tclamp_mem hT.le s
    exact markedMarginal_nonneg k m (fun y => pathWeightedDens_nonneg P
      (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y) (fun z => (Real.exp_pos _).le) Z
  · refine cube_hweak_of_full (g := cubeGp P₂ Bm ν ρ E ψ a x ℓ T) hξ hψ ha hb hbpos
      m1.continuous hT d (fun s hs => ?_) (B := max B 1) (le_max_right B 1)
      (fun s hs => isC12On_continuous_slice hwg hs)
      (fun s hs z => (hB1 s hs z).trans (le_max_left _ _))
      (fun s hs => isC12On_continuous_fderiv_slice hgC hs) hDgB hSc hSB h3
    exact pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν hG₀m hM₀
      hR'0 hR' d hT.le hVm hV0 hs (Ψ s) (fun ω y => (h1 s hs.1 ω).2 y) (h2 s hs.1)

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **The integrated weighted `L^q` identity at the cube family** (A72 step 6, A69 consumer
route): `lq_integrated_identity_lqRHS_of_weak` instantiated at the clamped cube families. The
hypotheses `hHc` … `hI4` after the family equations are exactly the A69 consumer obligations:
joint continuity of `H_k`, `DH_k` and `C²` slices, joint measurability and continuous majorant of
fluxes and sources, `ExhaustionData`, and `hI1`–`hI4`. -/
theorem cube_lq_integrated_identity_lqRHS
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
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (hHdef : H = cubeHc k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (hJdef : Jc = cubeJc ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (hHc : Continuous (uncurry H))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (H s))
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hS1 : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2)
    (hS2 : Measurable fun p : ℝ × (Fin k → Phase1) => S2 p.1 p.2)
    (hS3 : Measurable fun p : ℝ × (Fin k → Phase1) => S3 p.1 p.2)
    {Mj : ℝ → (Fin k → Phase1) → ℝ} (hMc : Continuous (uncurry Mj))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Mj r Z ∧ ‖Cc r Z i‖ ≤ Mj r Z) ∧ |S1 r Z| ≤ Mj r Z ∧ |S2 r Z| ≤ Mj r Z ∧
        |S3 r Z| ≤ Mj r Z)
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) {q : ℝ} (hq : 2 ≤ q)
    {χe : ℕ → (Fin k → Phase1) → ℝ} (hχe : ∀ n, ContDiff ℝ 2 (χe n))
    (hχec : ∀ n, HasCompactSupport (χe n)) (hχe0 : ∀ n z, 0 ≤ χe n z)
    (hED : ExhaustionData (volume : Measure (Fin k → Phase1)) T χe
      (fun t z => (Real.exp (φ z) * H t z) ^ q)
      (fun r => lqA' ν φ (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (H r) (χe n) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)))
    (hI1 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φ (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1)))
    (hI2 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ q *
      (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) x) (volume : Measure (Fin k → Phase1)))
    (hI3 : ∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φ (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φ (H r)) x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫ +
      expWt φ (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φ x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫) (volume : Measure (Fin k → Phase1)))
    (hI4 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 1) *
      (Real.exp (φ x) * S1 r x + Real.exp (φ x) * S2 r x + Real.exp (φ x) * S3 r x))
      (volume : Measure (Fin k → Phase1)))
    ,    ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φ x) * H t x) ^ q =
      (∫ x, (Real.exp (φ x) * H 0 x) ^ q) +
        ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z)  := by
  obtain ⟨Ψ, h1, h2, hH0, hweak⟩ := cube_hweak_concrete k m hW hψ hξ hζ ha hb hbpos hρ hρc hρ0 hρ1
    hE hM hB hB0 hν hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
  obtain ⟨m1, -, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  refine ⟨Ψ, h1, h2, ?_⟩
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def hHc hHd hH2 hJm hCm hS1 hS2 hS3 Mj hMc
    hbd φ hφ q hq χe hχe hχec hχe0 hED hI1 hI2 hI3 hI4
  subst hHdef hJdef hCdef hS1def hS2def hS3def
  exact lq_integrated_identity_lqRHS_of_weak hT hψ hζ ha m1.continuous hHc hHd hH2 hH0 hJm hCm hS1
    hS2 hS3 hMc hbd hweak hφ hq hχe hχec hχe0 hED hI1 hI2 hI3 hI4

section CompBoundCube

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

set_option maxHeartbeats 1600000 in
/-- **The compensator bound at the cube family with `Gv := Bg`** (the corresponding source passage): for a nonnegative
integrable density `G`, nonnegative bounded continuous mark `w'`, and a profile `g` with
`‖fderiv ℝ (g s) z‖ ≤ Bg` (`Bg` from `hDgB` of `cube_presTransition_mark`),
`|cubeCompSrc| ≤ 2 k |d| b(s) Bg H_k` a.e. -/
theorem abs_cubeCompSrc_le_of_hDgB (hξ : IsClipProfile ξ) {G : PS (k + m) → ℝ} (hG : Integrable G)
    (hG0 : ∀ y, 0 ≤ G y) {w' : Phase1 → ℝ} (hwm : Measurable w') (hw0 : ∀ z, 0 ≤ w' z) {B : ℝ}
    (hwB : ∀ z, |w' z| ≤ B) {s : ℝ} (hbs : 0 < b s) {g : ℝ → Phase1 → ℝ} {Bg : ℝ}
    (hDgB : ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg) (d : ℝ) :
    ∀ᵐ Z, |cubeCompSrc ψ ξ a b E d g s G w' Z| ≤
      2 * k * |d| * b s * Bg * markedMarginal k m G w' Z := by
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hDgB 0)
  refine abs_cubeCompSrc_le_ae hξ hG hG0 hwm hw0 hwB hbs hBg0 (fun z c => ?_) d
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (g s) z) ((0 : Space), c)).trans ?_
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hDgB z) (norm_nonneg _)

end CompBoundCube

end TerminalFieldCoulomb.Cube
