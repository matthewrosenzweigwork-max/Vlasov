import Mathlib
import TerminalFieldCoulomb.Cube.UnclippedAuxPath
import TerminalFieldCoulomb.Recovery.OriginalTransfer
import TerminalFieldCoulomb.Potential.SelfConvolution

/-!
# The original-law transfer for the cube window (`cube_unclipped`, the corresponding source passage)

Source (the corresponding source passage): "...(eq:auxpath) and the original-law argument following it prove both
conclusions" (with the Section 6 no-clip event, DEPGRAPH edges `rec_transfer_generic`,
`rec_assembly_generic`).

`cube_original_transfer` is the cube-window analogue of `Recovery.rec_original_transfer` along the
remaining indices `L ≤ (log N)^{3/4}`: `E D_N^* ≤ C / R_N`.  It composes

* `cube_aux_path_vp` (`rec_aux_path` / `pair_impulse_exact`, eq:auxpath on the accepted space),
* `Recovery.rec_transfer_generic_char_ord` (the original-law argument),
* `Recovery.hag_noClip_accepted` (exact = auxiliary on the no-clip event, by the proved
  uniqueness/transfer lemmas),
* `Recovery.exists_aux_accepted_sde` and `accepted_law_enlarged_of_large` (the accepted space).

This transfer lemma uses a no-clip estimate `hnc` as a local hypothesis, analogous to the first
conjunct of `rec_noclip`. The cube-window theorem supplies that estimate from the occupation,
residual and failure-probability estimates. Along the remaining
indices, on the accepted space, the probability that the clip is active on `[0, T]` (or the
auxiliary lifetime is `≤ T`) is at most `c_G / N^8`, with the excess-cut parameter `L ≥ L₁` chosen
first, the threshold `C_T'` and `c_G` before `ν`, the clip profile fixed to
`ξ₀ s = smoothTransition ((4 - s)/3)` (the one used by `exists_aux_accepted_sde`), and for every
auxiliary solution of the cube-window auxiliary system
`auxDrift (φ*φ) ξ₀ aC (fun _ => bC) (clampField 1 f T) N` with no collision before `τ` for every
`ω`.
-/

open Set MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Recovery

namespace TerminalFieldCoulomb.Cube

/-- **`cube_original_transfer`** (the corresponding source passage): `E D_N^* ≤ C_T / R_N` on the remaining indices, given the
no-clip output `hnc` of `cube_iteration`. -/
theorem cube_original_transfer {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ Metric.closedBall (0 : Space) (1 / 2)) {T : ℝ} (hT : 0 < T)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ)
    (hnc : ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∃ CTp : ℝ, 0 ≤ CTp ∧ ∃ cG : ℝ, 0 ≤ cG ∧
      ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, CTp < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
      ∀ᶠ N : ℕ in remainingIndices ν,
        ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ mΩ) {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
          (_hW : HRS.IsBrownianFiltration P ℱ W)
          {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
          (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
          {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
          {Y : ℝ → Ω → PS N}
          (_hY : HRS.IsAdditiveSDESolution P ℱ W
            (auxDrift (selfConv φ) (fun s => Real.smoothTransition ((4 - s) / 3)) (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
            (noiseVec N (ν N)) Y₀ τ Y)
          (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
          (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
          (_hlaw : P.map Y₀ = volume.withDensity fun y =>
            ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
          P {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn (selfConv φ) (aC N (ν N))
            (fun _ => bC N (ν N)) (clampField 1 f T) N (fun s => Y s ω) T)} ≤
            ENNReal.ofReal (cG / (N : ℝ) ^ 8)) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
      ∀ᶠ N : ℕ in remainingIndices ν,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
        (X V : ℝ≥0 → Ω → Fin N → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
        ∀ hS : IsGlobalCollisionFreeSolution P N (ν N) X₀ V₀ W X V,
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
            (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
          ENNReal.ofReal (C / RParam N (ν N)) := by
  have hξc := isClipProfile_smoothTransition
  have hψ := isRadialMollifier_selfConv hφ.smooth hφ.radial hφ.nonneg hφ.integral_eq_one hφs
  obtain ⟨L1, hL1⟩ := hnc
  obtain ⟨L2, hL2⟩ := cube_aux_path_vp hf₀ hf hfs hψ hT hΦ
  obtain ⟨L3, hL3⟩ := rec_transfer_generic_char_ord hf₀ hT hf hfs hΦ
  obtain ⟨L4, hL4⟩ := accepted_law_enlarged_of_large.{0} hf₀
  set L : ℝ := max (max L1 L2) (max (max L3 L4) 0) with hLdef
  have hL1L : L1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL2L : L2 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL3L : L3 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hL4L : L4 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hL0 : 0 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨CTp, hCTp, cG, hcG, hnc'⟩ := hL1 L hL1L
  obtain ⟨Caux, hCaux, hAux⟩ := hL2 L hL2L
  obtain ⟨CT, hCT0, htr⟩ := hL3 L hL3L cG hcG
  obtain ⟨N4, hN4⟩ := hL4 L hL4L
  obtain ⟨η, hη, hη2, hχ, hχ2⟩ := exists_smooth_cuts L
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (2 - s) with hχdef
  refine ⟨CTp, hCTp, CT * (2 + Caux), by positivity, fun ν hpos hν0 hwin => ?_⟩
  have hncN := hnc' ν hpos hν0 hwin
  have hauxN := hAux ν hpos hν0 hCTp hwin
  obtain ⟨c, hc, hcL⟩ := hwin
  have hcond' : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ) :=
    ⟨c, lt_of_le_of_lt hCTp hc, hcL⟩
  have hev := cube_parameters_eventually hpos (remainingIndices_le ν)
    (remainingIndices_eventually ν) hcond'
  have hN4ev : ∀ᶠ N in remainingIndices ν, N4 ≤ N :=
    (remainingIndices_le ν) (eventually_ge_atTop N4)
  filter_upwards [hev, hN4ev, hncN, hauxN] with N h hN4' hncNN hauxNN
  intro Ω _ P _ X₀ V₀ W X V hL hS
  obtain ⟨hLpos, hL3', ha, ha1, hasq, hν1, hq4, hqJ, ha3, hainv, hk1, hk2, hqb, hb2, hΓ, hRdef,
    -⟩ := h
  have hN1' : 1 ≤ N := by
    by_contra h0
    have : N = 0 := by omega
    subst this
    simp [Lc] at hLpos
  have hνN : 0 < ν N := hpos N hN1'
  have hq0 : (0 : ℝ) < qC N := by linarith
  have hbpos : 0 < bC N (ν N) := by
    unfold bC; exact div_pos (Real.sqrt_pos.2 hνN) hq0
  set R : ℝ := RParam N (ν N) with hRdef'
  have hR1 : 1 ≤ R := by
    have : 0 ≤ gammaN N (ν N) := by rw [hΓ]; exact hLpos.le
    exact Real.one_le_exp (by positivity)
  have hR0 : 0 < R := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hRN : R ≤ N := (RParam_le_rpow hN1' hνN).trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hNr (show (1 / 300 : ℝ) ≤ 1 by norm_num))
  obtain ⟨hhalf, hlawZ⟩ := hN4 η hη χ hχ N hN4' hN1' R hR1 P X₀ V₀ W hL
  set P' : Measure (Ω × ℝ) := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hP'def
  set 𝒜 : Set (Ω × ℝ) := {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)} with h𝒜
  have hp : P' 𝒜 ≠ 0 := by
    intro h0; rw [measureReal_def, h0] at hhalf; norm_num at hhalf
  obtain ⟨hE, M, hM⟩ := vpField_lip_bounded (E := clampField 1 f T) hT.le hf hfs (Or.inl rfl)
  obtain ⟨hQp, ℱ, W', Y₀, τ, Y, hBF, hY₀, hY₀ae, hsol, hτtop, hYU, hYpath, hYm, hYc, hτm⟩ :=
    exists_aux_accepted_sde (P := P) (W := W) (V₀ := V₀) (ν := ν N) hη hL0 hχ hR0 hN1' hL hψ hξc
      ha continuous_const (fun _ => hbpos)
      hE (fun _ => ⟨M, fun s _ x => hM s x⟩) hνN.le hp
  set Q : Measure (Ω × ℝ) := P'[|𝒜] with hQdef
  have hZm : Measurable fun ω' : Ω × ℝ => ((X₀ ω'.1, V₀ ω'.1) : PS N) :=
    hL.1.comp measurable_fst
  have hlawY : Q.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS χ η R (P'.real 𝒜) f₀ y) := by
    rw [Measure.map_congr hY₀ae]
    exact map_eq_preparedLaw_of_phase hZm hlawZ
  have hYU' : ∀ᵐ ω' ∂Q, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω' → Y t ω' ∈ noColl N :=
    Eventually.of_forall hYU
  have hbad := hncNN Q ℱ hBF hη hη2 hχ hχ2 hhalf hY₀
    hsol hτtop hYU hlawY
  have hauxQ := hauxNN Q ℱ hBF (ae_of_all _ fun _ _ => rfl) hξc hη hη2 hχ hχ2 hhalf hY₀
    hsol hτtop hYU' hlawY
  have hc := continuousOn_accPath hYc
  have hm := measurable_accPath hτm hYm
  set Y' : ℝ → Ω × ℝ → PS N := accPath τ Y with hY'def
  set Za : Fin N → Ω × ℝ → PathSpace T :=
    fun i ω' => auxPathOf T (fun s => Y' s ω') (hc ω' T) i with hZadef
  have hY'ae : ∀ᵐ ω' ∂Q, ∀ s, Y' s ω' = Y s ω' := by
    filter_upwards [hτtop] with ω' h s
    simp only [hY'def, accPath, h, ↓reduceIte]
  have hY'path : ∀ᵐ ω' ∂Q, HRS.IsPathSolution
      (auxDrift (selfConv φ) (fun s => Real.smoothTransition ((4 - s) / 3)) (aC N (ν N))
        (fun _ => bC N (ν N)) (clampField 1 f T) N) (noiseVec N (ν N))
      (noisePath fun t i => W i t ω'.1) ((X₀ ω'.1, V₀ ω'.1) : PS N) (τ ω')
      fun t => Y' t ω' := by
    filter_upwards [hYpath, hτtop] with ω' h1 h2
    simpa only [hY'def, accPath, h2, ↓reduceIte] using h1
  have hY'U : ∀ᵐ ω' ∂Q, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω' → Y' t ω' ∈ noColl N := by
    filter_upwards [hτtop] with ω' h2
    simpa only [hY'def, accPath, h2, ↓reduceIte] using hYU ω'
  obtain ⟨hGm, hag⟩ := hag_noClip_accepted (X := X) (V := V) hη hL0 hχ hR0 hN1' hL hS hψ hξc
    ha continuous_const (fun _ => hbpos)
    hE.continuous hT.le hY'path hY'U hm (fun ω' t _ _ => hc ω' t) (hτm T) (Za := Za)
    (fun _ _ _ => rfl)
  set G : Set (Ω × ℝ) := {ω' | (T : WithTop ℝ) < τ ω' ∧ NoClipOn (selfConv φ) (aC N (ν N))
    (fun _ => bC N (ν N)) (clampField 1 f T) N (fun s => Y' s ω') T} with hGdef
  have hclip : Q Gᶜ ≤ ENNReal.ofReal (cG / (N : ℝ) ^ 8) := by
    refine (measure_mono_ae ?_).trans hbad
    filter_upwards [hY'ae] with ω' h hω
    have e : (fun s => Y' s ω') = fun s => Y s ω' := funext h
    simpa only [hGdef, mem_compl_iff, mem_ofPred_eq, e] using hω
  set ε : ℝ := Caux / R with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have haux : ∫⁻ ω', (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
      (characteristicPath T f Φ hΦ (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2 ∂Q ≤
      ENNReal.ofReal ε := by
    refine le_trans (lintegral_mono_ae ?_) hauxQ
    filter_upwards [hY'ae, hY₀ae] with ω' h1 h2
    simp only [h2]
    gcongr with i
    calc edist (Za i ω') (characteristicPath T f Φ hΦ (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2
        ≤ (⨆ s : Icc (0 : ℝ) T, edist (Za i ω' s)
            (characteristicPath T f Φ hΦ (phase (X₀ ω'.1 i) (V₀ ω'.1 i)) s)) ^ 2 :=
          pow_le_pow_left₀ zero_le (edist_pathSpace_le_iSup _ _) 2
      _ = ⨆ s : Icc (0 : ℝ) T, edist (Za i ω' s)
            (characteristicPath T f Φ hΦ (phase (X₀ ω'.1 i) (V₀ ω'.1 i)) s) ^ 2 :=
          ENNReal.iSup_pow_of_ne_zero two_ne_zero _
      _ = _ := by
          rw [iSup_subtype']
          refine iSup_congr fun s => ?_
          show edist (phase ((Y' s ω').1 i) ((Y' s ω').2 i))
            (Φ (phase (X₀ ω'.1 i) (V₀ ω'.1 i)) s) ^ 2 = _
          rw [h1 s, ← Prep.phase_pos_vel (Φ (phase (X₀ ω'.1 i) (V₀ ω'.1 i)) s), edist_phase_sq_eq]
          rfl
  have hmain := htr η hη χ hχ N hN1' R hR0 hRN Ω P X₀ V₀ W X V (ν N) hνN hν1 hL hS ε hε0 Za G
    hGm hag haux hclip
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hNR : (N : ℝ)⁻¹ ≤ R⁻¹ := inv_anti₀ hR0 hRN
  calc CT * (R⁻¹ + (N : ℝ)⁻¹ + ε) ≤ CT * (R⁻¹ + R⁻¹ + Caux / R) := by gcongr
    _ = CT * (2 + Caux) / R := by field_simp; ring

end TerminalFieldCoulomb.Cube
