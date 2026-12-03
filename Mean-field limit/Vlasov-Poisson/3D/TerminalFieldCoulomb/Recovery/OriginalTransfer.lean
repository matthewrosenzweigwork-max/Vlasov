import Mathlib
import TerminalFieldCoulomb.Recovery.OriginalTransferAux
import TerminalFieldCoulomb.Recovery.TransferOrdered
import TerminalFieldCoulomb.Recovery.SmoothPrepAccept
import TerminalFieldCoulomb.Hierarchy.RecAuxPath
import TerminalFieldCoulomb.Cube.CubeMultiplier

/-!
# `rec_original_transfer` (the corresponding source passage; advisory A91 steps (1)–(4))

Source (the corresponding source passage): for the original product sample with the acceptance variable of Section 2,
`D_N^* = N⁻¹ ∑ᵢ sup_s |Z_i^N(s) − Z_i^0(s)|²`; the rejection contribution is `C_T(R⁻¹ + N⁻¹)`,
the clipping failure on acceptance is `O_T(N⁻³)` (`eq:energycond`, Cauchy–Schwarz, `eq:noclip`),
on the remaining event `eq:auxpath` applies, and `κ ≤ C√ν`, `b(T)² ≤ ν`, `ν ≤ e^{−Γ_N}` give
`(1+R)^16 √ν ≤ C/R`. Conclusion: `E D_N^* ≤ C_T/R`.

`rec_original_transfer` states this for every `ν_N` in the frozen window (`ν_N > 0`, `ν_N → 0`,
`liminf log(N^{2/3}ν_N)/√(log N) > C_T`), for all `N ≥ N₀`, every probability space carrying a
standard launch and any global collision-free solution, with `R = R_N = exp(Γ_N/100)`; the window
constant and the rate constant are chosen before `ν`. Route (A91): `rec_transfer_generic_char_ord`
with `cG = 2`, its `L₀` together with those of `rec_noclip`, `rec_aux_path_vp` and
`accepted_law_enlarged_of_large`; the same `A` (from `rec_noclip`) in `rec_aux_path_vp`; both are
instantiated on the accepted space `(Ω × ℝ, P'[|𝒜])` through `exists_aux_accepted_sde`; the
mollifier `ψ` (`Cube.exists_radialMollifier`), the clip profile and the `C²` cuts are internal
choices of the proof and do not appear in the statement.

`div_RParam_eq_exp`: `C / R_N = C exp(−min(log(1/ν), log(N^{2/3}ν))/100)` (the frozen rate form).
-/

namespace TerminalFieldCoulomb.Recovery

open Set MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prep

/-- **`rec_original_transfer`** (the corresponding source passage): `E D_N^* ≤ C_T / R` with `R = R_N`. -/
theorem rec_original_transfer {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {T : ℝ} (hT : 0 < T)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
        (X V : ℝ≥0 → Ω → Fin N → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
        ∀ hS : IsGlobalCollisionFreeSolution P N (ν N) X₀ V₀ W X V,
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
            (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
          ENNReal.ofReal (C / RParam N (ν N)) := by
  obtain ⟨ψ, hψ⟩ := Cube.exists_radialMollifier
  have hξc := isClipProfile_smoothTransition
  obtain ⟨L1, hL1⟩ := rec_noclip hf₀ hf hfs hψ hT
  obtain ⟨L2, hL2⟩ := rec_aux_path_vp hf₀ hf hfs hψ hT hΦ
  obtain ⟨L3, hL3⟩ := rec_transfer_generic_char_ord hf₀ hT hf hfs hΦ
  obtain ⟨L4, hL4⟩ := accepted_law_enlarged_of_large.{0} hf₀
  set L : ℝ := max (max L1 L2) (max (max L3 L4) 0) with hLdef
  have hL1L : L1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL2L : L2 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL3L : L3 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hL4L : L4 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hL0 : 0 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A, hA, Cn, hCn, hnc⟩ := hL1 L hL1L
  obtain ⟨Caux, hCaux, hAux⟩ := hL2 L hL2L
  obtain ⟨Ca, hCa, haux⟩ := hAux A hA.le
  obtain ⟨CT, hCT0, htr⟩ := hL3 L hL3L 2 (by norm_num)
  obtain ⟨Cp, hCp, hprep⟩ := prep_parameters A T
  obtain ⟨N4, hN4⟩ := hL4 L hL4L
  obtain ⟨η, hη, hη2, hχ, hχ2⟩ := exists_smooth_cuts L
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (2 - s) with hχdef
  set K0 : ℝ := 2 ^ 16 * Real.exp 3 + 1 + 2 ^ 4 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨max (max Cn Ca) Cp, le_max_of_le_right hCp, CT * (2 + Caux * K0), by positivity,
    fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨c, hc, hw⟩ := hwin
  have hcn : Cn < c := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hc
  have hca : Ca < c := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hc
  have hcp : Cp < c := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨N1, hN1⟩ := hnc ν hpos hν0 ⟨c, hcn, hw⟩
  obtain ⟨N2, hN2⟩ := haux ν hpos hν0 ⟨c, hca, hw⟩
  obtain ⟨hlim1, -, hb3, hbasic⟩ := hprep ν hpos hν0 ⟨c, hcp, hw⟩
  have hΓ := tendsto_gammaN_atTop hpos hν0 (hCp.trans_lt hcp) hw
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ N4 ≤ N ∧ ν N ≤ 1 ∧ 0 ≤ gammaN N (ν N) ∧
      aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) ≤ Real.exp 3 ∧
      bParam A N (ν N) T ^ 2 ≤ ν N := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N4, hbasic,
      hΓ.eventually (eventually_ge_atTop 0), hb3, eventually_bParam_sq_le A T hpos hlim1]
      with N h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3.2.2.2.1, h4, h5, h6⟩
  obtain ⟨N5, hN5⟩ := eventually_atTop.1 hev
  refine ⟨max (max N1 N2) N5, fun N hN Ω _ P _ X₀ V₀ W X V hL hS => ?_⟩
  obtain ⟨hN1', hN4', hν1, hΓ0, ha3, hbT⟩ := hN5 N ((le_max_right _ _).trans hN)
  have hνN : 0 < ν N := hpos N hN1'
  set R : ℝ := RParam N (ν N) with hRdef
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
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
      (aParam_pos hN1' hνN) (continuous_bParam A N (ν N)) (fun s => bParam_pos A s hN1' hνN hν1)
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
  have hNN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNN2 : N2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hbad := (hN1 N hNN1 Q ℱ hBF (ae_of_all _ fun _ _ => rfl) hξc hη hη2 hχ hχ2 hhalf hY₀
    hsol hτtop hYU' hlawY).1
  have hauxN := hN2 N hNN2 Q ℱ hBF (ae_of_all _ fun _ _ => rfl) hξc hη hη2 hχ hχ2 hhalf hY₀
    hsol hτtop hYU' hlawY
  -- the `Za`-ready path, the good event and `hag`
  have hc := continuousOn_accPath hYc
  have hm := measurable_accPath hτm hYm
  set Y' : ℝ → Ω × ℝ → PS N := accPath τ Y with hY'def
  set Za : Fin N → Ω × ℝ → PathSpace T :=
    fun i ω' => auxPathOf T (fun s => Y' s ω') (hc ω' T) i with hZadef
  have hY'ae : ∀ᵐ ω' ∂Q, ∀ s, Y' s ω' = Y s ω' := by
    filter_upwards [hτtop] with ω' h s
    simp only [hY'def, accPath, h, ↓reduceIte]
  have hY'path : ∀ᵐ ω' ∂Q, HRS.IsPathSolution
      (auxDrift ψ (fun s => Real.smoothTransition ((4 - s) / 3)) (aParam N (ν N))
        (bParam A N (ν N)) (clampField 1 f T) N) (noiseVec N (ν N))
      (noisePath fun t i => W i t ω'.1) ((X₀ ω'.1, V₀ ω'.1) : PS N) (τ ω')
      fun t => Y' t ω' := by
    filter_upwards [hYpath, hτtop] with ω' h1 h2
    simpa only [hY'def, accPath, h2, ↓reduceIte] using h1
  have hY'U : ∀ᵐ ω' ∂Q, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω' → Y' t ω' ∈ noColl N := by
    filter_upwards [hτtop] with ω' h2
    simpa only [hY'def, accPath, h2, ↓reduceIte] using hYU ω'
  obtain ⟨hGm, hag⟩ := hag_noClip_accepted (X := X) (V := V) hη hL0 hχ hR0 hN1' hL hS hψ hξc
    (aParam_pos hN1' hνN) (continuous_bParam A N (ν N)) (fun s => bParam_pos A s hN1' hνN hν1)
    hE.continuous hT.le hY'path hY'U hm (fun ω' t _ _ => hc ω' t) (hτm T) (Za := Za)
    (fun _ _ _ => rfl)
  set G : Set (Ω × ℝ) := {ω' | (T : WithTop ℝ) < τ ω' ∧ NoClipOn ψ (aParam N (ν N))
    (bParam A N (ν N)) (clampField 1 f T) N (fun s => Y' s ω') T} with hGdef
  -- `Q(Gᶜ) ≤ 2 / N⁸`
  have hclip : Q Gᶜ ≤ ENNReal.ofReal (2 / (N : ℝ) ^ 8) := by
    refine (measure_mono_ae ?_).trans hbad
    filter_upwards [hY'ae] with ω' h hω
    have e : (fun s => Y' s ω') = fun s => Y s ω' := funext h
    simpa only [hGdef, mem_compl_iff, mem_ofPred_eq, e] using hω
  -- `haux`: the auxiliary path bound in path-space form
  set ε : ℝ := Caux * ((1 + RParam N (ν N)) ^ 16 *
    Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) + bParam A N (ν N) T ^ 2 +
    (1 + RParam N (ν N)) ^ 4 * Real.sqrt (ν N)) with hεdef
  have hε0 : 0 ≤ ε := by
    have hk : 0 ≤ Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) := by
      unfold Comparison.kappa; exact Real.rpow_nonneg (aParam_pos hN1' hνN).le _
    have : 0 ≤ 1 + RParam N (ν N) := by linarith
    positivity
  have haux : ∫⁻ ω', (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
      (characteristicPath T f Φ hΦ (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2 ∂Q ≤
      ENNReal.ofReal ε := by
    refine le_trans (lintegral_mono_ae ?_) hauxN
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
  -- `rec_transfer_generic_ord` and the rate
  have hmain := htr η hη χ hχ N hN1' R hR0 hRN Ω P X₀ V₀ W X V (ν N) hνN hν1 hL hS ε hε0 Za G
    hGm hag haux (by simpa using hclip)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hεle : ε ≤ Caux * K0 / R := aux_rate_le_div_RParam hN1' hνN hΓ0 ha3 hbT hCaux
  have hNR : (N : ℝ)⁻¹ ≤ R⁻¹ := inv_anti₀ hR0 hRN
  calc CT * (R⁻¹ + (N : ℝ)⁻¹ + ε) ≤ CT * (R⁻¹ + R⁻¹ + Caux * K0 / R) := by gcongr
    _ = CT * (2 + Caux * K0) / R := by field_simp; ring

/-- The rate `1/R_N` in the frozen form (the corresponding source passage, the corresponding source passage). -/
theorem div_RParam_eq_exp (C : ℝ) (N : ℕ) (ν : ℝ) :
    C / RParam N ν = C * Real.exp (-(min (Real.log (1 / ν))
      (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν))) / 100) := by
  unfold RParam gammaN
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]

end TerminalFieldCoulomb.Recovery
