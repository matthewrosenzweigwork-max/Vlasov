import Mathlib
import TerminalFieldCoulomb.Recovery.Assembly
import TerminalFieldCoulomb.Recovery.SpaceExtension
import TerminalFieldCoulomb.Recovery.TransferPrep
import TerminalFieldCoulomb.Recovery.TransferEnergy
import TerminalFieldCoulomb.Recovery.TransferBound
import TerminalFieldCoulomb.Recovery.AcceptSlices
import TerminalFieldCoulomb.Recovery.ProductLint
import TerminalFieldCoulomb.Hierarchy.Acceptance
import TerminalFieldCoulomb.Hierarchy.AuxGlobal
import TerminalFieldCoulomb.Recovery.TransferGeneric

/-!
# `rec_transfer_generic` with the order `∃ L₀, ∀ L ≥ L₀, ∀ cG ≥ 0, ∃ CT` (advisory A28(1))

Binder movement only: `L₀` (from `acceptance_prep`) does not depend on `cG`; the proof is the one of
`Recovery.rec_transfer_generic`.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence

section Main

set_option maxHeartbeats 1600000 in
/-- **`rec_transfer_generic`** with the quantifier order `∃ L₀, ∀ L ≥ L₀, ∀ cG ≥ 0, ∃ CT` (A28(1)). -/
theorem rec_transfer_generic_ord {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {T : ℝ} (hT : 0 ≤ T)
    {Φ' : Phase → PathSpace T} (hΦ : Continuous Φ') :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ cG : ℝ, 0 ≤ cG → ∃ CT : ℝ, 0 ≤ CT ∧ ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, 1 ≤ N → ∀ R : ℝ, 0 < R → R ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
        (X V : ℝ≥0 → Ω → Fin N → Space) (ν : ℝ), 0 < ν → ν ≤ 1 →
        IsStandardLaunch P N f₀ X₀ V₀ W →
        ∀ hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V,
        ∀ (ε : ℝ), 0 ≤ ε → ∀ (Za : Fin N → Ω × ℝ → PathSpace T) (G : Set (Ω × ℝ)),
        MeasurableSet G →
        (∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))),
          ω'.2 < acceptFactor χ η R N (X₀ ω'.1) → ω' ∈ G →
            ∀ i, Za i ω' = particlePath T X V hS.2.1 ω'.1 i) →
        ∫⁻ ω', (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
            (Φ' (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2
          ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) ≤ ENNReal.ofReal ε →
        ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) Gᶜ ≤
          ENNReal.ofReal (cG / (N : ℝ) ^ 8) →
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
            (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
          ENNReal.ofReal (CT * (R⁻¹ + (N : ℝ)⁻¹ + ε)) := by
  obtain ⟨BX, B0, hBX0, hB00, hBX, hB0⟩ := exists_support_bounds hf₀ hΦ
  obtain ⟨L₀, hL₀⟩ := acceptance_prep hf₀
  refine ⟨max L₀ 0, fun L hL cG hcG => ?_⟩
  have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨C, C₀, hC0, hCP⟩ := hL₀ L hLL₀
  set c₁ : ℝ := 4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hcE := energyCondConst_nonneg hT
  set K₀ : ℝ := 2 * c₁ ^ 2 * (1 + energyCondConst T * (1 + (C₀ + 1) ^ 2)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨c₁ * (1 + energyCondConst T) * C + 1 + Real.sqrt (cG * K₀), by positivity, ?_⟩
  intro η hη χ hχ N hN R hR hRN Ω _ P _ X₀ V₀ W X V ν hν hν1 hL hS ε hε Za G hG hag haux hclip
  have hU := isProbabilityMeasure_unif
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hP', hπ, hL', hsm, hξ, hind, hind2⟩ := enlarge_launch hL
  set P' : Measure (Ω × ℝ) := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hP'def
  set a : (Fin N → Space) → ℝ := acceptFactor χ η R N with hadef
  have ha : Measurable a := (contDiff_acceptFactor hη hL0 hχ hR hN).continuous.measurable
  set 𝒜 : Set (Ω × ℝ) := {ω' | ω'.2 < a (X₀ ω'.1)} with h𝒜
  have h𝒜m : MeasurableSet 𝒜 :=
    measurableSet_lt measurable_snd (ha.comp (measurable_fst.comp (hL.1.comp measurable_fst)))
  have hGc : MeasurableSet Gᶜ := hG.compl
  obtain ⟨-, h2, h3⟩ := (hCP η hη χ hχ N hN R hR P' (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1)
    (fun i t ω' => W i t ω'.1) Prod.snd hL' hsm hξ hind2)
  have hDm := measurable_Dstar hL hS hΦ
  set D : Ω → ℝ≥0∞ := Dstar T Φ' X V hS.2.1 X₀ V₀ with hD
  have hDm' : Measurable fun ω' : Ω × ℝ => D ω'.1 := hDm.comp measurable_fst
  -- decomposition
  have hsplit : ∫⁻ ω, D ω ∂P =
      ∫⁻ ω', {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2}.indicator (fun ω' => D ω'.1) ω' ∂P' +
      ∫⁻ ω', 𝒜.indicator (fun ω' => D ω'.1) ω' ∂P' := by
    have hSrej : MeasurableSet {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2} :=
      measurableSet_le (ha.comp (measurable_fst.comp (hL.1.comp measurable_fst))) measurable_snd
    rw [← lintegral_add_left (hDm'.indicator hSrej),
      ← lintegral_comp_fst_unif (P := P) D]
    refine lintegral_congr fun ω' => ?_
    by_cases hlt : ω'.2 < a (X₀ ω'.1)
    · have : ¬ a (X₀ ω'.1) ≤ ω'.2 := not_le.2 hlt
      simp [Set.indicator, h𝒜, hlt, this]
    · have : a (X₀ ω'.1) ≤ ω'.2 := not_lt.1 hlt
      simp [Set.indicator, h𝒜, hlt, this]
  -- rejected part
  have hrej := reject_bound hL hf₀ hN hν.le hν1 hS hT hΦ hBX0 hB00 hBX hB0 ha
  have hrej2 : ∫⁻ ω', {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2}.indicator (fun ω' => D ω'.1) ω' ∂P' ≤
      ENNReal.ofReal (c₁ * (1 + energyCondConst T) * C * (R⁻¹ + (N : ℝ)⁻¹)) := by
    refine hrej.trans ?_
    calc _ ≤ ENNReal.ofReal (c₁ * (1 + energyCondConst T)) * ENNReal.ofReal (C / R + C / N) :=
          mul_le_mul' le_rfl h2
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- accepted part
  have hRN1 : R / N ≤ 1 := (div_le_one hN0).2 hRN
  have hacc : ∀ᵐ ω' ∂P', ω'.2 < a (X₀ ω'.1) →
      fullEnergy N (X₀ ω'.1) (V₀ ω'.1) ≤ C₀ + 1 := by
    filter_upwards [h3] with ω' h hlt
    exact (h hlt).2.trans (by linarith)
  have h2nd := accept_second_moment hL hf₀ hN hν.le hν1 hS hT hΦ hBX0 hB00 hBX hB0 ha hacc
  rw [lintegral_indicator h𝒜m] at h2nd
  -- first part: aux path
  have hauxset := lintegral_le_of_cond _ haux
  set Daux : Ω × ℝ → ℝ≥0∞ := fun ω' => (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
    (Φ' (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2 with hDaux
  have hP𝒜1 : P' 𝒜 ≤ 1 := prob_le_one
  have hacc1 : ∫⁻ ω' in 𝒜 ∩ G, D ω'.1 ∂P' ≤ ENNReal.ofReal ε := by
    calc ∫⁻ ω' in 𝒜 ∩ G, D ω'.1 ∂P' = ∫⁻ ω' in 𝒜 ∩ G, Daux ω' ∂P' := by
          refine lintegral_congr_ae ((ae_restrict_iff' (h𝒜m.inter hG)).2 ?_)
          filter_upwards [hag] with ω' h hω'
          simp only [hD, Dstar, hDaux]
          simp only [h hω'.1 hω'.2]
      _ ≤ ∫⁻ ω' in 𝒜, Daux ω' ∂P' := lintegral_mono_set inter_subset_left
      _ ≤ _ := hauxset
  -- second part: clipping failure
  have hq := measure_inter_le_of_cond h𝒜m hclip
  have hcs := lintegral_inter_le_cs (μ := P') h𝒜m hGc hDm'
  have h2nd' : ∫⁻ ω' in 𝒜, D ω'.1 ^ 2 ∂P' ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * K₀) * P' 𝒜 := h2nd
  set q : ℝ≥0∞ := ENNReal.ofReal (cG / (N : ℝ) ^ 8) with hqdef
  set Kc : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) ^ 2 * K₀) with hKcdef
  have hsq : Real.sqrt (cG / (N : ℝ) ^ 8 * ((N : ℝ) ^ 2 * K₀)) ≤ Real.sqrt (cG * K₀) * (N : ℝ)⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow,
      show cG / (N : ℝ) ^ 8 * ((N : ℝ) ^ 2 * K₀) = cG * K₀ * ((N : ℝ) ^ 2 / (N : ℝ) ^ 8) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
    nlinarith [pow_pos hN0 4]
  have hacc2 : ∫⁻ ω' in 𝒜 ∩ Gᶜ, D ω'.1 ∂P' ≤
      ENNReal.ofReal (Real.sqrt (cG * K₀) * (N : ℝ)⁻¹) := by
    calc ∫⁻ ω' in 𝒜 ∩ Gᶜ, D ω'.1 ∂P'
        ≤ (P' (𝒜 ∩ Gᶜ)) ^ (1 / 2 : ℝ) * (∫⁻ ω' in 𝒜, D ω'.1 ^ 2 ∂P') ^ (1 / 2 : ℝ) := hcs
      _ ≤ (P' 𝒜 * q) ^ (1 / 2 : ℝ) * (Kc * P' 𝒜) ^ (1 / 2 : ℝ) := by
          gcongr
      _ ≤ q ^ (1 / 2 : ℝ) * Kc ^ (1 / 2 : ℝ) := by
          gcongr
          · exact (mul_le_mul_left hP𝒜1 q).trans_eq (one_mul q)
          · exact (mul_le_mul_right hP𝒜1 Kc).trans_eq (mul_one Kc)
      _ = (q * Kc) ^ (1 / 2 : ℝ) := (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm
      _ = ENNReal.ofReal (Real.sqrt (cG / (N : ℝ) ^ 8 * ((N : ℝ) ^ 2 * K₀))) := by
          rw [hqdef, hKcdef, ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsq
  -- assembly
  have hsplit2 : ∫⁻ ω', 𝒜.indicator (fun ω' => D ω'.1) ω' ∂P' =
      ∫⁻ ω' in 𝒜 ∩ G, D ω'.1 ∂P' + ∫⁻ ω' in 𝒜 ∩ Gᶜ, D ω'.1 ∂P' := by
    rw [lintegral_indicator h𝒜m, ← lintegral_inter_add_sdiff (fun ω' => D ω'.1) 𝒜 hG, Set.sdiff_eq]
  have hs0 : 0 ≤ Real.sqrt (cG * K₀) := Real.sqrt_nonneg _
  have hA0 : 0 ≤ c₁ * (1 + energyCondConst T) * C := by positivity
  calc ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
        (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P = ∫⁻ ω, D ω ∂P := rfl
    _ ≤ ENNReal.ofReal (c₁ * (1 + energyCondConst T) * C * (R⁻¹ + (N : ℝ)⁻¹)) +
        (ENNReal.ofReal ε + ENNReal.ofReal (Real.sqrt (cG * K₀) * (N : ℝ)⁻¹)) := by
        rw [hsplit, hsplit2]
        exact add_le_add hrej2 (add_le_add hacc1 hacc2)
    _ = ENNReal.ofReal (c₁ * (1 + energyCondConst T) * C * (R⁻¹ + (N : ℝ)⁻¹) + (ε +
          Real.sqrt (cG * K₀) * (N : ℝ)⁻¹)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hε (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hr : 0 ≤ R⁻¹ := by positivity
        have hn : 0 ≤ (N : ℝ)⁻¹ := by positivity
        nlinarith [mul_nonneg hA0 hε, mul_nonneg hs0 hr, mul_nonneg hs0 hε, mul_nonneg hA0 hr,
          mul_nonneg hA0 hn, mul_nonneg hs0 hn]

/-- `rec_transfer_generic_ord` for the deterministic characteristic map `Φ⁰`. -/
theorem rec_transfer_generic_char_ord {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {T : ℝ}
    (hT : 0 < T) {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ)
    :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ cG : ℝ, 0 ≤ cG → ∃ CT : ℝ, 0 ≤ CT ∧ ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, 1 ≤ N → ∀ R : ℝ, 0 < R → R ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
        (X V : ℝ≥0 → Ω → Fin N → Space) (ν : ℝ), 0 < ν → ν ≤ 1 →
        IsStandardLaunch P N f₀ X₀ V₀ W →
        ∀ hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V,
        ∀ (ε : ℝ), 0 ≤ ε → ∀ (Za : Fin N → Ω × ℝ → PathSpace T) (G : Set (Ω × ℝ)),
        MeasurableSet G →
        (∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))),
          ω'.2 < acceptFactor χ η R N (X₀ ω'.1) → ω' ∈ G →
            ∀ i, Za i ω' = particlePath T X V hS.2.1 ω'.1 i) →
        ∫⁻ ω', (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
            (characteristicPath T f Φ hΦ (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2
          ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) ≤ ENNReal.ofReal ε →
        ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) Gᶜ ≤
          ENNReal.ofReal (cG / (N : ℝ) ^ 8) →
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
            (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
          ENNReal.ofReal (CT * (R⁻¹ + (N : ℝ)⁻¹ + ε)) :=
  rec_transfer_generic_ord hf₀ hT.le (Prescribed.continuous_characteristicPath hT.le hf hfs hΦ)

end Main

end TerminalFieldCoulomb.Recovery
