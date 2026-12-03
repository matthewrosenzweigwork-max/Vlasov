import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitAssembly
import TerminalFieldCoulomb.Hierarchy.BarrierInitGL
import TerminalFieldCoulomb.Hierarchy.JLimitUnif

/-!
# The limit `j → ∞` at fixed `N, ζ`, barrier branch including `t = 0` (`hier_j_limit`;
the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage; advisory A76)

Source (the corresponding source passage): the backward problem is posed for `0 ≤ s ≤ t ≤ T`; the rec_exp_moment mesh (the corresponding source passage)
contains `t = 0`. `hier_j_limit` (JLimitAssembly) states the barrier branch for `0 < t ≤ T`.

* `testW_initMark_normalized`: for every `t`, the initial mark `w(0) = testW(·, t, 0) ∘ toPhaseL`
  (limit field `E`, normalized with `f₀`) is measurable, nonnegative, `f₀ w(0)` is integrable and
  `∫ f₀ w(0) = 1` (only a Lipschitz field is needed; `testZ_bounds_of`).
* `hier_j_limit_full`: `hier_j_limit` with the barrier branch for `0 ≤ t ≤ T`. At `t = 0` the
  only time is `s = 0`; `auxDens_zero` identifies `G(0)` with the prepared density and the the corresponding source passage
  initial bound `levelNormQ_prepared_init_le_GL_of_bounds` (constant `initConstBd L r M_f`,
  `r, M_f` a support radius and supremum bound of `f₀`) gives eq:barrier with
  `B_* := max(B_*, initConstBd L r M_f)` (the bounds are monotone in `B_*`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- **The initial prescribed mark is a normalized probability weight against `f₀`** (the corresponding source passage,
the corresponding source passage), for every terminal time `t` (including `t = 0`) and a Lipschitz prescribed field. -/
theorem testW_initMark_normalized {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Bm : ℝ≥0 → Ω' → Space} (hBm : IsBrownian3 P' Bm) (ν : ℝ)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) (d t : ℝ) {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) :
    Measurable (fun z : Phase1 => testW P' Bm ν E f₀ φ a x ℓ d t 0 (toPhaseL z)) ∧
    (∀ z : Phase1, 0 ≤ testW P' Bm ν E f₀ φ a x ℓ d t 0 (toPhaseL z)) ∧
    Integrable (fun z : Phase1 => f₀ (toPhaseL z) * testW P' Bm ν E f₀ φ a x ℓ d t 0 (toPhaseL z)) ∧
    ∫ z : Phase1, f₀ (toPhaseL z) * testW P' Bm ν E f₀ φ a x ℓ d t 0 (toPhaseL z) = 1 := by
  obtain ⟨C, -, hC⟩ := expTestH_C2 hφ
  obtain ⟨hu, hZ⟩ := testZ_bounds_of hBm ν hE
    (fun d => (hC a ha x ℓ d).1.continuous) (fun d => (hC a ha x ℓ d).2.1) d
  obtain ⟨hf0, hfc, hfs, hf1⟩ := hf₀
  have hfi : Integrable f₀ := hfc.continuous.integrable_of_hasCompactSupport hfs
  have hZpos : 0 < testZ P' Bm ν E f₀ φ a x ℓ d t := (Real.exp_pos _).trans_le (hZ t hf0 hfi hf1).1
  have hcont := continuous_presTransition_initial hBm ν hE (hC a ha x ℓ d).1.continuous
    (hC a ha x ℓ d).2.1 0 t
  set w : Phase1 → ℝ := fun z => testW P' Bm ν E f₀ φ a x ℓ d t 0 (toPhaseL z) with hw
  have hwc : Continuous w := (hcont.comp toPhaseL.continuous).div_const _
  have hw0 : ∀ z, 0 ≤ w z := fun z =>
    div_nonneg ((Real.exp_pos _).le.trans (hu 0 t _).1) hZpos.le
  have hf₁ : Integrable fun z : Phase1 => f₀ (toPhaseL z) := by
    set e : Phase1 ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm
    exact (hfc.continuous.comp toPhaseL.continuous).integrable_of_hasCompactSupport
      (hfs.comp_homeomorph e.toHomeomorph)
  have hint : Integrable fun z : Phase1 => f₀ (toPhaseL z) * w z :=
    hf₁.mul_bdd hwc.aestronglyMeasurable
      (c := Real.exp (|d| * (C * (a ^ 2)⁻¹)) / testZ P' Bm ν E f₀ φ a x ℓ d t)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
        exact div_le_div_of_nonneg_right (hu 0 t _).2 hZpos.le)
  refine ⟨hwc.measurable, hw0, hint, ?_⟩
  have hmp := WithLp.volume_preserving_toLp Space Space
  have e1 : ∫ z : Phase1, f₀ (toPhaseL z) * w z =
      ∫ z : Phase, f₀ z * testW P' Bm ν E f₀ φ a x ℓ d t 0 z :=
    hmp.integral_comp (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding
      (fun z : Phase => f₀ z * testW P' Bm ν E f₀ φ a x ℓ d t 0 z)
  rw [e1]
  simp only [testW, mul_div_assoc']
  rw [integral_div]
  exact div_self hZpos.ne'

/-- **hier_j_limit** (the corresponding source passage) with the barrier branch for every `0 ≤ t ≤ T` (the corresponding source passage): identical to
`hier_j_limit` except `0 ≤ t` in place of `0 < t` in the barrier branch. -/
theorem hier_j_limit_full {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs Cs CA : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧ 1 ≤ CA ∧
    (∀ (q ν a d : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * (CA * |d N| * T * (a N ^ 3)⁻¹)) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        (_hBE : ∀ t x, ‖DE t x‖ ≤ BE)
        (_huc : ∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T) (_ha1 : a N < 1) (x : Space) (ℓ : Fin 3)
        (_hd : |d N| * (a N ^ 2)⁻¹ ≤ 1)
        {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Bm : ℝ≥0 → Ω' → Space) (_hBm : IsBrownian3 P' Bm),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k ≤ N, ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η R p f₀) Ψ s)
              (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t s (toPhaseL z)) k ^ (1 / q N) ≤
            2 * Real.exp (16 * R) * Bs ^ k *
              Real.exp (Cs * N * ∫ u in (0 : ℝ)..s,
                velLpD (q N / (q N - 1))
                  (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t u (toPhaseL z)) *
                  (Comparison.kappa (a N) (q N) + b u)))) ∧
    (∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        (∀ s, 0 ≤ s →
          (∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
            ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s z * h z) ∧
          Measurable (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) ∧
          (∀ z, 0 ≤ auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s z) ∧
          Integrable (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) ∧
          ∫ z, auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s z = 1) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) (fun _ => (1 : ℝ)) k ^ (1 / q N) ≤
            2 * Bs ^ k * ordWeight (Rs N) k)) := by
  -- support radius and supremum bound of `f₀` (for the explicit the corresponding source passage constant at `t = 0`)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hf₀.2.2.1.isCompact.isBounded
    exact ⟨r, fun z hz => hr z (subset_tsupport _ hz)⟩
  obtain ⟨Mf, hMf⟩ := hf₀.2.1.continuous.bounded_above_of_compact_support hf₀.2.2.1
  have hMf' : ∀ z, f₀ z ≤ Mf := fun z => (le_abs_self _).trans (hMf z)
  obtain ⟨L₁, hL₁⟩ := hier_j_limit.{u} hf₀ hφ
  refine ⟨max L₁ 0, fun L hL T hT ME BE hBE => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Bs₁, Cs, CA, hBs₁, hCs, hCA, hbar, hord⟩ :=
    hL₁ L ((le_max_left _ _).trans hL) hT ME BE hBE
  set Bs := max Bs₁ (initConstBd L r Mf) with hBsdef
  refine ⟨Bs, Cs, CA, lt_max_of_lt_left hBs₁, hCs, hCA, ?_, ?_⟩
  · intro q ν a d hq hν h1 h2
    obtain ⟨N0, hN0⟩ := hbar q ν a d hq hν h1 h2
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
    refine ⟨max N0 N2, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE
      hE hEM hBE₁ huc η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT ha1 x ℓ hd Ω' _ P' _
      Bm hBm => ?_⟩
    have hN0' : N0 ≤ N := le_of_max_le_left hN
    have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_right hN)
    -- the inverse flow (and the barrier for `0 < t`) from `hier_j_limit` at `t = T`
    obtain ⟨Ψ, hΨ, -⟩ := hN0 N hN0' hN1 P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hBE₁ huc hη
      hη2 hχ hχ2 hR hp hY₀ hY hlaw hT le_rfl ha1 x ℓ hd P' Bm hBm
    rcases ht.lt_or_eq with htpos | ht0
    · obtain ⟨Ψ', hΨ', hb'⟩ := hN0 N hN0' hN1 P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hBE₁ huc
        hη hη2 hχ hχ2 hR hp hY₀ hY hlaw htpos htT ha1 x ℓ hd P' Bm hBm
      refine ⟨Ψ', hΨ', fun hqb k hk s hs => (hb' hqb k hk s hs).trans ?_⟩
      gcongr
      exact le_max_left _ _
    · subst ht0
      refine ⟨Ψ, hΨ, fun _ k hk s hs => ?_⟩
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      have ha : 0 < a N := hζ.trans hζa
      have hz := auxDens_zero (G₀ := preparedDensityPS χ η R p f₀) hW' hψ hξ hζ ha hb hbpos
        hE.toIsLipSpaceField hΨ
      rw [hz, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
      obtain ⟨hwm, hw0, hint, hnorm⟩ := testW_initMark_normalized hBm (ν N)
        hE.toIsLipSpaceField hφ ha x ℓ (d N) 0 hf₀
      have h0 := (levelNormQ_prepared_init_le_GL_of_bounds hf₀ hL0 hr hMf' (q N)
        (by linarith) ψ ζ (a N) hψ hζ hζa η χ R p N _ hη hχ (by linarith) hN1 hp hwm hw0 hint
        hnorm k hk).1
      refine h0.trans ?_
      have hC0 := initConstBd_nonneg L r Mf hL0
      calc 2 * initConstBd L r Mf ^ k * Real.exp (16 * R)
          ≤ 2 * Bs ^ k * Real.exp (16 * R) := by gcongr; exact le_max_right _ _
        _ = 2 * Real.exp (16 * R) * Bs ^ k := by ring
  · intro q ν a Rs hq hν hlim
    obtain ⟨N0, hN0⟩ := hord q ν a Rs hq hν hlim
    refine ⟨N0, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM
      BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT => ?_⟩
    obtain ⟨Ψ, hΨ, hlawY, hb⟩ := hN0 N hN hN1 P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hBE₁ hη
      hη2 hχ hχ2 hR hp hY₀ hY hlaw ht htT
    refine ⟨Ψ, hΨ, hlawY, fun hqb k hk1 hk s hs => (hb hqb k hk1 hk s hs).trans ?_⟩
    have := ordWeight_pos (by linarith : (0 : ℝ) ≤ Rs N) k
    gcongr
    exact le_max_left _ _

end TerminalFieldCoulomb.Hierarchy
