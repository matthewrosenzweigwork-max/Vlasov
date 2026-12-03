import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierHdatGL

/-!
# eq:ordinary at `G_L`, data discharged (`w = 1`; nodes `cmp_barrier`, `lem_comparison`; the corresponding source passage, the corresponding source passage)

* `lqAbsorbedData_noSource`: absorbed data with `A₁ = D = 0` are absorbed data with
  `C_{S1} = C_{S2} = 0`.
* `velSupA1_const`, `velLpD_const`: `A₁(1) = 0`, `D(1) = 0`.
* `isBackwardSol_const`, `integrable_integral_f₀_toPhaseL`: `w = 1` solves the prescribed backward
  equation and `∫ f₀ · 1 = 1`.
* `cmp_ordinary_GL_of_init`: eq:ordinary `M_k(s) ≤ 2B^k(1 + 2R/k)^{8k}`, `1 ≤ k ≤ N`, for one
  concrete system with `w = 1`, given the initial bound at `C₀`; `hdat` discharged by
  `lqAbsorbedData_levelRate_GL` at `B = 1`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory

/-- **Absorbed data without sources** (the corresponding source passage, `w = 1`): if `A₁ = 0` and `D = 0`, the absorbed data
with any source constants are absorbed data with `C_{S1} = C_{S2} = 0`, `A₁ = 0`, `D = 0`. -/
theorem lqAbsorbedData_noSource {k N : ℕ} {q ν κ Cd CJ CS1 CS2 bu gu Mk Mk1 Mk2 : ℝ}
    (h : LqAbsorbedData k N q ν κ Cd CJ CS1 CS2 bu 0 0 gu Mk Mk1 Mk2) :
    LqAbsorbedData k N q ν κ Cd CJ 0 0 bu 0 0 gu Mk Mk1 Mk2 := by
  obtain ⟨R, cβ, cp, σ, ℓ, a, hg, hR, hℓ, ha, hcd, hσ⟩ := h
  exact ⟨R, cβ, cp, σ, ℓ, a, hg, hR, hℓ, ha, hcd, by simpa using hσ⟩

theorem velSupA1_const (c : ℝ) : velSupA1 (fun _ : Phase1 => c) = 0 := by
  have h : ∀ z, velDerivNorm (fun _ : Phase1 => c) z = 0 := fun z => by
    simp [velDerivNorm]
  unfold velSupA1
  rw [show Set.range (velDerivNorm fun _ : Phase1 => c) = {0} by
    ext x; simp [h, eq_comm]]
  exact csSup_singleton 0

theorem velLpD_const {p : ℝ} (hp : 0 < p) (c : ℝ) : velLpD p (fun _ : Phase1 => c) = 0 := by
  unfold velLpD velGradVec
  simp [ENNReal.zero_rpow_of_pos hp, Real.zero_rpow (inv_pos.2 hp).ne']

theorem isBackwardSol_const (T ν c : ℝ) (E : ℝ → Space → Space) :
    IsBackwardSol T ν E (fun (_ : ℝ) (_ : Phase1) => c) := fun s _ z => by
  simpa using hasDerivAt_const s c

/-- `∫ f₀ · 1 = 1` on `Phase1` (the corresponding source passage at `w = 1`). -/
theorem integrable_integral_f₀_toPhaseL {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    Integrable (fun z : Phase1 => f₀ (toPhaseL z) * 1) ∧
      ∫ z : Phase1, f₀ (toPhaseL z) * 1 = 1 := by
  set e : Phase1 ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm
  have hf₁ : Integrable fun z : Phase1 => f₀ (toPhaseL z) :=
    (hf₀.2.1.continuous.comp toPhaseL.continuous).integrable_of_hasCompactSupport
      (hf₀.2.2.1.comp_homeomorph e.toHomeomorph)
  refine ⟨by simpa using hf₁, ?_⟩
  have hmp := WithLp.volume_preserving_toLp Space Space
  have e1 : ∫ z : Phase1, f₀ (toPhaseL z) = ∫ z : Phase, f₀ z :=
    hmp.integral_comp (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding f₀
  simpa [e1] using hf₀.2.2.2


section Compose

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- The constant of eq:normineq at `w = 1` (no sources): `normineq_const C_d C_J 0 0` with
`C_d = 8(2 + M_E²) + 104` and `C_J = C_flux · 1`. -/
noncomputable def ordinaryConstGL (ME : ℝ) : ℝ :=
  normineq_const (8 * (2 + ME ^ 2) + 104) (Comparison.fluxConst * 1) 0 0

/-- **eq:ordinary for one concrete system at `G_L`, data discharged, initial constant given**
(the corresponding source passage, `w = 1`). For any `C₀ ≥ 0` dominating the initial levels (`hinit0`, proved by
`levelNormQ_prepared_init_le_GL`), with `C = ordinaryConstGL M_E` and `B = barB C₀ C T`:
if `q b² ≤ ν` on `[0, t]` and `C(q/ν)κ²(B(1+2R)^8)² ≤ 1`, then
`M_k(s) ≤ 2B^k(1+2R/k)^{8k}` for `1 ≤ k ≤ N`, `s ∈ [0, t]`. -/
theorem cmp_ordinary_GL_of_init [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀) {η χ : ℝ → ℝ}
    {L R p : ℝ} (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hp : 1 / 2 ≤ p)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
    {T : ℝ} (hT : 0 < T) {q : ℝ} (hq : 4 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hinit0 : ∀ k, 1 ≤ k → k ≤ N →
      levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (preparedDensityPS χ η R p f₀) (fun _ => (1 : ℝ)) k ^ (1 / q) ≤
          2 * C0 ^ k * ordWeight R k) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) ∧
      ((∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν) →
      ordinaryConstGL ME * (q / ν) * Comparison.kappa a q ^ 2 *
        (barB C0 (ordinaryConstGL ME) T * (1 + 2 * R) ^ 8) ^ 2 ≤ 1 →
      ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (fun _ => (1 : ℝ)) k ^ (1 / q) ≤
          2 * barB C0 (ordinaryConstGL ME) T ^ k * ordWeight R k) := by
  have ha : 0 < a := hζ.trans hζa
  have hpq : (q / (q - 1)).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (by linarith : (1 : ℝ) < q)).symm
  have hp0 : 0 < q / (q - 1) := hpq.pos
  have hq2 : 2 ≤ q := by linarith
  obtain ⟨hG₀, hG₀s⟩ := preparedDensityPS_C2c (N := N) (p := p) hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN
  have hpp : 0 < p := by linarith
  have hG₀0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hpp.le
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, -⟩ := aux_density_regular (k := N) (m := 0)
    hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT
  refine ⟨Ψ, hΨ, ?_⟩
  intro hqb hsmall
  have hw := isC12On_const (E := Phase1) T (1 : ℝ)
  have hbw := isBackwardSol_const T ν (1 : ℝ) E
  have hw0 : ∀ s ∈ Icc 0 T, ∀ z : Phase1, 0 ≤ (fun (_ : ℝ) (_ : Phase1) => (1 : ℝ)) s z :=
    fun _ _ _ => zero_le_one
  have hwB : ∀ s ∈ Icc 0 T, ∀ z : Phase1, |(fun (_ : ℝ) (_ : Phase1) => (1 : ℝ)) s z| ≤ 1 :=
    fun _ _ _ => by simp
  have hDwB : ∀ s ∈ Icc 0 T, ∀ z : Phase1,
      ‖fderiv ℝ ((fun (_ : ℝ) (_ : Phase1) => (1 : ℝ)) s) z‖ ≤ 1 :=
    fun _ _ _ => by simp
  obtain ⟨hNc, hgi, hrep⟩ := lq_level_identity_GL hW' hae hψ hξ hζ ha hb hbpos hE hEM hν.le hE2
    hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0
    hmass hdens hGcont hw hbw hw0 hwB hDwB hζa hq2 ht htT
  have hG0eq : auxDens P (preparedDensityPS χ η R p f₀) Ψ 0 = preparedDensityPS χ η R p f₀ :=
    auxDens_zero hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hΨ
  have hκ : 0 ≤ Comparison.kappa a q := by unfold Comparison.kappa; positivity
  refine eq_ordinary_of_absorbed hq2 hν hν1 hκ hC0 hR.le ht htT (fun s => (hbpos s).le) hqb
    levelNormQ_hnn levelNormQ_htop (fun k _ hk => hNc k hk) (fun k _ hk => hgi k hk)
    (fun k _ hk => hrep k hk) (fun k _ hk => ae_of_all _ fun r hr _ => ?_)
    (fun k hk1 hk => ?_) hsmall
  · have h := lqAbsorbedData_levelRate_GL hW' hae hψ hξ hζ hζa
      hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hlaw
      (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0 hmass hdens hw hw0 hwB hDwB hpq hq hν
      hν1 hk ⟨hr.1.le, hr.2.trans htT⟩
    rw [velSupA1_const, velLpD_const hp0] at h
    exact lqAbsorbedData_noSource h
  · rw [hG0eq]
    exact hinit0 k hk1 hk

end Compose

end TerminalFieldCoulomb.Hierarchy
