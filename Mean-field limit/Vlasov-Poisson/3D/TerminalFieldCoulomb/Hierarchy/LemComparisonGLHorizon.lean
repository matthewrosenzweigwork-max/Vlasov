import Mathlib
import TerminalFieldCoulomb.Hierarchy.LemComparisonGLEventually

/-!
# lem:comparison at `G_L` with the mark on the horizon `[0, t]` (`lem_comparison`; A64;
the corresponding source passage, the corresponding source passage, the corresponding source passage)

The prescribed test `w(s) = P_{s,t} e^{d h} / Z` (the corresponding source passage) lives on `[0, t]`
(`testW_mark_backward`: `HRS.IsC12On t`, `IsBackwardSol t`, bounds on `Icc 0 t`). Here the
mark hypotheses are on `[0, t]` while `B_*, C_*` stay at the fixed horizon `T ≥ t`.

* `lem_comparison_barrier_GL_horizon_of`: eq:barrier, given the `q`-uniform `C₀`, from
  `cmp_barrier_GL_of_init` at horizon `t`, `barB C₀ C t ≤ barB C₀ C T` (`barB_mono`) and
  monotonicity in `B ≥ 0` of `C (q/ν) κ² B² + C κ A₁ B` and of `C (B + B²)`.
* `lem_comparison_ordinary_GL_eventually_of`: eq:ordinary with eventual parameter bounds.
* `lem_comparison_GL_horizon`: `∃ B_* C_*` (depending on `f₀, L, T, M_E, B` only), then both
  conclusions, with `∀ᶠ N, 4 ≤ q_N` and `∀ᶠ N, 0 < ν_N ≤ 1`, the mark data on `[0, t]`,
  `0 < t ≤ T` (the horizon of `testW_mark_backward`).
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- **lem:comparison, eq:barrier at `G_L`, mark on `[0, t]`, given `C₀`** (the corresponding source passage, the corresponding source passage):
`B_* = barB C₀ C T`, `C = barrierConstGL M_E B`, `C_* = C(B_* + B_*²)` at the fixed horizon `T`;
the mark `w` is `C^{1,2}`, a backward solution, `0 ≤ w ≤ B`, `‖Dw‖ ≤ B_d` on `[0, t]`,
`0 < t ≤ T`. -/
theorem lem_comparison_barrier_GL_horizon_of {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hf₀2 : ContDiff ℝ 2 f₀) {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (ME B : ℝ) {C0 : ℝ}
    (hC0 : 0 ≤ C0) (hinit : ∀ (q : ℝ), 1 ≤ q → ∀ (ψ : Space → ℝ) (ζ a : ℝ), IsRadialMollifier ψ → 0 < ζ → ζ < a →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R) ∧
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k) :
    ∀ (q ν a Abar : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * Abar N) atTop (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        (_hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
        (_hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        (_hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 0 < R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
        {t : ℝ} (_ht : 0 < t) (_htT : t ≤ T)
        {w : ℝ → Phase1 → ℝ} (_hw : HRS.IsC12On t univ w) (_hbw : IsBackwardSol t (ν N) E w)
        (_hw0 : ∀ s ∈ Icc 0 t, ∀ z, 0 ≤ w s z) (_hwB : ∀ s ∈ Icc 0 t, ∀ z, |w s z| ≤ B)
        {Bd : ℝ} (_hDwB : ∀ s ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ Bd)
        (_hwint : Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w 0 z))
        (_hwnorm : ∫ z : Phase1, f₀ (toPhaseL z) * w 0 z = 1)
        (_hA : ∀ s ∈ Icc 0 t, velSupA1 (w s) ≤ Abar N),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k ≤ N, ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k ^ (1 / q N) ≤
            2 * Real.exp (16 * R) * barB C0 (barrierConstGL ME B) T ^ k *
              Real.exp ((barrierConstGL ME B * (barB C0 (barrierConstGL ME B) T +
                barB C0 (barrierConstGL ME B) T ^ 2)) * N * ∫ u in (0 : ℝ)..s,
                velLpD (q N / (q N - 1)) (w u) * (Comparison.kappa (a N) (q N) + b u))) := by
  have hC := barrierConstGL_nonneg ME B
  have hBs := barB_pos C0 (barrierConstGL ME B) T
  intro q ν a Abar hq hν h1 h2
  have h1' : Tendsto (fun N => q N / ν N * Comparison.kappa (a N) (q N) ^ 2) atTop (𝓝 0) :=
    h1.congr fun N => by ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    ((eventually_barrier_small hC hBs.le h1' h2).and (hq.and hν))
  refine ⟨N0, ?_⟩
  intro N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM D2E hE2 hD2Ec
    BE₁ BE₂ hBE₁ hBE₂ η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT w hw hbw hw0 hwB Bd
    hDwB hwint hwnorm hA
  obtain ⟨hsm, hqN, hνN⟩ := hN0 N hN
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  obtain ⟨Ψ, hΨ, hmain⟩ := cmp_barrier_GL_of_init hf₀ hf₀2 hqN hL hC0 hN1 hW' hae hψ hξ hζ
    hζa hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hη hη2 hχ hχ2 hR hp hY₀ hY hlaw ht hw hbw hw0 hwB
    hDwB hνN.1 hνN.2 ht.le le_rfl (fun k hk => (hinit (q N) (by linarith) ψ ζ (a N) hψ hζ
      hζa η χ R p N (w 0) hη hχ hR hN1 hp (isC12On_continuous_slice hw h0t).measurable
      (hw0 0 h0t) hwint hwnorm k hk).1)
  set C := barrierConstGL ME B with hCdef
  set BT := barB C0 C T with hBT
  set Bt := barB C0 C t with hBt
  have hBt0 : 0 < Bt := barB_pos _ _ _
  have hBtT : Bt ≤ BT := barB_mono hC htT
  have ha : 0 < a N := hζ.trans hζa
  have hκ : 0 ≤ Comparison.kappa (a N) (q N) := by unfold Comparison.kappa; positivity
  have hQ : 0 ≤ q N / ν N := div_nonneg (by linarith) hνN.1.le
  have hvBd : ∀ s ∈ Icc 0 t, ∀ z, velDerivNorm (w s) z ≤ Bd := fun s hs z =>
    (velDerivNorm_le _ _).trans (hDwB s hs z)
  have hsT := hsm hκ t (fun s => velSupA1 (w s))
    (fun s hs => ⟨velSupA1_nonneg_of_le (hvBd s hs), hA s hs⟩)
  have hsmall : ∀ s ∈ Icc 0 t, C * (q N / ν N) * Comparison.kappa (a N) (q N) ^ 2 * Bt ^ 2 +
      C * Comparison.kappa (a N) (q N) * velSupA1 (w s) * Bt ≤ 1 := by
    intro s hs
    have hA0 := velSupA1_nonneg_of_le (hvBd s hs)
    refine le_trans ?_ (hsT s hs)
    gcongr
  have hCs : C * (Bt + Bt ^ 2) ≤ C * (BT + BT ^ 2) := by gcongr
  refine ⟨Ψ, hΨ, fun hqb k hk s hs => (hmain hqb hsmall hCs k hk s hs).trans ?_⟩
  gcongr

/-- **lem:comparison, eq:ordinary at `G_L`, eventual parameter bounds, given `C₀`** (the corresponding source passage, the corresponding source passage):
`lem_comparison_ordinary_GL_of` with `∀ᶠ N, 4 ≤ q_N` and `∀ᶠ N, 0 < ν_N ≤ 1`. -/
theorem lem_comparison_ordinary_GL_eventually_of {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hf₀2 : ContDiff ℝ 2 f₀) {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T) (ME : ℝ) {B : ℝ}
    (hB : 1 ≤ B) {C0 : ℝ} (hC0 : 0 ≤ C0) (hinit : ∀ (q : ℝ), 1 ≤ q → ∀ (ψ : Space → ℝ) (ζ a : ℝ), IsRadialMollifier ψ → 0 < ζ → ζ < a →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R) ∧
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k) :
∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        (_hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
        (_hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        (_hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 0 < Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) (fun _ => (1 : ℝ)) k ^ (1 / q N) ≤
            2 * barB C0 (barrierConstGL ME B) T ^ k * ordWeight (Rs N) k) := by
  have hCo : 0 ≤ ordinaryConstGL ME := normineq_const_nonneg _ _ _ _
  have hBo := barB_pos C0 (ordinaryConstGL ME) T
  have hle : barB C0 (ordinaryConstGL ME) T ≤ barB C0 (barrierConstGL ME B) T :=
    barB_le_of_const_le hT.le (ordinaryConstGL_le_barrierConstGL ME hB)
  intro q ν a Rs hq hν h1
  have h1' : Tendsto (fun N => q N / ν N * Comparison.kappa (a N) (q N) ^ 2 *
      (1 + 2 * Rs N) ^ 16) atTop (𝓝 0) := h1.congr fun N => by ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    ((eventually_ordinary_small (B := barB C0 (ordinaryConstGL ME) T) hCo h1').and (hq.and hν))
  refine ⟨N0, ?_⟩
  intro N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM D2E hE2 hD2Ec
    BE₁ BE₂ hBE₁ hBE₂ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT
  obtain ⟨hsm, hqN, hνN⟩ := hN0 N hN
  have hI := integrable_integral_f₀_toPhaseL hf₀
  obtain ⟨Ψ, hΨ, hmain⟩ := cmp_ordinary_GL_of_init hN1 hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2
    hD2Ec hBE₁ hBE₂ hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hp hY₀ hY hlaw hT hqN hνN.1 hνN.2 ht htT
    hC0 (fun k _ hk => (hinit (q N) (by linarith) ψ ζ (a N) hψ hζ hζa η χ (Rs N) p N
      (fun _ => (1 : ℝ)) hη hχ hR hN1 hp measurable_const (fun _ => zero_le_one) hI.1 hI.2 k
      hk).2)
  refine ⟨Ψ, hΨ, fun hqb k hk1 hk s hs => (hmain hqb hsm k hk1 hk s hs).trans ?_⟩
  have hw := ordWeight_pos hR.le k
  gcongr

/-- **lem:comparison at `G_L`, mark on the horizon `[0, t]`** (the corresponding source passage; DEPGRAPH contract
`tfc.src.lem_comparison`; A64). `B_*, C_*` are chosen first and depend only on `f₀, L, T, M_E` and
the mark bound `B ≥ 1`. (1) eq:barrier on `[0, t]` for a mark whose data (`C^{1,2}`, backward
equation, `0 ≤ w ≤ B`, `‖Dw‖ ≤ B_d`) are given on `[0, t]`, `0 < t ≤ T`, with `∫ f₀ w(0) = 1`,
under `q κ²/ν = o(1)`, `κ Ā = o(1)`, `q b² ≤ ν`; (2) eq:ordinary for `w = 1`, same `B_*`. -/
theorem lem_comparison_GL_horizon {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hf₀2 : ContDiff ℝ 2 f₀) {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T) (ME : ℝ) {B : ℝ}
    (hB : 1 ≤ B) :
    ∃ Bs Cs : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧
    (∀ (q ν a Abar : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * Abar N) atTop (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        (_hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
        (_hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        (_hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 0 < R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
        {t : ℝ} (_ht : 0 < t) (_htT : t ≤ T)
        {w : ℝ → Phase1 → ℝ} (_hw : HRS.IsC12On t univ w) (_hbw : IsBackwardSol t (ν N) E w)
        (_hw0 : ∀ s ∈ Icc 0 t, ∀ z, 0 ≤ w s z) (_hwB : ∀ s ∈ Icc 0 t, ∀ z, |w s z| ≤ B)
        {Bd : ℝ} (_hDwB : ∀ s ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ Bd)
        (_hwint : Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w 0 z))
        (_hwnorm : ∫ z : Phase1, f₀ (toPhaseL z) * w 0 z = 1)
        (_hA : ∀ s ∈ Icc 0 t, velSupA1 (w s) ≤ Abar N),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k ≤ N, ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k ^ (1 / q N) ≤
            2 * Real.exp (16 * R) * Bs ^ k *
              Real.exp (Cs * N * ∫ u in (0 : ℝ)..s,
                velLpD (q N / (q N - 1)) (w u) * (Comparison.kappa (a N) (q N) + b u)))) ∧
    (∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        (_hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
        (_hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        (_hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 0 < Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) (fun _ => (1 : ℝ)) k ^ (1 / q N) ≤
            2 * Bs ^ k * ordWeight (Rs N) k)) := by
  obtain ⟨C0, hC0, hinit⟩ := levelNormQ_prepared_init_le_GL_unif hf₀ hL
  have hC := barrierConstGL_nonneg ME B
  have hBs := barB_pos C0 (barrierConstGL ME B) T
  exact ⟨_, _, hBs, by positivity, lem_comparison_barrier_GL_horizon_of hf₀ hf₀2 hL ME B hC0 hinit,
    lem_comparison_ordinary_GL_eventually_of hf₀ hf₀2 hL hT ME hB hC0 hinit⟩

end TerminalFieldCoulomb.Hierarchy
