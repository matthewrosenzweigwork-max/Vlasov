import Mathlib
import TerminalFieldCoulomb.Hierarchy.InitUnifQ
import TerminalFieldCoulomb.Hierarchy.LemComparisonGLHorizon

/-!
# lem:comparison with constants uniform over the smooth launch approximations (`hier_j_limit`, edge `lem_comparison`; the corresponding source passage, the corresponding source passage, the corresponding source passage)

Source (the corresponding source passage): "Common compact support and the uniform supremum bound give the same preparation
estimates for all `j`." (the corresponding source passage): "The constants in eq:barrier and eq:ordinary only used the uniform
boundedness of the prescribed field and, for the mark bounds, its first spatial derivative."

The initial constant of `levelNormQ_prepared_init_le_offDiag_unif` is the explicit
`initConstBd L r M_f = (1 + (2 + r² + L + r²))⁸ max(1, M_f)`, depending on the launch density only
through a support radius `r` and a supremum bound `M_f`. Hence `B_*, C_*` and `N₀` of
lem:comparison are chosen before the launch density, uniformly over every admissible `C²` density
supported in `‖z‖ ≤ r` with `f₀ ≤ M_f` (e.g. the mollifications `f_{0,j}` of
`exists_launch_mollification`), and over every prescribed field with `‖E‖ ≤ M_E` (no dependence on
the bounds of `DE, D²E`).

* `levelNormQ_prepared_init_le_offDiag_of_bounds`, `levelNormQ_prepared_init_le_GL_of_bounds`:
  the corresponding source passage initial bounds with `C₀ = initConstBd L r M_f`.
* `lem_comparison_barrier_GL_horizon_bd`, `lem_comparison_ordinary_GL_eventually_bd`,
  `lem_comparison_GL_horizon_unif`: lem:comparison with `∃ B_* C_*` and `∃ N₀` before the launch
  density.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- The explicit the corresponding source passage initial constant `(1 + C)⁸ max(1, M_f)`, `C = 2 + r² + L + r²`, for a launch
density supported in `‖z‖ ≤ r` with `f₀ ≤ M_f`. -/
noncomputable def initConstBd (L r Mf : ℝ) : ℝ := (1 + (2 + r ^ 2 + L + r ^ 2)) ^ 8 * max 1 Mf

theorem initConstBd_nonneg (L r Mf : ℝ) (hL : 0 ≤ L) : 0 ≤ initConstBd L r Mf := by
  unfold initConstBd; positivity

/-- **the corresponding source passage initial bounds with an explicit constant** (`levelNormQ_prepared_init_le_offDiag_unif`
with `C₀ = initConstBd L r M_f`): the constant depends on `f₀` only through a support radius `r`
and an upper bound `M_f`. -/
theorem levelNormQ_prepared_init_le_offDiag_of_bounds {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {L : ℝ} (hL : 0 ≤ L) {r Mf : ℝ} (hr : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) (hMf : ∀ z, f₀ z ≤ Mf) :
    ∀ (q : ℝ), 1 ≤ q → ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (Gp : Space → ℝ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      (∀ x, 0 ≤ Gp x) → Measurable Gp → (∀ x, x ≠ 0 → Gp x ≤ coulombPotential x) →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * initConstBd L r Mf ^ k * Real.exp (16 * R) ∧
          levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * initConstBd L r Mf ^ k * ordWeight R k := by
  have hsupp : ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ r ∧ ‖z.vel‖ ≤ r := fun z hz =>
    ⟨(WithLp.norm_fst_le (x := z)).trans (hr z hz), (WithLp.norm_snd_le (x := z)).trans (hr z hz)⟩
  set C : ℝ := 2 + r ^ 2 + L + r ^ 2
  have hC : 0 ≤ C := by positivity
  show ∀ q, _
  intro q hq1 η χ R p N Gp w hη hχ hR hN hp hGp0 hGpm hGp hwm hw0 hint hnorm k hk
  have hq : 0 < q := by linarith
  set J : ℝ := ∫ z : Phase1, f₀ (toPhaseL z) ^ q
  have hJ : 0 ≤ J := integral_nonneg fun z => Real.rpow_nonneg (hf₀.1 _) _
  have hJM : J ^ (1 / q) ≤ max 1 Mf := integral_f₀_rpow_inv_le hf₀ hMf hq1
  have hup : ∀ {W : ℝ}, 0 ≤ W → 2 * ((1 + C) ^ 8 * J ^ (1 / q)) ^ k * W ≤
      2 * initConstBd L r Mf ^ k * W := fun hW => by
    rw [initConstBd]; gcongr
  have hp0 : 0 < p := by linarith
  have hc2 : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp0 two_pos]; linarith
  have h : k + (N - k) = N := Nat.add_sub_cancel' hk
  have hG0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp0.le
  have hGm : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  set S := {Z : Fin k → Phase1 | ∀ i j : Fin k, i ≠ j → (Z i).1 ≠ (Z j).1} with hS
  have hSm : MeasurableSet S := measurableSet_retained_pos_ne k
  set H := markedMarginalCast k (N - k) h (preparedDensityPS χ η R p f₀) w with hHdef
  have hHm : Measurable H := measurable_markedMarginal k (N - k) (hGm.comp (measurable_castPS h)) hwm
  have hH0 : ∀ Z, 0 ≤ H Z := markedMarginal_nonneg k (N - k) (fun _ => hG0 _) hw0
  have hHf := markedMarginalCast_prepared_le (η := η) (R := R) hχ hp0 hf₀.1 hw0 hint hnorm h
  set Gp' : Space → ℝ := fun x => if x = 0 then 0 else Gp x
  have hGp' : ∀ x, Gp' x ≤ coulombPotential x := fun x => by
    by_cases hx : x = 0
    · simp [Gp', hx, coulombPotential]
    · simpa [Gp', hx] using hGp x hx
  have hen : ∀ Z, S.indicator H Z ≠ 0 → retEnergy N Gp Z ≤ C * k + 2 * R := fun Z hZ => by
    have hZS : Z ∈ S := by
      by_contra hc; exact hZ (Set.indicator_of_notMem hc _)
    have hHZ : H Z ≠ 0 := by rwa [Set.indicator_of_mem hZS] at hZ
    rw [retEnergy_eq_offDiag Gp hZS]
    have := retEnergy_le_of_markedMarginalCast_ne_zero (Gp := Gp') (w := w) (p := p) hη hL hχ
      hR hN hGp' hsupp h Z hHZ
    simp only [C]; linarith
  have hIm : Measurable (S.indicator H) := hHm.indicator hSm
  have hI0 : ∀ Z, 0 ≤ S.indicator H Z := fun Z => Set.indicator_nonneg (fun Z _ => hH0 Z) Z
  have hIf : ∀ Z, S.indicator H Z ≤ p⁻¹ * ∏ i, f₀ (toPhaseL (Z i)) := fun Z => by
    by_cases hZ : Z ∈ S
    · rw [Set.indicator_of_mem hZ]; exact hHf Z
    · rw [Set.indicator_of_notMem hZ]
      exact mul_nonneg (inv_nonneg.2 hp0.le) (Finset.prod_nonneg fun i _ => hf₀.1 _)
  have hfq := integrable_comp_toPhaseL_rpow hf₀ hq
  have hae : ∫ Z, (retWeight N Gp Z * H Z) ^ q = ∫ Z, (retWeight N Gp Z * S.indicator H Z) ^ q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_retained_pos_ne k] with Z hZ
    rw [Set.indicator_of_mem (show Z ∈ S from hZ)]
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 h, hae]
  constructor
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * Real.exp (16 * R)) (by positivity) (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hIm hI0 hIf
      (fun Z hZ => retWeight_le_of_retEnergy_le hGp0 hC hR.le (hen Z hZ))
    refine this.trans ?_
    rw [← mul_assoc]
    exact (init_const_bridge hc2 hC hJ (Real.exp_pos _).le k).trans (hup (Real.exp_pos _).le)
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * ordWeight R k) (by have := ordWeight_pos hR.le k; positivity)
      (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hIm hI0 hIf
      (fun Z hZ => retWeight_le_ord_of_retEnergy_le hGp0 hC hR.le (hen Z hZ))
    refine this.trans ?_
    rw [← mul_assoc]
    exact (init_const_bridge hc2 hC hJ (ordWeight_pos hR.le k).le k).trans
      (hup (ordWeight_pos hR.le k).le)

/-- **`hinit` at `G_L` with the explicit constant** `initConstBd L r M_f`, for every `q ≥ 1`. -/
theorem levelNormQ_prepared_init_le_GL_of_bounds {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {L : ℝ} (hL : 0 ≤ L) {r Mf : ℝ} (hr : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) (hMf : ∀ z, f₀ z ≤ Mf) :
    ∀ (q : ℝ), 1 ≤ q → ∀ (ψ : Space → ℝ) (ζ a : ℝ), IsRadialMollifier ψ → 0 < ζ → ζ < a →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * initConstBd L r Mf ^ k * Real.exp (16 * R) ∧
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * initConstBd L r Mf ^ k * ordWeight R k := by
  intro q hq ψ ζ a hψ hζ hζa η χ R p N w hη hχ hR hN hp hwm hw0 hint hnorm
  obtain ⟨hGp, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  exact levelNormQ_prepared_init_le_offDiag_of_bounds hf₀ hL hr hMf q hq η χ R p N _ w hη hχ hR
    hN hp hGp0 hGp.continuous.measurable
    (fun x hx => ((hψ.zeta_regularized hζ hζa).2.1 x hx).2) hwm hw0 hint hnorm

/-- **eq:barrier, mark on `[0, t]`, constants before the launch density** (the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage). -/
theorem lem_comparison_barrier_GL_horizon_bd {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (ME B : ℝ)
    {r Mf : ℝ} :
    ∀ (q ν a Abar : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * Abar N) atTop (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → ContDiff ℝ 2 f₀ →
        (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) → (∀ z, f₀ z ≤ Mf) →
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
            2 * Real.exp (16 * R) * barB (initConstBd L r Mf) (barrierConstGL ME B) T ^ k *
              Real.exp ((barrierConstGL ME B * (barB (initConstBd L r Mf) (barrierConstGL ME B) T +
                barB (initConstBd L r Mf) (barrierConstGL ME B) T ^ 2)) * N * ∫ u in (0 : ℝ)..s,
                velLpD (q N / (q N - 1)) (w u) * (Comparison.kappa (a N) (q N) + b u))) := by
  have hC := barrierConstGL_nonneg ME B
  have hC0 := initConstBd_nonneg L r Mf hL
  have hBs := barB_pos (initConstBd L r Mf) (barrierConstGL ME B) T
  intro q ν a Abar hq hν h1 h2
  have h1' : Tendsto (fun N => q N / ν N * Comparison.kappa (a N) (q N) ^ 2) atTop (𝓝 0) :=
    h1.congr fun N => by ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    ((eventually_barrier_small hC hBs.le h1' h2).and (hq.and hν))
  refine ⟨N0, ?_⟩
  intro N hN hN1 f₀ hf₀ hf₀2 hr hMf Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM D2E hE2 hD2Ec
    BE₁ BE₂ hBE₁ hBE₂ η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT w hw hbw hw0 hwB Bd
    hDwB hwint hwnorm hA
  obtain ⟨hsm, hqN, hνN⟩ := hN0 N hN
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  obtain ⟨Ψ, hΨ, hmain⟩ := cmp_barrier_GL_of_init hf₀ hf₀2 hqN hL hC0 hN1 hW' hae hψ hξ hζ
    hζa hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hη hη2 hχ hχ2 hR hp hY₀ hY hlaw ht hw hbw hw0 hwB
    hDwB hνN.1 hνN.2 ht.le le_rfl (fun k hk => (levelNormQ_prepared_init_le_GL_of_bounds hf₀ hL hr hMf (q N) (by linarith) ψ ζ (a N) hψ hζ
      hζa η χ R p N (w 0) hη hχ hR hN1 hp (isC12On_continuous_slice hw h0t).measurable
      (hw0 0 h0t) hwint hwnorm k hk).1)
  set C := barrierConstGL ME B with hCdef
  set BT := barB (initConstBd L r Mf) C T with hBT
  set Bt := barB (initConstBd L r Mf) C t with hBt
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

/-- **eq:ordinary, constants before the launch density** (the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage). -/
theorem lem_comparison_ordinary_GL_eventually_bd {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T)
    (ME : ℝ) {B : ℝ} (hB : 1 ≤ B) {r Mf : ℝ} :
    ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → ContDiff ℝ 2 f₀ →
        (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) → (∀ z, f₀ z ≤ Mf) →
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
            2 * barB (initConstBd L r Mf) (barrierConstGL ME B) T ^ k * ordWeight (Rs N) k) := by
  have hC0 := initConstBd_nonneg L r Mf hL
  have hCo : 0 ≤ ordinaryConstGL ME := normineq_const_nonneg _ _ _ _
  have hBo := barB_pos (initConstBd L r Mf) (ordinaryConstGL ME) T
  have hle : barB (initConstBd L r Mf) (ordinaryConstGL ME) T ≤ barB (initConstBd L r Mf) (barrierConstGL ME B) T :=
    barB_le_of_const_le hT.le (ordinaryConstGL_le_barrierConstGL ME hB)
  intro q ν a Rs hq hν h1
  have h1' : Tendsto (fun N => q N / ν N * Comparison.kappa (a N) (q N) ^ 2 *
      (1 + 2 * Rs N) ^ 16) atTop (𝓝 0) := h1.congr fun N => by ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    ((eventually_ordinary_small (B := barB (initConstBd L r Mf) (ordinaryConstGL ME) T) hCo h1').and (hq.and hν))
  refine ⟨N0, ?_⟩
  intro N hN hN1 f₀ hf₀ hf₀2 hr hMf Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM D2E hE2 hD2Ec
    BE₁ BE₂ hBE₁ hBE₂ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT
  obtain ⟨hsm, hqN, hνN⟩ := hN0 N hN
  have hI := integrable_integral_f₀_toPhaseL hf₀
  obtain ⟨Ψ, hΨ, hmain⟩ := cmp_ordinary_GL_of_init hN1 hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2
    hD2Ec hBE₁ hBE₂ hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hp hY₀ hY hlaw hT hqN hνN.1 hνN.2 ht htT
    hC0 (fun k _ hk => (levelNormQ_prepared_init_le_GL_of_bounds hf₀ hL hr hMf (q N) (by linarith) ψ ζ (a N) hψ hζ hζa η χ (Rs N) p N
      (fun _ => (1 : ℝ)) hη hχ hR hN1 hp measurable_const (fun _ => zero_le_one) hI.1 hI.2 k
      hk).2)
  refine ⟨Ψ, hΨ, fun hqb k hk1 hk s hs => (hmain hqb hsm k hk1 hk s hs).trans ?_⟩
  have hw := ordWeight_pos hR.le k
  gcongr

/-- **lem:comparison at `G_L` with constants uniform over launch densities** (the corresponding source passage, the corresponding source passage,
the corresponding source passage, the corresponding source passage; DEPGRAPH edge `lem_comparison → hier_j_limit`: "constants in eq:barrier/eq:ordinary
uniform in `j`"). `B_*, C_*` depend only on `L, T, M_E`, the mark bound `B ≥ 1`, a support radius
`r` and a supremum bound `M_f`; `N₀` depends in addition only on the parameter sequences. Both
are chosen before the admissible `C²` launch density `f₀` (supported in `‖z‖ ≤ r`, `f₀ ≤ M_f`),
the prescribed field (`‖E‖ ≤ M_E`) and the system; closed horizon `0 ≤ t ≤ T` (A68). -/
theorem lem_comparison_GL_full_unif {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T) (ME : ℝ)
    {B : ℝ} (hB : 1 ≤ B) (r Mf : ℝ) :
    ∃ Bs Cs : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧
    (∀ (q ν a Abar : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * Abar N) atTop (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → ContDiff ℝ 2 f₀ →
        (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) → (∀ z, f₀ z ≤ Mf) →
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
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T)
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
      ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → ContDiff ℝ 2 f₀ →
        (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) → (∀ z, f₀ z ≤ Mf) →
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
  have hC0 := initConstBd_nonneg L r Mf hL
  have hC := barrierConstGL_nonneg ME B
  have hBs := barB_pos (initConstBd L r Mf) (barrierConstGL ME B) T
  refine ⟨barB (initConstBd L r Mf) (barrierConstGL ME B) T, barrierConstGL ME B *
    (barB (initConstBd L r Mf) (barrierConstGL ME B) T +
      barB (initConstBd L r Mf) (barrierConstGL ME B) T ^ 2), hBs, by positivity, ?_,
    lem_comparison_ordinary_GL_eventually_bd hL hT ME hB⟩
  intro q ν a Abar hq hν h1 h2
  obtain ⟨N0, hN0⟩ := lem_comparison_barrier_GL_horizon_bd hL ME B (r := r) (Mf := Mf)
    q ν a Abar hq hν h1 h2
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hq
  refine ⟨max N0 N1, fun N hN hN1' f₀ hf₀ hf₀2 hr hMf Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE
    hEM D2E hE2 hD2Ec BE₁ BE₂ hBE₁ hBE₂ η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT w hw
    hbw hw0 hwB Bd hDwB hwint hwnorm hA => ?_⟩
  rcases ht.lt_or_eq with ht' | rfl
  · exact hN0 N (le_of_max_le_left hN) hN1' hf₀ hf₀2 hr hMf P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec
      hBE₁ hBE₂ hη hη2 hχ hχ2 hR hp hY₀ hY hlaw ht' htT hw hbw hw0 hwB hDwB hwint hwnorm hA
  · have ha : 0 < a N := hζ.trans hζa
    have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
    have hex : ∀ t, 0 ≤ t → ∀ ω, ∃ Φ : PS N ≃ₜ PS N, ∀ y, Φ (HRS.picardLim
        (zetaAuxDrift ψ ξ ζ (a N) b E N) (noiseVec N (ν N)) (fun s => W' s ω) y t) = y := by
      intro t ht ω
      obtain ⟨Φ, -, h1, -⟩ := zetaAuxPath_transported_density hψ hξ hζ ha hb hbpos hE N
        (ν := ν N) (hW'.cont ω) (Y := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y)
        (fun y => HRS.isPathSolution_picardLim _ hbL _ (hW'.cont ω) (hW'.zero ω) y) ht
      exact ⟨Φ, h1⟩
    classical
    let Ψ : ℝ → Ω → PS N ≃ₜ PS N := fun t ω =>
      if ht : 0 ≤ t then (hex t ht ω).choose else Homeomorph.refl _
    have hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
        (noiseVec N (ν N)) (fun s => W' s ω) y t) = y := fun t ht ω y => by
      simp only [Ψ, ht, ↓reduceDIte]; exact (hex t ht ω).choose_spec y
    refine ⟨Ψ, hΨ, fun _ k hk s hs => ?_⟩
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    rw [auxDens_zero hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hΨ]
    have hq1 : 1 ≤ q N := by linarith [hN1 N (le_of_max_le_right hN)]
    refine ((levelNormQ_prepared_init_le_GL_of_bounds hf₀ hL hr hMf (q N) hq1 ψ ζ (a N) hψ hζ hζa η χ R p N (w 0) hη hχ hR hN1' hp
      (isC12On_continuous_slice hw h0).measurable (hw0 0 h0) hwint hwnorm k hk).1).trans ?_
    have hCB : initConstBd L r Mf ≤ barB (initConstBd L r Mf) (barrierConstGL ME B) T :=
      (le_barB_zero _ _).trans (barB_mono hC hT.le)
    have hpow : initConstBd L r Mf ^ k ≤ barB (initConstBd L r Mf) (barrierConstGL ME B) T ^ k :=
      pow_le_pow_left₀ hC0 hCB k
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
    nlinarith [Real.exp_pos (16 * R)]

end TerminalFieldCoulomb.Hierarchy
