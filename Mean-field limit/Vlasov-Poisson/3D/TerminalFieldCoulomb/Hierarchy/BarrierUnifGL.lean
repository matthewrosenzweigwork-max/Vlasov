import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierDecoupled
import TerminalFieldCoulomb.Hierarchy.InitUnifQ

/-!
# eq:barrier at `G_L` with decoupled mark bounds and a `q`-uniform initial constant
(A62; nodes `cmp_barrier`, `lem_comparison`; the corresponding source passage, the corresponding source passage)

* `cmp_barrier_GL_of_init`: `cmp_barrier_GL` with `|w| ≤ B`, `‖Dw‖ ≤ B_d` separate (the constant
  `barrierConstGL M_E B` does not involve `B_d`) and the initial bound `hinit0` at a given `C₀`.
* `cmp_barrier_GL_unif`: `C₀ = C₀(f₀, L)` chosen before `q ≥ 4` (`levelNormQ_prepared_init_le_GL_unif`),
  `hinit0` discharged from `∫ f₀ w(0) = 1`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory

section Compose

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **eq:barrier for one concrete system at `G_L`, decoupled mark bounds, given `C₀`** (the corresponding source passage,
A62): as `cmp_barrier_GL`, with `|w| ≤ B` and `‖Dw‖ ≤ B_d` separate; `B_* = barB C₀ C T`,
`C = barrierConstGL M_E B` independent of `B_d`. -/
theorem cmp_barrier_GL_of_init {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hf₀2 : ContDiff ℝ 2 f₀) {q : ℝ} (hq : 4 ≤ q) {L : ℝ} (hL : 0 ≤ L) {C0 : ℝ} (hC0 : 0 ≤ C0)
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {η χ : ℝ → ℝ} {R p : ℝ} (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hp : 1 / 2 ≤ p)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
    {T : ℝ} (hT : 0 < T)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    {Bd : ℝ} (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ Bd)
    (hν : 0 < ν) (hν1 : ν ≤ 1) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hinit0 : ∀ k ≤ N, levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
      (preparedDensityPS χ η R p f₀) (w 0) k ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R)) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) ∧
      ∀ {Cs : ℝ}, (∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν) →
      (∀ s ∈ Icc 0 t,
        barrierConstGL ME B * (q / ν) * Comparison.kappa a q ^ 2 *
            barB C0 (barrierConstGL ME B) T ^ 2 +
          barrierConstGL ME B * Comparison.kappa a q * velSupA1 (w s) *
            barB C0 (barrierConstGL ME B) T ≤ 1) →
      barrierConstGL ME B *
        (barB C0 (barrierConstGL ME B) T +
          barB C0 (barrierConstGL ME B) T ^ 2) ≤ Cs →
      ∀ k ≤ N, ∀ s ∈ Icc 0 t,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k ^ (1 / q) ≤
          2 * Real.exp (16 * R) * barB C0 (barrierConstGL ME B) T ^ k *
            Real.exp (Cs * N * ∫ u in (0 : ℝ)..s,
              velLpD (q / (q - 1)) (w u) * (Comparison.kappa a q + b u)) := by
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
  intro Cs hqb hsmall hCs
  obtain ⟨hNc, hgi, hrep⟩ := lq_level_identity_GL hW' hae hψ hξ hζ ha hb hbpos hE hEM hν.le hE2
    hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0
    hmass hdens hGcont hw hbw hw0 (fun s hs z => (hwB s hs z).trans (le_max_left B Bd))
    (fun s hs z => (hDwB s hs z).trans (le_max_right B Bd)) hζa hq2 ht htT
  have hG0eq : auxDens P (preparedDensityPS χ η R p f₀) Ψ 0 = preparedDensityPS χ η R p f₀ :=
    auxDens_zero hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hΨ
  have hκ : 0 ≤ Comparison.kappa a q := by unfold Comparison.kappa; positivity
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans htT⟩
  have hvBd : ∀ s ∈ Icc 0 T, ∀ z, velDerivNorm (w s) z ≤ Bd := fun s hs z =>
    (velDerivNorm_le _ _).trans (hDwB s hs z)
  have hDi : IntervalIntegrable (fun u => velLpD (q / (q - 1)) (w u)) volume 0 t :=
    intervalIntegrable_velLpD hp0 ht
      (hw.cont_fderiv.mono (prod_mono (Icc_subset_Icc le_rfl htT) subset_rfl))
      (fun s hs z => hvBd s (hsub s hs) z)
  refine eq_barrier_of_absorbed hq2 hν hν1 hκ hC0 (nonneg_of_normineq_barB_le hCs) ht htT hDi hb
    (fun s => velLpD_nonneg _ _) (fun s => (hbpos s).le) hqb
    (fun s hs => velSupA1_nonneg_of_le (hvBd s (hsub s hs))) levelNormQ_hnn levelNormQ_htop hNc hgi
    hrep (fun k hk => ae_of_all _ fun r hr _ => lqAbsorbedData_levelRate_GL_dec hW' hae hψ hξ hζ hζa
      hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hlaw
      (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0 hmass hdens hw hw0 hwB hDwB hpq hq hν
      hν1 hk ⟨hr.1.le, hr.2.trans htT⟩)
    (fun k hk => ?_) hsmall hCs
  rw [hG0eq]
  exact hinit0 k hk

end Compose

end TerminalFieldCoulomb.Hierarchy
