import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierInitGL
import TerminalFieldCoulomb.Hierarchy.BarrierCompose
import TerminalFieldCoulomb.Hierarchy.LqABridge
import TerminalFieldCoulomb.Hierarchy.PreparedC2

/-!
# The concrete eq:barrier / eq:ordinary composition at `G_L` (nodes `cmp_barrier`,
`cmp_norm_ineq`, `lem_comparison`; the corresponding source passage)

For ONE `N`-particle ζ-auxiliary system launched from the prepared density
`G₀ = preparedDensityPS χ η R p f₀` (`f₀ ∈ C²_c`, smooth cuts, `p ≥ 1/2`), weight `P_k = retWeight N G_L`,
`N_k(s) = levelNormQ N G_L q (G(s)) (w(s)) k`, `g_k = lqLevelRate`:

* `cmp_barrier_of_absorbed_GL`: there is an inverse path-map family `Ψ` such that the absorbed
  per-level data (`LqAbsorbedData` at a.e. `r`, every `k ≤ N`), the smallness and `C(B_* + B_*²) ≤ C_*`
  give eq:barrier `M_k(s) ≤ 2e^{16R} B_*^k exp(C_* N ∫₀ˢ D(κ + b))` on `[0, t]`.
* `cmp_ordinary_of_absorbed_GL`: the same for eq:ordinary (`1 ≤ k ≤ N`).

Discharged here: the integrated `L^q` identity at every level (`lq_level_identity_GL`, A55(b)),
`hnn`, `htop`, `hCs0`, `κ ≥ 0`, `b ≥ 0`, the regularity/symmetry of `G₀`, and the time-zero link
`G(0) = G₀` (`auxDens_zero`). Remaining antecedents, consumed in source form: `hinit0` (proved by
`levelNormQ_prepared_init_le_GL` with `C₀(f₀, q, L)`), the per-level absorbed data `hdat`
(eq:allflux + `lq_rhs_le`), `D` integrable (A43(a)), `q b² ≤ ν`, `A₁ ≥ 0`, and the smallness
(discharged for large `N` by `eventually_barrier_small_budget`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **eq:barrier for one concrete system at `G_L`** (the corresponding source passage); see the module docstring. -/
theorem cmp_barrier_of_absorbed_GL [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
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
    {T : ℝ} (hT : 0 < T)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hinit0 : ∀ k ≤ N, levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
      (preparedDensityPS χ η R p f₀) (w 0) k ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R)) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) ∧
      ∀ {Cs Cd CJ CS1 CS2 : ℝ} {D A1 : ℝ → ℝ},
      IntervalIntegrable D volume 0 t → (∀ s, 0 ≤ D s) → (∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν) →
      (∀ s ∈ Icc 0 t, 0 ≤ A1 s) →
      (∀ k ≤ N, ∀ᵐ r, r ∈ Ioc 0 t →
        0 < levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
          (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k →
        LqAbsorbedData k N q ν (Comparison.kappa a q) Cd CJ CS1 CS2 (b r) (A1 r) (D r)
          (lqLevelRate P (preparedDensityPS χ η R p f₀) Ψ T w q ν ψ ξ ζ a b E k r)
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k ^ (1 / q))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 1) ^ (1 / q))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 2) ^ (1 / q))) →
      (∀ s ∈ Icc 0 t,
        normineq_const Cd CJ CS1 CS2 * (q / ν) * Comparison.kappa a q ^ 2 *
            barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2 +
          normineq_const Cd CJ CS1 CS2 * Comparison.kappa a q * A1 s *
            barB C0 (normineq_const Cd CJ CS1 CS2) T ≤ 1) →
      normineq_const Cd CJ CS1 CS2 * (barB C0 (normineq_const Cd CJ CS1 CS2) T +
        barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2) ≤ Cs →
      ∀ k ≤ N, ∀ s ∈ Icc 0 t,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k ^ (1 / q) ≤
          2 * Real.exp (16 * R) * barB C0 (normineq_const Cd CJ CS1 CS2) T ^ k *
            Real.exp (Cs * N * ∫ u in (0 : ℝ)..s, D u * (Comparison.kappa a q + b u)) := by
  have ha : 0 < a := hζ.trans hζa
  obtain ⟨hG₀, hG₀s⟩ := preparedDensityPS_C2c (N := N) (p := p) hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN
  have hp0 : 0 < p := by linarith
  have hG₀0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp0.le
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, -⟩ := aux_density_regular (k := N) (m := 0)
    hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT
  refine ⟨Ψ, hΨ, ?_⟩
  intro Cs Cd CJ CS1 CS2 D A1 hDi hD0 hqb hA0 hdat hsmall hCs
  obtain ⟨hNc, hgi, hrep⟩ := lq_level_identity_GL hW' hae hψ hξ hζ ha hb hbpos hE hEM hν.le hE2
    hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0
    hmass hdens hGcont hw hbw hw0 hwB hDwB hζa hq ht htT
  have hG0eq : auxDens P (preparedDensityPS χ η R p f₀) Ψ 0 = preparedDensityPS χ η R p f₀ :=
    auxDens_zero hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hΨ
  have hκ : 0 ≤ Comparison.kappa a q := by unfold Comparison.kappa; positivity
  refine eq_barrier_of_absorbed hq hν hν1 hκ hC0 (nonneg_of_normineq_barB_le hCs) ht htT hDi hb
    hD0 (fun s => (hbpos s).le) hqb hA0 levelNormQ_hnn levelNormQ_htop hNc hgi hrep hdat
    (fun k hk => ?_) hsmall hCs
  rw [hG0eq]
  exact hinit0 k hk

/-- **eq:ordinary for one concrete system at `G_L`** (the corresponding source passage); see the module docstring. -/
theorem cmp_ordinary_of_absorbed_GL [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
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
    {T : ℝ} (hT : 0 < T)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hinit0 : ∀ k, 1 ≤ k → k ≤ N → levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
      (preparedDensityPS χ η R p f₀) (w 0) k ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) ∧
      ∀ {Cd CJ : ℝ}, (∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ᵐ r, r ∈ Ioc 0 t →
        0 < levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k →
        LqAbsorbedData k N q ν (Comparison.kappa a q) Cd CJ 0 0 (b r) 0 0
          (lqLevelRate P (preparedDensityPS χ η R p f₀) Ψ T w q ν ψ ξ ζ a b E k r)
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k ^ (1 / q))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 1) ^ (1 / q))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 2) ^ (1 / q))) →
      normineq_const Cd CJ 0 0 * (q / ν) * Comparison.kappa a q ^ 2 *
        (barB C0 (normineq_const Cd CJ 0 0) T * (1 + 2 * R) ^ 8) ^ 2 ≤ 1 →
      ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k ^ (1 / q) ≤
          2 * barB C0 (normineq_const Cd CJ 0 0) T ^ k * ordWeight R k := by
  have ha : 0 < a := hζ.trans hζa
  obtain ⟨hG₀, hG₀s⟩ := preparedDensityPS_C2c (N := N) (p := p) hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN
  have hp0 : 0 < p := by linarith
  have hG₀0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp0.le
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, -⟩ := aux_density_regular (k := N) (m := 0)
    hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT
  refine ⟨Ψ, hΨ, ?_⟩
  intro Cd CJ hqb hdat hsmall
  obtain ⟨hNc, hgi, hrep⟩ := lq_level_identity_GL hW' hae hψ hξ hζ ha hb hbpos hE hEM hν.le hE2
    hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0
    hmass hdens hGcont hw hbw hw0 hwB hDwB hζa hq ht htT
  have hG0eq : auxDens P (preparedDensityPS χ η R p f₀) Ψ 0 = (preparedDensityPS χ η R p f₀) :=
    auxDens_zero hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hΨ
  have hκ : 0 ≤ Comparison.kappa a q := by unfold Comparison.kappa; positivity
  refine eq_ordinary_of_absorbed hq hν hν1 hκ hC0 hR.le ht htT (fun s => (hbpos s).le) hqb
    levelNormQ_hnn levelNormQ_htop (fun k _ hk => hNc k hk) (fun k _ hk => hgi k hk)
    (fun k _ hk => hrep k hk) hdat (fun k hk1 hk => ?_) hsmall
  rw [hG0eq]
  exact hinit0 k hk1 hk

end TerminalFieldCoulomb.Hierarchy
