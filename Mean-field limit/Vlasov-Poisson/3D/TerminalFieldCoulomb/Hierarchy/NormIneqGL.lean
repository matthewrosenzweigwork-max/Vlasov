import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierDecoupled

/-!
# eq:normineq for one concrete system at `G_L` (`cmp_norm_ineq`, the corresponding source passage; A62)

* `cmp_norm_ineq_GL`: for the ζ-auxiliary system launched from the prepared density, with a
  positive mark `w` solving the prescribed backward equation, `|w| ≤ B` and `‖Dw‖ ≤ B_d`
  (decoupled, A62), there is the inverse-flow family `Ψ` such that, with
  `N_k(s) = levelNormQ N G_L q (G(s)) (w(s)) k` (so `M_k = N_k^{1/q}`) and `g_k = lqLevelRate`,
  (i) `N_k(s) = N_k(0) + ∫₀ˢ g_k` on `[0, T]` (`N_k` continuous, `g_k` integrable), i.e. `g_k`
  is the time derivative of `N_k = M_k^q`, and (ii) at every `r ∈ [0, T]` with `N_k(r) > 0` and
  `q b(r)² ≤ ν`, for every `k ≤ N`,
  `g_k(r) ≤ q M_k^{q−1} (C k M_k + C k (q/ν) κ² M_{k+1}²/M_k + C k κ A₁ M_{k+1}
     + C N D (κ M_{k+2} + b M_{k+1}))`,
  which is eq:normineq (`M_k' = g_k/(q M_k^{q−1})`). Here `C = barrierConstGL M_E B` depends only
  on the field bound `M_E` and the mark bound `B` (not on `B_d`, `q`, `ν`, `N`, `k`, `a`, `ζ`, `R`),
  `κ = a^{1−3/q}`, `A₁ = velSupA1 (w r)`, `D = velLpD (q/(q−1)) (w r)`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

section NormIneq

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **eq:normineq for one concrete system at `G_L`, decoupled constant** (the corresponding source passage; DEPGRAPH
contract `tfc.src.cmp_norm_ineq`; A62). See the module docstring. -/
theorem cmp_norm_ineq_GL {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hf₀2 : ContDiff ℝ 2 f₀) {q : ℝ} (hq : 4 ≤ q) {L : ℝ} (hL : 0 ≤ L)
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
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hp : 0 < p)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
    {T : ℝ} (hT : 0 < T)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    {Bd : ℝ} (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ Bd)
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) ∧
      (∀ k ≤ N, ContinuousOn (fun s => levelNormQ N
          (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
          (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k) (Icc 0 T)) ∧
      (∀ k ≤ N, IntervalIntegrable
          (lqLevelRate P (preparedDensityPS χ η R p f₀) Ψ T w q ν ψ ξ ζ a b E k) volume 0 T) ∧
      (∀ k ≤ N, ∀ s ∈ Icc 0 T,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k =
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ 0) (w 0) k +
          ∫ u in (0 : ℝ)..s,
            lqLevelRate P (preparedDensityPS χ η R p f₀) Ψ T w q ν ψ ξ ζ a b E k u) ∧
      ∀ k ≤ N, ∀ r ∈ Icc 0 T, q * b r ^ 2 ≤ ν →
        0 < levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k →
        lqLevelRate P (preparedDensityPS χ η R p f₀) Ψ T w q ν ψ ξ ζ a b E k r ≤
          q * (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
              (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k ^ (1 / q)) ^ (q - 1) *
            (barrierConstGL ME B * k *
                levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
                  (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k ^ (1 / q) +
              barrierConstGL ME B * k * (q / ν) * Comparison.kappa a q ^ 2 *
                (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
                  (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 1) ^ (1 / q)) ^ 2 /
                levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
                  (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) k ^ (1 / q) +
              barrierConstGL ME B * k * Comparison.kappa a q * velSupA1 (w r) *
                levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
                  (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 1) ^ (1 / q) +
              barrierConstGL ME B * N * velLpD (q / (q - 1)) (w r) *
                (Comparison.kappa a q *
                  levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
                    (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 2) ^ (1 / q) +
                  b r * levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
                    (auxDens P (preparedDensityPS χ η R p f₀) Ψ r) (w r) (k + 1) ^ (1 / q))) := by
  have ha : 0 < a := hζ.trans hζa
  have hpq : (q / (q - 1)).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (by linarith : (1 : ℝ) < q)).symm
  have hq2 : 2 ≤ q := by linarith
  obtain ⟨hG₀, hG₀s⟩ := preparedDensityPS_C2c (N := N) (p := p) hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN
  have hG₀0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp.le
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, -⟩ := aux_density_regular (k := N) (m := 0)
    hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT
  obtain ⟨hNc, hgi, hrep⟩ := lq_level_identity_GL hW' hae hψ hξ hζ ha hb hbpos hE hEM hν.le hE2
    hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0
    hmass hdens hGcont hw hbw hw0 (fun s hs z => (hwB s hs z).trans (le_max_left B Bd))
    (fun s hs z => (hDwB s hs z).trans (le_max_right B Bd)) hζa hq2 hT.le le_rfl
  refine ⟨Ψ, hΨ, hNc, hgi, hrep, fun k hk r hr hqb hpos => ?_⟩
  have hκ : 0 ≤ Comparison.kappa a q := by unfold Comparison.kappa; positivity
  have hvBd : ∀ z, velDerivNorm (w r) z ≤ Bd := fun z =>
    (velDerivNorm_le _ _).trans (hDwB r hr z)
  obtain ⟨Rr, cβ, cp, σ, ℓ, a', hg, hR', hℓ, ha', hcd, hσ⟩ :=
    lqAbsorbedData_levelRate_GL_dec hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hY₀ hY
      hG₀ hG₀s hlaw (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0 hmass hdens hw hw0 hwB
      hDwB hpq hq hν hν1 hk hr
  rw [hg]
  have hM := Real.rpow_pos_of_pos hpos (1 / q)
  have h := hbd_of_flux_norms (N := N) ℓ a' hM hq2 hν hν1 hqb (hbpos r).le hκ
    (velSupA1_nonneg_of_le hvBd) (velLpD_nonneg _ _)
    (Real.rpow_nonneg (levelNormQ_nonneg _) _) (Real.rpow_nonneg (levelNormQ_nonneg _) _)
    (fun i => (hℓ i).1) (fun i => (hℓ i).2) (fun i => (ha' i).1) (fun i => (ha' i).2) hR' hcd hσ
  exact h

end NormIneq

end TerminalFieldCoulomb.Hierarchy
