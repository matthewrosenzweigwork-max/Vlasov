import Mathlib
import TerminalFieldCoulomb.Cube.CubeAbsorbedTime
import TerminalFieldCoulomb.Cube.CubeMarkEstimates
import TerminalFieldCoulomb.Cube.CubeAbsorbedScalars

/-!
# The family producer `cube_absorbed_data` (5c item i7; the corresponding source passage--the corresponding source passage)

For fixed data (`T = t`, `f₀`, `ψ`, the field bounds `M`, `B`) there are constants `C, C_δ ≥ 0`, chosen
before `N, k, u`, such that eventually along `𝓕`, for every cube system at `N` (`a = aC N (ν N)`,
`q = qC N`, `κ = kappaC`, `b = bC`, `d = ± dC`, any inverse-flow family `Ψ`), every level `k ≤ N`
(`k + m = N`) and a.e. `u ∈ (0, t]` with `N_k(u) > 0`, `CubeAbsorbedData` holds with the cube-scale
coefficients
`ε₁ = κ|d|τ a⁻³`, `ε₂ = |d| b τ a⁻³`, `δ₁ = C_δ κ|d|τ J`, `δ₂ = C_δ ν d² τ² a^{-3-3/q} J`
(`τ = t - u`), `g = g_k(u) = q · lqRHS(…)` the time integrand of `cube_level_representation`, and
`M_j = levelNormQ … j ^ (1/q)`.  This is exactly the `hbd` hypothesis of `cube_barrier_of_absorbed`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u v

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`hbd` for the cube family** (the corresponding source passage--the corresponding source passage): see the module docstring. -/
theorem cube_absorbed_data {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {t : ℝ} (ht : 0 < t) {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB0 : 0 ≤ B) :
    ∃ C Cδ : ℝ, 0 ≤ C ∧ 0 ≤ Cδ ∧ ∀ᶠ N in 𝓕,
    ∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) {ζ : ℝ} (hζ : 0 < ζ) (hζa : ζ < aC N (ν N))
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) N) (noiseVec N (ν N)) Y₀
      (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ}
    (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) (hd : d = dC N (ν N) ∨ d = -dC N (ν N))
    (hm0 : m0 = ∫ y, f₀ y * presTransition P₂ Bm (ν N) (spaceMollify ρ E) 0 t
      (testH ψ (aC N (ν N)) x ℓ) y)
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) N)
      (noiseVec N (ν N)) (fun r => W r ω) y s) = y),
    ∀ k ≤ N, ∀ m : ℕ, ∀ hkm : k + m = N,
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc' Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (_hHdef : H = cubeHc k m t (fun r z => cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t)))
      (_hJdef : Jc' = cubeJc ψ ζ (aC N (ν N)) k m t (fun r z => cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t)))
      (_hCdef : Cc = cubeCc ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) k m t (fun r z => cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t)))
      (_hS1def : S1 = cubeS1c ψ ζ (aC N (ν N)) k m t (fun r z => cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t)))
      (_hS2def : S2 = cubeS2c ψ ζ (aC N (ν N)) k m t (fun r z => cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t)))
      (_hS3def : S3 = cubeS3c ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) d (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) k m t
        (fun r z => cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t)) (cubeExpSrc (ν N) d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t)))
      {φ : (Fin k → Phase1) → ℝ}
      (_hφdef : φ = logWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x)),
      ∀ᵐ u, u ∈ Ioc 0 t → 0 < levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) u) k ^ (1 / (qC N : ℝ)) →
        CubeAbsorbedData k N (qC N : ℝ) (ν N) (kappaC N (ν N)) C
          (kappaC N (ν N) * |d| * (t - u) / aC N (ν N) ^ 3)
          (|d| * bC N (ν N) * (t - u) / aC N (ν N) ^ 3)
          (Cδ * (kappaC N (ν N) * |d| * (t - u) * Jc N))
          (Cδ * ((ν N) * d ^ 2 * (t - u) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N))
          ((qC N : ℝ) * lqRHS volume (ν N) (qC N : ℝ) (expWt φ (H u)) (fun i x => velSlot (fderiv ℝ (expWt φ (H u)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc' u x i) (fun i x => Real.exp (φ x) • Cc u x i) (fun x => fderiv ℝ φ x (retField ψ ζ (aC N (ν N)) N (spaceMollify ρ E) u x) + (ν N) * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
            (ν N) * (1 - 2 / (qC N : ℝ)) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 u Z)
            (fun Z => Real.exp (φ Z) * S2 u Z) (fun Z => Real.exp (φ Z) * S3 u Z))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) u) k ^ (1 / (qC N : ℝ)))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) u) (k + 1) ^ (1 / (qC N : ℝ)))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) u) (k + 2) ^ (1 / (qC N : ℝ))) := by
  have hF0 : 0 ≤ Comparison.fluxConst := ENNReal.toReal_nonneg
  obtain ⟨CG, CP, Ch, hCG, hCP, hCh, hest⟩ := cube_mark_estimates.{u} (T := t) hf₀ hψ M B hB0
  have hE2 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  refine ⟨max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG),
    max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) (Real.exp 2 * CP),
    le_max_of_le_left (le_max_of_le_left (by positivity)),
    le_max_of_le_right (by positivity), ?_⟩
  filter_upwards [cube_absorbed_scalars_eventually hpos h𝓕 hL hcond Ch] with N hsc
  obtain ⟨hN1, ha, ha1, hq4, hν, hν1, hqb, hbpos, haq, hlog, hdd⟩ := hsc
  intro Ω mΩ P ℱ _ W hW ξ hξ ζ hζ hζa ρ hρ hρc hρ0 hρ1 E DE hE hM' hB' Y₀ hY₀ Y hY χ η L R p hη hη2
    hL0 hχ hχ2 hR hN hp hlaw Ω₂ _ P₂ _ Bm hBm x ℓ d m0 hd hm0 Ψ hΨ k hk m hkm H Jc' Cc S1 S2 S3
    hHdef hJdef hCdef hS1def hS2def hS3def φ hφdef
  subst hkm
  refine ae_of_all _ fun u hu hMpos => ?_
  have hut : u ∈ Icc 0 t := ⟨hu.1.le, hu.2⟩
  have hq1 : 1 < (qC (k + m) : ℝ) := by linarith
  have hJ : 0 ≤ Jc (k + m) := le_trans (Real.log_nonneg (by
    rw [le_div_iff₀ ha]; linarith)) hlog
  have hlog0 : 0 ≤ Real.log (2 / aC (k + m) (ν (k + m))) := Real.log_nonneg (by
    rw [le_div_iff₀ ha]; linarith)
  have hτ : 0 ≤ t - u := by linarith [hu.2]
  obtain ⟨hg, hDg, hw, hGv, hDw, hD, hSm, hS0, hDS⟩ := hest P₂ Bm hBm (ν (k + m)) ⟨hν.le, hν1⟩ ρ E DE
    hρ hρc hρ0 hρ1 hE hM' hB' (aC (k + m) (ν (k + m))) ha ha1 t ⟨ht.le, le_rfl⟩ ht x ℓ d m0 hm0
    (hdd d hd) u hut (qC (k + m) : ℝ) hq1
  have hκ0 : 0 ≤ kappaC (k + m) (ν (k + m)) := Real.rpow_nonneg ha.le _
  have hpq := holderConjugate_div_sub_one hq1
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have hb0 := hbpos.le
  have ha3 : 0 ≤ (aC (k + m) (ν (k + m)) ^ 3)⁻¹ := by positivity
  have hCmax1 : (8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2 ≤
      max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) :=
    le_max_of_le_left (le_max_left _ _)
  have hCmax2 : Comparison.fluxConst * Real.exp 2 * CG ≤
      max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) :=
    le_max_of_le_left (le_max_right _ _)
  have hCmax3 : 2 * CG ≤
      max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) := le_max_right _ _
  have hD1 : Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP ≤
      max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) (Real.exp 2 * CP) :=
    le_max_left _ _
  have hD2 : Real.exp 2 * CP ≤
      max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) (Real.exp 2 * CP) :=
    le_max_right _ _
  set C := max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) with hCdef'
  set Cδ := max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP)
    (Real.exp 2 * CP) with hCδdef
  have hw' : ∀ z, |cubeExpMark d m0 (cubeGp P₂ Bm (ν (k + m)) ρ E ψ (aC (k + m) (ν (k + m))) x ℓ t) u z| ≤
      Real.exp 2 := fun z => by
    rw [abs_of_nonneg (hw z).1]; exact (hw z).2
  have hq0 : (0 : ℝ) < (qC (k + m) : ℝ) := by linarith
  have hGv0 : 0 ≤ CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹ :=
    mul_nonneg (mul_nonneg hCG hτ) ha3
  have hD0 : 0 ≤ |d| * Real.exp 2 * (CP * (t - u) * aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
      Real.log (2 / aC (k + m) (ν (k + m)))) :=
    mul_nonneg (mul_nonneg hd0 hE2) (mul_nonneg (mul_nonneg (mul_nonneg hCP hτ)
      (Real.rpow_nonneg ha.le _)) hlog0)
  have hDS0 : 0 ≤ ν (k + m) * d ^ 2 * Real.exp 2 * (CP * (t - u) ^ 2 *
      aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) *
      Real.log (2 / aC (k + m) (ν (k + m)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hν.le (sq_nonneg d)) hE2) (mul_nonneg (mul_nonneg
      (mul_nonneg hCP (sq_nonneg _)) (Real.rpow_nonneg ha.le _)) hlog0)
  have hAe : 0 ≤ kappaC (k + m) (ν (k + m)) * |d| * (t - u) / aC (k + m) (ν (k + m)) ^ 3 := by
    have := pow_pos ha 3
    positivity
  have hs1 : Comparison.fluxConst * Comparison.kappa (aC (k + m) (ν (k + m))) (qC (k + m) : ℝ) *
      (|d| * Real.exp 2 * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹)) ≤
      C * (kappaC (k + m) (ν (k + m)) * |d| * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
    have e : Comparison.fluxConst * Comparison.kappa (aC (k + m) (ν (k + m))) (qC (k + m) : ℝ) *
        (|d| * Real.exp 2 * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹)) =
        (Comparison.fluxConst * Real.exp 2 * CG) *
          (kappaC (k + m) (ν (k + m)) * |d| * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
      rw [div_eq_mul_inv]; show Comparison.fluxConst * kappaC (k + m) (ν (k + m)) * _ = _; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hCmax2 hAe
  have hs3 : 2 * |d| * bC (k + m) (ν (k + m)) * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹) ≤
      C * (|d| * bC (k + m) (ν (k + m)) * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
    have e : 2 * |d| * bC (k + m) (ν (k + m)) * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹) =
        (2 * CG) * (|d| * bC (k + m) (ν (k + m)) * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
      rw [div_eq_mul_inv]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hCmax3 (by
      have := pow_pos ha 3
      positivity)
  have hs2 : Comparison.fluxConst * Real.exp 2 * Comparison.kappa (aC (k + m) (ν (k + m)))
      (qC (k + m) : ℝ) * (|d| * Real.exp 2 * (CP * (t - u) *
        aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
        Real.log (2 / aC (k + m) (ν (k + m))))) ≤
      Cδ * (kappaC (k + m) (ν (k + m)) * |d| * (t - u) * Jc (k + m)) := by
    have e1 : Comparison.fluxConst * Real.exp 2 * Comparison.kappa (aC (k + m) (ν (k + m)))
        (qC (k + m) : ℝ) * (|d| * Real.exp 2 * (CP * (t - u) *
          aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
          Real.log (2 / aC (k + m) (ν (k + m))))) =
        (Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| * Real.exp 2 * CP *
          (t - u)) * (aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
          Real.log (2 / aC (k + m) (ν (k + m)))) := by
      show Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * _ = _; ring
    have hn : 0 ≤ Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| *
        Real.exp 2 * CP * (t - u) := by
      have := hCP; have := hκ0; positivity
    have e2 : (Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| * Real.exp 2 *
        CP * (t - u)) * (Real.exp 2 * Jc (k + m)) =
        (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) *
          (kappaC (k + m) (ν (k + m)) * |d| * (t - u) * Jc (k + m)) := by ring
    rw [e1]
    calc _ ≤ (Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| * Real.exp 2 *
          CP * (t - u)) * (Real.exp 2 * Jc (k + m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul haq hlog hlog0 hE2) hn
      _ = _ := e2
      _ ≤ _ := mul_le_mul_of_nonneg_right hD1 (by have := hκ0; positivity)
  have hs4 : ν (k + m) * d ^ 2 * Real.exp 2 * (CP * (t - u) ^ 2 *
      aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) *
      Real.log (2 / aC (k + m) (ν (k + m)))) ≤
      Cδ * (ν (k + m) * d ^ 2 * (t - u) ^ 2 *
        aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) * Jc (k + m)) := by
    have hr := Real.rpow_nonneg ha.le (-3 - 3 / (qC (k + m) : ℝ))
    have hn : 0 ≤ ν (k + m) * d ^ 2 * (t - u) ^ 2 *
        aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) := by
      have := hν.le; positivity
    calc _ = (Real.exp 2 * CP) * (ν (k + m) * d ^ 2 * (t - u) ^ 2 *
          aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) *
          Real.log (2 / aC (k + m) (ν (k + m)))) := by ring
      _ ≤ (Real.exp 2 * CP) * (ν (k + m) * d ^ 2 * (t - u) ^ 2 *
          aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) * Jc (k + m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hn) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hD2 (mul_nonneg hn hJ)
  exact cube_absorbed_data_time k m hW hψ hξ hζ ha hζa (b := fun _ => bC (k + m) (ν (k + m)))
    continuous_const (fun _ => hbpos) hρ hρc hρ0 hρ1 hE hM' hB' hB0 hν.le hY₀ hY hf₀ hf₀2 hη hη2
    hL0 hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 ht hΨ hut hpq hq4 hν hν1 hg hw' hDw hD hD0 hGv0
    hGv hSm hS0 hDS hDS0 hqb hMpos hCmax1 hs1 hs3 hs2 hs4 hHdef hJdef hCdef hS1def hS2def hS3def
    hφdef

end TerminalFieldCoulomb.Cube
