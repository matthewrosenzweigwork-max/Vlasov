import Mathlib
import TerminalFieldCoulomb.Cube.Dec.CompensatedTest
import TerminalFieldCoulomb.Cube.PathWeightEndpoint

/-!
# `cube_limits` (the corresponding source passage), part 1: the level-zero mass as a path-functional expectation

At fixed smooth data (`E_j = spaceMollify ρ E`, `f₀ ∈ C²`, `0 < ζ < a`) the level-zero mass
`H₀(s) = ∫ F_N(s) ∏ⱼ w(s, zⱼ)` of the decoupled density `cubeDensD` equals the expectation of the
path functional `∏ⱼ e^{d(u(s, Zⱼ(s)) − m₀)} · exp(-d ∫₀ˢ ∑ⱼ cⱼ·∇_v u(σ, Zⱼ(σ)) dσ)` (the corresponding source passage "defines a
density `F_N(s)` by endpoint evaluation"; the corresponding source passage for `s = t`).  This is the form in which the
compensated bound passes through `j → ∞` and `ζ → 0` (the corresponding source passage), since the path weight is a path
functional, not a time marginal (A80).

* `markedMarginalCast_zero_eq_integral`: `H₀ = ∫ G ∏ⱼ w(zⱼ)` (no measurability needed).
* `abs_presTransition_le`: `|P_{s,t} h| ≤ sup |h|`.
* `cube_level_zero_expect_D`: the identity at fixed smooth data.
* `cube_compensated_test_smooth_expect_D`: `cube_compensated_test_smooth_D` in expectation form
  (same constants, same quantifier order: `A₀` before `N` and `f₀`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

theorem markedMarginalCast_zero_eq_integral_aux (m : ℕ) (G : PS (0 + m) → ℝ) (w : Phase1 → ℝ) :
    markedMarginalCast 0 m rfl G w (fun j => isEmptyElim j) =
      ∫ y : PS (0 + m), G y * ∏ j : Fin (0 + m), w (y.1 j, y.2 j) := by
  have hv : (volume : Measure (Fin 0 → Phase1)) = Measure.dirac (fun j => isEmptyElim j) := by
    rw [volume_pi]; exact Measure.pi_of_empty _ _
  have := sigmaFinite_volume_pi m
  have hmp := measurePreserving_markSplit 0 m
  rw [← hmp.symm.integral_comp', hv, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left _).integral_map]
  unfold markedMarginalCast markedMarginal
  refine integral_congr_ae (Eventually.of_forall fun Z' => ?_)
  simp only [castPS_rfl]
  congr 1
  rw [Fin.prod_univ_add]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [markSplit_symm_natAdd]

theorem markedMarginalCast_zero_eq_integral {m N : ℕ} (h : 0 + m = N) (G : PS N → ℝ)
    (w : Phase1 → ℝ) :
    markedMarginalCast 0 m h G w (fun j => isEmptyElim j) =
      ∫ y : PS N, G y * ∏ j : Fin N, w (y.1 j, y.2 j) := by
  subst h
  exact markedMarginalCast_zero_eq_integral_aux m G w


universe u v

/-- `|P_{s,t} h| ≤ A` for a test bounded by `A`. -/
theorem abs_presTransition_le {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (E : ℝ → Space → Space)
    (s t : ℝ) {h : Phase → ℝ} {A : ℝ} (hA : ∀ z, |h z| ≤ A) (z : Phase) :
    |presTransition P₂ Bm ν E s t h z| ≤ A := by
  unfold presTransition
  have := norm_integral_le_of_norm_le_const (μ := P₂) (C := A)
    (f := fun ω => h (presFlow E (noisePath Bm ν ω) s z t))
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hA _)
  simpa [Real.norm_eq_abs] using this

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Level-zero mass as an expectation of the path functional** (the corresponding source passage, the corresponding source passage) at fixed smooth
data: `H₀(s) = E[∏ⱼ w(s, Zⱼ(s)) · exp(-d ∫₀ˢ ∑ⱼ cⱼ·∇_v u(σ, Zⱼ(σ)) dσ)]`, `w = e^{d(u − m₀)}`. -/
theorem cube_level_zero_expect_D {N : ℕ} {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ mΩ} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) (ν : ℝ)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {χ η : ℝ → ℝ} {Lx R p : ℝ}
    (hη : IsExcessCut η Lx) (hLx : 0 ≤ Lx) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N)
    (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm) (x : Space) (ℓ : Fin 3) (d m0 : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
      (noiseVec N ν) (fun r => W r ω) y s) = y)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    markedMarginalCast 0 N (Nat.zero_add N)
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d t W Ψ s)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) s) (fun j => isEmptyElim j) =
      ∫ ω, (∏ j : Fin N, cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) s
          ((Y s ω).1 j, (Y s ω).2 j)) *
        Real.exp (-d * ∫ σ in (0 : ℝ)..s,
          presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH φ a x ℓ) t σ (Y σ ω)) ∂P := by
  obtain ⟨hEm, -, -, -⟩ := isC1SpaceField_spaceMollify
    (hρ.continuous.integrable_of_hasCompactSupport hρc) hρ0 hρ1 hE hM
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hEm.toIsLipSpaceField N
  have hs0 : 0 ≤ s := hs.1
  -- inverse-flow data at time `s`
  have hΨμ : ∀ ω, MeasurePreserving (Ψ s ω) volume volume := fun ω => by
    obtain ⟨Φ, hΦμ, h1, -⟩ := zetaAuxPath_transported_density hψ hξ hζ ha hb hbpos hEm N
      (ν := ν) (hW.cont ω) (Y := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
        (noiseVec N ν) (fun r => W r ω) y)
      (fun y => HRS.isPathSolution_picardLim _ hbL _ (hW.cont ω) (hW.zero ω) y) hs0
    rwa [homeomorph_eq_of_leftInverse (hΨ s hs0 ω) h1]
  obtain ⟨Ψ', hΨ', hΨ'm⟩ := exists_invFlow_zetaAux hψ hξ hζ ha hb hbpos hEm ν
    hW.cont hW.zero hW.measurable
  have hjm : Measurable fun pr : Ω × PS N => Ψ s pr.1 pr.2 := by
    have e : (fun pr : Ω × PS N => Ψ s pr.1 pr.2) = fun pr => Ψ' s pr.1 pr.2 := funext fun pr =>
      by rw [homeomorph_eq_of_leftInverse (hΨ s hs0 pr.1) (hΨ' s hs0 pr.1)]
    rw [e]; exact hΨ'm s hs0
  -- the path potential
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testHD.{u} hψ hφ hξ ha N hρ hρc hρ0 hρ1
    hE hM hB hB0 ht hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  -- the marks
  obtain ⟨Ch, -, hCh⟩ := testH_C3 hφ
  obtain ⟨hh3, hh0, -⟩ := hCh a ha x ℓ
  set A := Ch * (a ^ 2)⁻¹ with hA
  have hGb : ∀ z, |cubeGpD P₂ Bm ν ρ E φ a x ℓ t s z| ≤ A := fun z =>
    abs_presTransition_le P₂ Bm ν _ s t hh0 _
  have hGc : Continuous (cubeGpD P₂ Bm ν ρ E φ a x ℓ t s) := by
    unfold cubeGpD
    exact (continuous_presTransition_initial hBm ν
      (isC1SpaceField_spaceMollify (hρ.continuous.integrable_of_hasCompactSupport hρc) hρ0 hρ1
        hE hM).1.toIsLipSpaceField hh3.continuous hh0 s t).comp toPhaseL.continuous
  set g : PS N → ℝ := fun y => ∏ j : Fin N, cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) s
    (y.1 j, y.2 j) with hg
  have hgm : Measurable g := by
    refine Finset.measurable_prod _ fun j _ => ?_
    unfold cubeExpMark
    exact Real.measurable_exp.comp (measurable_const.mul ((hGc.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst |>.prodMk
        ((measurable_pi_apply j).comp measurable_snd))).sub measurable_const))
  set c := Real.exp (|d| * (A + |m0|)) with hc
  have hgb : ∀ y, |g y| ≤ c ^ N := fun y => by
    simp only [hg]
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _j : Fin N, c := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
          unfold cubeExpMark
          rw [abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hGb _) le_rfl))
            (abs_nonneg _)
      _ = c ^ N := by simp
  have hG₀m := (continuous_preparedDensityPS (p := p) hf₀ hη hLx hχ hR hN).measurable
  have key := expect_path_weight_eq_integral_pathWeightedDens hW hbL (hY₀ 0) hY hG₀m
    (preparedDensityPS_nonneg hf₀ hχ hp) hlaw hs0 (Ψ s) (hΨ s hs0) hΨμ hjm hVm
    (fun σ hσ y => hV0 σ ⟨hσ.1, hσ.2.trans hs.2⟩ y) hgm hgb d
  rw [markedMarginalCast_zero_eq_integral, cubeDensD_def]
  exact key.symm

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **The compensated test at fixed smooth data, expectation form** (the corresponding source passage): the statement of
`cube_compensated_test_smooth_D` with the level-zero mass written as the expectation of the
path functional (`cube_level_zero_expect_D`):
`E[∏ⱼ e^{d(u(s,Zⱼ(s)) − m₀)} · exp(-d ∫₀ˢ ∑ⱼ cⱼ·∇_v u(σ, Zⱼ(σ)) dσ)] ≤ A₀ e^{16R + s}` on `[0, t]`,
`A₀` before `N` and `f₀`, depending only on `t, r, Mf, Lx, ψ, φ, M, B`. -/
theorem cube_compensated_test_smooth_expect_D {ν : ℕ → ℝ} {𝓕 : Filter ℕ}
    (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {t : ℝ} (ht : 0 < t) (r Mf : ℝ)
    {ψ φ : Space → ℝ} (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (M B : ℝ) (hB0 : 0 ≤ B)
    {Lx : ℝ} (hLx : 0 ≤ Lx) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ᶠ N in 𝓕, ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → ContDiff ℝ 2 f₀ →
    (∀ z, f₀ z ≤ Mf) → (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) →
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
    {χ η : ℝ → ℝ} {R p : ℝ}
    (hη : IsExcessCut η Lx) (hη2 : ContDiff ℝ 2 η) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hN : 1 ≤ N) (hp : 1 / 2 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) (hd : d = dC N (ν N) ∨ d = -dC N (ν N))
    (hm0 : m0 = ∫ y, f₀ y * presTransition P₂ Bm (ν N) (spaceMollify ρ E) 0 t
      (testH φ (aC N (ν N)) x ℓ) y)
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) N)
      (noiseVec N (ν N)) (fun r => W r ω) y s) = y),
    ∀ s ∈ Icc 0 t,
      ∫ ω, (∏ j : Fin N, cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t) s
          ((Y s ω).1 j, (Y s ω).2 j)) *
        Real.exp (-d * ∫ σ in (0 : ℝ)..s,
          presPathPotential ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) N P₂ Bm (ν N)
            (testH φ (aC N (ν N)) x ℓ) t σ (Y σ ω)) ∂P ≤ A₀ * Real.exp (16 * R + s) := by
  obtain ⟨A₀, hA₀, hev⟩ := cube_compensated_test_smooth_D.{u, v} hpos h𝓕 hL hcond ht r Mf hψ hφ M B hB0 hLx
  refine ⟨A₀, hA₀, ?_⟩
  filter_upwards [hev, cube_absorbed_scalars_eventually hpos h𝓕 hL hcond 0] with N hN0 hsc
  obtain ⟨-, -, -, -, -, -, -, hbpos, -, -, -⟩ := hsc
  intro f₀ hf₀ hf₀2 hMf hr Ω mΩ P ℱ _ W hW ξ hξ ζ hζ hζa ρ hρ hρc hρ0 hρ1 E DE hE hM' hB' Y₀ hY₀ Y hY
    χ η R p hη hη2 hχ hχ2 hR hN hp hlaw Ω₂ _ P₂ _ Bm hBm x ℓ d m0 hd hm0 Ψ hΨ s hs
  have h := hN0 hf₀ hf₀2 hMf hr hW hξ hζ hζa hρ hρc hρ0 hρ1 hE hM' hB' hY₀ hY hη hη2 hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hd hm0 hΨ s hs
  rwa [cube_level_zero_expect_D hW hψ hφ hξ hζ (hζ.trans hζa) continuous_const
    (fun _ => hbpos) hρ hρc hρ0 hρ1 hE hM' hB' hB0 (ν N) hY₀ hY
    hf₀ hη hLx hχ hR hN (by linarith) hlaw P₂ Bm hBm x ℓ d m0 ht.le hΨ hs] at h

end TerminalFieldCoulomb.Cube
