import Mathlib
import TerminalFieldCoulomb.Cube.Dec.LimitsExpect
import TerminalFieldCoulomb.Cube.Dec.LimitsLaunch
import TerminalFieldCoulomb.Cube.Dec.LimitsMollify
import TerminalFieldCoulomb.Cube.Dec.LimitsPath
import TerminalFieldCoulomb.Cube.Dec.LimitsLevel
import TerminalFieldCoulomb.Hierarchy.JLimitAccept
import TerminalFieldCoulomb.Hierarchy.JLimitLevel

/-!
# `cube_limits` (the corresponding source passage): the compensated bound for the exact auxiliary law

Source the corresponding source passage: "Use the same smooth approximations `E_j, f_{0,j}` and local regularization as in
Section `sec:hierarchy`. … At fixed `N, ζ`, convergence of the flows and of the prescribed first
variations passes both the compensator and the terminal value as `j → ∞`, by bounded convergence
and initial total variation. Finally remove `ζ` at fixed `N` using pathwise agreement on the
compact time interval. The compensator is bounded independently of `ζ` for fixed `N`."

`cube_limits` (contract amendment A97, source order the corresponding source passage/the corresponding source passage): for an admissible (`C¹`,
compactly supported) launch density `f₀` there is `L₀` such that for every `L_x ≥ L₀`, the cube
parameters, `t > 0`, the bounds `f₀ ≤ M_f`, `supp f₀ ⊆ {‖z‖ ≤ r}`, mollifiers `ψ, φ` and field
bounds `M, B` there is `A₀ > 0` such that eventually along `𝓕`, for the exact auxiliary system
(field `E` of class `C¹`, `‖E‖ ≤ M`, `‖D_xE‖ ≤ B`, `D_xE` uniformly continuous in space) launched
from the prepared law of `f₀` (`R ≥ 1`; the normalizer is the acceptance mass, no premise on
`p`), with `m₀ = ∫ f₀ u(0)` and either sign `d = ±d_N`:
`E[∏ⱼ e^{d(u(s, Zⱼ(s)) − m₀)} · exp(-d ∫₀ˢ ∑ⱼ cⱼ·∇_v u(σ, Zⱼ(σ)) dσ)] ≤ A₀ e^{16R + s}` on `[0, t]`.

Proof: `A₀` from `cube_compensated_test_smooth_expect_D` at `(r + 1, M_f)` (`j`-independent);
`f_{0,j}` (`exists_launch_mollification_rM`), `E_j = ρ_j ⋆ E` (`spaceMollify_seq_inputs_D`);
route R2 for `p_j ≥ 1/2` (`eventually_acceptMass_launch_ge_half`); the `j`-level systems on
`Ω × PS N` (`exists_prod_zetaAux_system`); launch disintegration
(`integral_pathWeightObs_eq_launch`) on both sides, `I_j → I` pointwise
(`tendsto_integral_pathWeightObs_fields`), `G_{0,j} → G₀` with an integrable majorant
(`tendsto_integral_launch_mul`); then `ζ → 0` (`integral_pathWeightObs_le_of_zeta`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u v

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`cube_limits`** (the corresponding source passage; contract A97): the compensated bound passes to the exact auxiliary
law, for an admissible `C¹` launch density and a `C¹` prescribed field, with `A₀` before `N`
and depending only on `t, r, M_f, L_x, ψ, φ, M, B`. -/
theorem cube_limits {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx →
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
    (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
    (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ {t : ℝ}, 0 < t → ∀ r Mf : ℝ, (∀ z, f₀ z ≤ Mf) → (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) →
    ∀ {ψ φ : Space → ℝ}, IsRadialMollifier ψ → IsRadialMollifier φ → ∀ M B : ℝ, 0 ≤ B →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ᶠ N in 𝓕,
    ∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B)
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (auxDrift ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) E N) (noiseVec N (ν N)) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N)
    {χ η : ℝ → ℝ} {R p : ℝ} (hη : IsExcessCut η Lx) (hη2 : ContDiff ℝ 2 η)
    (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ) (hR : 1 ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) (hd : d = dC N (ν N) ∨ d = -dC N (ν N))
    (hm0 : m0 = ∫ y, f₀ y * presTransition P₂ Bm (ν N) E 0 t (testH φ (aC N (ν N)) x ℓ) y),
    ∀ s ∈ Icc 0 t,
      ∫ ω, (∏ j : Fin N, cubeExpMark d m0
          (fun s z => presTransition P₂ Bm (ν N) E s t (testH φ (aC N (ν N)) x ℓ) (toPhaseL z)) s
          ((Y s ω).1 j, (Y s ω).2 j)) *
        Real.exp (-d * ∫ σ in (0 : ℝ)..s,
          presPathPotential ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) E N P₂ Bm (ν N)
            (testH φ (aC N (ν N)) x ℓ) t σ (Y σ ω)) ∂P ≤ A₀ * Real.exp (16 * R + s) := by
  obtain ⟨L₁, hL₁⟩ := eventually_acceptMass_launch_ge_half hf₀
  refine ⟨max L₁ 0, fun Lx hLx ν 𝓕 hpos h𝓕 hL hcond t ht r Mf hMf hr ψ φ hψ hφ M B hB0 => ?_⟩
  have hLx0 : 0 ≤ Lx := (le_max_right _ _).trans hLx
  obtain ⟨fj, hfj, hfjM, hfjr, hRM, hunif⟩ := exists_launch_mollification_rM hf₀ hMf hr
  obtain ⟨A₀, hA₀, hev⟩ := cube_compensated_test_smooth_expect_D.{u, v} hpos h𝓕 hL hcond ht
    (r + 1) Mf hψ hφ M B hB0 hLx0
  obtain ⟨N₁, hN₁⟩ := hL₁ Lx ((le_max_left _ _).trans hLx)
  refine ⟨A₀, hA₀, ?_⟩
  filter_upwards [hev, cube_absorbed_scalars_eventually hpos h𝓕 hL hcond 0,
    h𝓕 (eventually_ge_atTop N₁)] with N hN0 hsc hNN₁
  obtain ⟨hN1, ha, -, -, -, -, -, hbpos, -, -, -⟩ := hsc
  intro Ω mΩ P ℱ _ W hW ξ hξ E DE hE hM hB huc Y₀ hY₀ τ Y hY hτ hYU χ η R p hη hη2 hχ hχ2 hR
    hlaw Ω₂ _ P₂ _ Bm hBm x ℓ d m0 hd hm0 s hs
  have hR0 : 0 < R := by linarith
  set a := aC N (ν N) with ha_def
  set β := bC N (ν N) with hβ_def
  set h := testH φ a x ℓ with hh_def
  obtain ⟨Ch, -, hCh⟩ := testH_C3 hφ
  obtain ⟨hh3, hh0, hh1, -⟩ := hCh a ha x ℓ
  have hh1' : ContDiff ℝ 1 h := hh3.of_le (by norm_num)
  set A0 := Ch * (a ^ 2)⁻¹ with hA0
  set A1 := Ch * (a ^ 3)⁻¹ with hA1
  set V := presPathPotential ψ ξ a (fun _ => β) E N P₂ Bm (ν N) h t with hV
  set g := presMarkObs P₂ Bm (ν N) E h t d m0 s with hg
  set c₀ := (N : ℝ) * (A1 * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β)) with hc₀
  set cg := Real.exp (|d| * (A0 + A0)) ^ N with hcg
  set K := A₀ * Real.exp (16 * R + s) with hK
  have hbβ : ∀ σ ∈ Icc 0 t, (fun _ : ℝ => β) σ ≤ β := fun _ _ => le_rfl
  have hVm : Measurable (uncurry V) := measurable_presPathPotential hBm (ν N) hξ hψ ha
    continuous_const (fun _ => hbpos) hE.toIsLipSpaceField hh3.continuous hh0 N t
  have hV0 : ∀ σ ∈ Icc 0 s, ∀ y, |V σ y| ≤ c₀ := fun σ hσ y =>
    abs_presPathPotential_le hBm (ν N) hξ (fun _ => hbpos) hE hB0 hB hh1' hh0 hh1 hbβ N σ
      ⟨hσ.1, hσ.2.trans hs.2⟩ y
  have hm0K : |m0| ≤ A0 := by
    rw [hm0]
    exact abs_integral_mul_le_of_admissible hf₀ fun z =>
      abs_presTransition_le_of_bound P₂ Bm (ν N) E 0 t hh0 z
  have hgm : Measurable g :=
    (continuous_presMarkObs hBm (ν N) hE.toIsLipSpaceField hh3.continuous hh0 t d m0 s N).measurable
  have hgb : ∀ y, |g y| ≤ cg := fun y => abs_presMarkObs_le (ν N) E hh0 hm0K t d s y
  have hWm : ∀ r, Measurable fun ω => W r ω := fun r => (hW.adapted r).mono (ℱ.le _) le_rfl
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hp0 : 0 < p := pos_of_preparedLaw hY₀m hf₀ hχ hlaw
  have hpm := eq_mass_of_preparedLaw hY₀m hf₀ hη hLx0 hχ hR0 hN1 hp0 hlaw
  -- the smooth fields `E_j = ρ_j ⋆ E`
  obtain ⟨ρ, hρ, hρs⟩ := exists_isMollifierSeq
  obtain ⟨hEj, -, hEconv, hDconv⟩ := spaceMollify_seq_inputs_D hρ hE hM hB huc
  -- the acceptance masses (route R2)
  set mj : ℕ → ℝ := fun j => ∫ z : Fin N → Phase,
    (∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos) with hmjdef
  have hfjc : ∀ j, Continuous (fj j) := fun j => (hfj j).1.2.1.continuous
  have hpt : ∀ z, Tendsto (fun j => fj j z) atTop (𝓝 (f₀ z)) := fun z => hunif.tendsto_at z
  have hmj : Tendsto mj atTop (𝓝 p) := by
    rw [hpm]
    exact tendsto_acceptMass_launch (R := R) hη hLx0 hχ hR0 hN1 hfjc (fun j z => (hRM j z).1)
      (fun j z => (hRM j z).2) hpt
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hN₁ η hη χ hχ N hNN₁ hN1 R hR hfjc
    (fun j z => (hRM j z).1) (fun j z => (hRM j z).2) hpt)
  have hmJ : ∀ i, 1 / 2 ≤ mj (i + J) := fun i => hJ (i + J) (Nat.le_add_left J i)
  have hmJpos : ∀ i, 0 < mj (i + J) := fun i => by linarith [hmJ i]
  have hb₀ : ∀ z, |f₀ z| ≤ Mf := fun z => by rw [abs_of_nonneg (hf₀.1 z)]; exact hMf z
  -- shifted field sequences
  set Ek : ℕ → ℝ → Space → Space := fun i => spaceMollify (ρ (i + J)) E with hEk_def
  set DEk : ℕ → ℝ → Space → Space →L[ℝ] Space := fun i => spaceMollifyDeriv (ρ (i + J)) DE
    with hDEk_def
  have hEk : ∀ i, IsC1SpaceField (Ek i) (DEk i) := fun i => (hEj (i + J)).1
  have hDEk : ∀ i r x, ‖DEk i r x‖ ≤ B := fun i => (hEj (i + J)).2.2
  have hconvE : TendstoUniformlyOn (fun i (q : ℝ × Space) => Ek i q.1 q.2) (uncurry E) atTop
      (Icc 0 t ×ˢ univ) := (hEconv.shift_nat J).tendstoUniformlyOn
  have hconvD : TendstoUniformlyOn (fun i (q : ℝ × Space) => DEk i q.1 q.2) (uncurry DE) atTop
      (Icc 0 t ×ˢ univ) := (hDconv.shift_nat J).tendstoUniformlyOn
  have huc' : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 t, ∀ x x', dist x x' < δ →
      ‖DE r x - DE r x'‖ < ε := fun ε hε => by
    obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
    exact ⟨δ, hδ, fun r _ => hδ' r⟩
  -- the centering constants
  set mk : ℕ → ℝ := fun i => ∫ y, fj (i + J) y * presTransition P₂ Bm (ν N) (Ek i) 0 t h y
    with hmk_def
  have hmk : Tendsto mk atTop (𝓝 m0) := by
    rw [hm0]
    exact tendsto_centering_launch hBm (ν N) hE hEk ht.le hB0 hB hDEk hconvE hconvD huc'
      hh3.continuous hh0 ht.le le_rfl (fun i => hfjc (i + J)) (fun i z => hRM (i + J) z)
      (fun z => (hpt z).comp (tendsto_add_atTop_nat J))
  have hmkK : ∀ i, |mk i| ≤ A0 := fun i =>
    abs_integral_mul_le_of_admissible (hfj (i + J)).1 fun z =>
      abs_presTransition_le_of_bound P₂ Bm (ν N) _ 0 t hh0 z
  -- the `j`-level ingredients
  set Vk : ℕ → ℝ → PS N → ℝ := fun i => presPathPotential ψ ξ a (fun _ => β) (Ek i) N P₂ Bm
    (ν N) h t with hVk_def
  set gk : ℕ → PS N → ℝ := fun i => presMarkObs P₂ Bm (ν N) (Ek i) h t d (mk i) s
    with hgk_def
  have hVkm : ∀ i, Measurable (uncurry (Vk i)) := fun i => measurable_presPathPotential hBm
    (ν N) hξ hψ ha continuous_const (fun _ => hbpos) (hEk i).toIsLipSpaceField hh3.continuous
    hh0 N t
  have hVk0 : ∀ i, ∀ σ ∈ Icc 0 s, ∀ y, |Vk i σ y| ≤ c₀ := fun i σ hσ y =>
    abs_presPathPotential_le hBm (ν N) hξ (fun _ => hbpos) (hEk i) hB0 (hDEk i) hh1' hh0 hh1
      hbβ N σ ⟨hσ.1, hσ.2.trans hs.2⟩ y
  have hgkm : ∀ i, Measurable (gk i) := fun i => (continuous_presMarkObs hBm (ν N)
    (hEk i).toIsLipSpaceField hh3.continuous hh0 t d (mk i) s N).measurable
  have hgkb : ∀ i y, |gk i y| ≤ cg := fun i y => abs_presMarkObs_le (ν N) (Ek i) hh0 (hmkK i)
    t d s y
  set Gk : ℕ → PS N → ℝ := fun i => preparedDensityPS χ η R (mj (i + J)) (fj (i + J))
    with hGk_def
  have hGkm : ∀ i, Measurable (Gk i) := fun i =>
    (continuous_preparedDensityPS (hfj (i + J)).1 hη hLx0 hχ hR0 hN1).measurable
  -- the bound at fixed `ζ` (`j → ∞`)
  have key : ∀ ζ, 0 < ζ → ζ < a → ∀ Yζ : ℝ → Ω → PS N,
      HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a (fun _ => β) E N)
        (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Yζ →
      ∫ ω, pathWeightObs V g d s (fun σ => Yζ σ ω) ∂P ≤ K := by
    intro ζ hζ hζa Yζ hYζ
    have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha continuous_const (fun _ => hbpos)
      hE.toIsLipSpaceField N
    have hbLk : ∀ i, HRS.IsLipschitzDrift (zetaAuxDrift ψ ξ ζ a (fun _ => β) (Ek i) N) :=
      fun i => isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha continuous_const (fun _ => hbpos)
        (hEk i).toIsLipSpaceField N
    have hG₀m := (continuous_preparedDensityPS (p := p) hf₀ hη hLx0 hχ hR0 hN1).measurable
    rw [integral_pathWeightObs_eq_launch hW hbL (hY₀ 0) hYζ hG₀m
      (preparedDensityPS_nonneg hf₀ hχ hp0.le) hlaw hVm hs.1 hV0 hgm hgb d]
    set Ik : ℕ → PS N → ℝ := fun i y => ∫ ω, pathWeightObs (Vk i) (gk i) d s
      (fun σ => HRS.picardLim (zetaAuxDrift ψ ξ ζ a (fun _ => β) (Ek i) N) (noiseVec N (ν N))
        (fun r => W r ω) y σ) ∂P with hIk_def
    -- the bound at each level `j`, through the product space
    have hlevel : ∀ i, ∫ y, Gk i y * Ik i y ≤ K := by
      intro i
      have := isProbabilityMeasure_preparedLaw (hfj (i + J)).1 hη hLx0 hχ hR0 hN1 (hmJpos i)
      obtain ⟨ℱ', Y', hB', hY₀', hY', hmap⟩ := exists_prod_zetaAux_system hW
        (volume.withDensity fun y => ENNReal.ofReal (Gk i y)) hψ hξ hζ ha continuous_const
        (fun _ => hbpos) (hEk i).toIsLipSpaceField (ν N)
      obtain ⟨Ψ', hΨ', -⟩ := exists_invFlow_zetaAux hψ hξ hζ ha continuous_const
        (fun _ => hbpos) (hEk i) (ν N) hB'.cont hB'.zero hB'.measurable
      have hlev : ∫ ω', pathWeightObs (Vk i) (gk i) d s (fun σ => Y' σ ω')
          ∂(P.prod (volume.withDensity fun y => ENNReal.ofReal (Gk i y))) ≤ K :=
        hN0 (hfj (i + J)).1 ((hfj (i + J)).2.of_le (by simp)) (hfjM (i + J))
          (hfjr (i + J)) hB' hξ hζ hζa ((hρs (i + J)).of_le (by simp))
          (hρ.hasCompactSupport _) (hρ.nonneg _) (hρ.integral_eq_one _) hE hM hB hY₀' hY'
          hη hη2 hχ hχ2 hR0 hN1 (hmJ i) hmap P₂ Bm hBm x ℓ d (mk i) hd rfl hΨ' s hs
      rw [integral_pathWeightObs_eq_launch hB' (hbLk i) (hY₀' 0) hY' (hGkm i)
        (preparedDensityPS_nonneg (hfj (i + J)).1 hχ (hmJpos i).le) hmap (hVkm i) hs.1
        (hVk0 i) (hgkm i) (hgkb i) d] at hlev
      refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun y => ?_)) hlev
      simp only [hIk_def]
      congr 1
      exact ((integral_fun_fst (μ := P)
        (ν := volume.withDensity fun y => ENNReal.ofReal (Gk i y))
        (fun ω => pathWeightObs (Vk i) (gk i) d s (fun σ =>
          HRS.picardLim (zetaAuxDrift ψ ξ ζ a (fun _ => β) (Ek i) N) (noiseVec N (ν N))
            (fun r => W r ω) y σ))).trans (by simp)).symm
    -- convergence of the launch integrals
    have hGk : ∀ y, Tendsto (fun i => Gk i y) atTop (𝓝 (preparedDensityPS χ η R p f₀ y)) :=
      fun y => (TendstoUniformly.shift_nat (tendstoUniformly_preparedDensityPS hχ
        (fun j z => (hRM j z).2) hb₀ hunif hp0.ne' hmj) J).tendsto_at y
    have hIk : ∀ y, Tendsto (fun i => Ik i y) atTop (𝓝 (∫ ω, pathWeightObs V g d s
        (fun σ => HRS.picardLim (zetaAuxDrift ψ ξ ζ a (fun _ => β) E N) (noiseVec N (ν N))
          (fun r => W r ω) y σ) ∂P)) := fun y =>
      tendsto_integral_pathWeightObs_fields hψ hξ hζ ha continuous_const (fun _ => hbpos)
        (β := β) (fun _ => le_rfl) hBm (ν N) hE hEk ht.le hB0 hB hDEk hconvE hconvD huc' hh1'
        hh0 hh1 hmk hmkK d hs hW.cont hW.zero hWm y
    have hIkm : ∀ i, Measurable (Ik i) := fun i =>
      (measurable_pathWeightObs_param (Θ := Ω) (hbLk i) (σn := noiseVec N (ν N))
        (w := fun ω r => W r ω) hW.cont hWm (hVkm i) (hgkm i) d
        hs.1).stronglyMeasurable.integral_prod_left'.measurable
    have hIkb : ∀ i y, |Ik i y| ≤ cg * Real.exp (|d| * (c₀ * s)) := fun i y => by
      rw [← Real.norm_eq_abs]
      simp only [hIk_def]
      refine (norm_integral_le_of_norm_le_const (C := cg * Real.exp (|d| * (c₀ * s)))
        (Eventually.of_forall fun ω => ?_)).trans (by simp)
      rw [Real.norm_eq_abs]
      exact abs_pathWeightObs_le hs.1 (hVk0 i) (hgkb i) d _
    have hD : Integrable (fun y : PS N => 2 * ∏ i, (closedBall (0 : Phase) (r + 1)).indicator
        (fun _ => Mf) (phase (y.1 i) (y.2 i))) :=
      (integrable_prod_phase N ((integrableOn_const
        measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall)).const_mul 2
    have hGD : ∀ i y, |Gk i y| ≤ 2 * ∏ i, (closedBall (0 : Phase) (r + 1)).indicator
        (fun _ => Mf) (phase (y.1 i) (y.2 i)) := fun i y =>
      abs_preparedDensityPS_le_indicator hχ (hmJ i) (fun z => hRM (i + J) z) y
    exact le_of_tendsto' (tendsto_integral_launch_mul hGkm hIkm hD hGD hIkb hGk hIk) hlevel
  -- removal of `ζ`
  set ζn : ℕ → ℝ := fun n => a / 2 * (1 / ((n : ℝ) + 1)) with hζn_def
  have hζn : ∀ n, 0 < ζn n := fun n => by positivity
  have hζna : ∀ n, ζn n < a := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have : ζn n ≤ a / 2 := by
      simp only [hζn_def]
      exact mul_le_of_le_one_right (by positivity) h1
    linarith
  have hζn0 : Tendsto ζn atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => a / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (a / 2)
  have hex := fun n => exists_zetaAux_strong hW hψ hξ (hζn n) ha continuous_const
    (fun _ => hbpos) hE.toIsLipSpaceField (ν N) Y₀ hY₀
  choose Yn hYn using hex
  show ∫ ω, pathWeightObs V g d s (fun σ => Y σ ω) ∂P ≤ K
  exact integral_pathWeightObs_le_of_zeta hW hψ hξ ha continuous_const (fun _ => hbpos)
    hE.toIsLipSpaceField (hY₀ 0) hY hτ hYU hζn hζn0 hYn hVm hs.1 hV0 hgm hgb d
    fun n => key (ζn n) (hζn n) (hζna n) (Yn n) (hYn n)

end TerminalFieldCoulomb.Cube
