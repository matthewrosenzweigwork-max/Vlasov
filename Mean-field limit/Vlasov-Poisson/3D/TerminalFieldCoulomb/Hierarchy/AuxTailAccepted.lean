import Mathlib
import TerminalFieldCoulomb.Hierarchy.AcceptedFiltration
import TerminalFieldCoulomb.Hierarchy.ParamConsumers

/-!
# The the corresponding source passage exponential energy tail for the accepted auxiliary system (assembly)

Source (the corresponding source passage). "For the accepted auxiliary process write `Y = √(1 + H^a)`. Formula (eq:energy)
gives an upper drift bound `C_T` for `Y` and quadratic variation rate at most `ν/N` for its
martingale part. The accepted initial energy is at most `C + R/N`. For all large `N`, the
exponential martingale inequality therefore gives `P_aux(sup_{s≤T} H^a(s) > C_T) ≤ e^{−c_T N/ν}`".

`aux_energy_tail_accepted` assembles the reviewed pieces at the source's parameters
(eq:pars, the corresponding source passage): `a = aParam N ν_N`, threshold `b = bParam A N ν_N`, `R = RParam N ν_N`, the
prescribed field `E = clampField 1 f T₀` (A4), under the standing hypotheses on `ν_N`
(`ν_N > 0`, `ν_N → 0`, the logarithmic window with a constant above the `prep_parameters`
threshold).
* the accepted event `𝒜 = {ξ < acceptFactor(X₀)}` has `P(𝒜) ≥ 1/2 > 0` (`acceptProb_ge_half`;
  `R_N ≥ 1` eventually since `Γ_N → ∞`, `tendsto_gammaN_atTop`);
* under `Q = P(· | 𝒜)` there are a Brownian filtration and a continuous noise `W'` equal
  `Q`-a.s. to the original noise (`accepted_brownianFiltration`), and an initial datum `Y₀` that
  is adapted, collision-free for every `ω`, and `Q`-a.s. equal to the sample `Z = (X₀, V₀)`
  (A23 a: modification on a `Q`-null set, adapted to the completed filtration);
* a maximal collision-free solution of (eq:aux) exists (`aux_exists_maximal`), and every maximal
  collision-free solution satisfies
  `Q(τ ≤ T or sup_{t ≤ T} H^a(Y_t) ≥ C_T) ≤ exp(−N/(2 ν_N T))`.
The level `C_T = tailLevel M₀ (3/2 + C_E + 2) T` is chosen before `A`, `ν`, `N`, the cuts, the
mollifier, the clip profile and the probability space: `M₀ = (1 + V² + L + 1)/2 + 1` is the
uniform initial energy (A17 ii, `V` the velocity radius of `supp f₀`), `C_E` depends on `f, T`
only, and `B̄ = 1` (eventually `b ≤ 1` on `[0, T]`, `eventually_bParam_le_one`). The rate is
`c_T = 1/(2T)`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Glassey

universe u

/-- **the corresponding source passage for the accepted auxiliary system.** -/
theorem aux_energy_tail_accepted {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT : 0 < T) {f₀ : Phase → ℝ}
    {f : ℝ → Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ CT : ℝ, ∀ A : ℝ, 0 ≤ A → ∃ Cwin : ℝ,
      ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, Cwin < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ η : ℝ → ℝ, IsExcessCut η L → ∀ χ : ℝ → ℝ, IsAcceptCut χ →
      ∀ (ψ : Space → ℝ) (ξc : ℝ → ℝ), IsRadialMollifier ψ → IsClipProfile ξc →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) (ξ : Ω → ℝ),
        IsStandardLaunch P N f₀ X₀ V₀ W → Measurable ξ →
        HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P →
        IndepFun ξ (fun ω => ((X₀ ω, V₀ ω), fun i t => W i t ω)) P →
        P {ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)} ≠ 0 ∧
        ∃ (W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ) (ℱ : Filtration ℝ mΩ) (Y₀ : Ω → PS N),
          (∀ᵐ ω ∂(P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]),
            ∀ t, W' t ω = noisePath (fun t i => W i t ω) t) ∧
          HRS.IsBrownianFiltration (P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}])
            ℱ W' ∧
          (∀ t : ℝ, Measurable[ℱ t] Y₀) ∧ (∀ ω, Y₀ ω ∈ noColl N) ∧
          (∀ᵐ ω ∂(P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]),
            Y₀ ω = (X₀ ω, V₀ ω)) ∧
          (∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
            HRS.IsAdditiveSDESolution
              (P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]) ℱ W'
              (auxDrift ψ ξc (aParam N (ν N)) (bParam A N (ν N)) (clampField 1 f T₀) N)
              (noiseVec N (ν N)) Y₀ τ Y ∧
            ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) ∧
          ∀ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
            HRS.IsAdditiveSDESolution
              (P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]) ℱ W'
              (auxDrift ψ ξc (aParam N (ν N)) (bParam A N (ν N)) (clampField 1 f T₀) N)
              (noiseVec N (ν N)) Y₀ τ Y →
            (∀ᵐ ω ∂(P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]),
              ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) →
            (∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
              HRS.IsAdditiveSDESolution
                (P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]) ℱ W'
                (auxDrift ψ ξc (aParam N (ν N)) (bParam A N (ν N)) (clampField 1 f T₀) N)
                (noiseVec N (ν N)) Y₀ τ' Y' →
              (∀ᵐ ω ∂(P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]),
                ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
              ∀ᵐ ω ∂(P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]), τ' ω ≤ τ ω) →
            P[|{ω | ξ ω < acceptFactor χ η (RParam N (ν N)) N (X₀ ω)}]
                {ω | τ ω ≤ (T : WithTop ℝ) ∨ ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧
                  CT ≤ pairEnergy (potentialLocal ψ (aParam N (ν N))) N (Y t ω)} ≤
              ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν N * T)))) := by
  -- the velocity radius of the launch support
  obtain ⟨Vm, hVm⟩ := hf₀.2.2.1.isCompact.isBounded.subset_closedBall (0 : Phase)
  set V := max Vm 0 with hVdef
  have hvel : ∀ z ∈ tsupport f₀, ‖z.vel‖ ≤ V := fun z hz => by
    have := hVm hz
    rw [mem_closedBall_zero_iff] at this
    exact (norm_vel_le z).trans (this.trans (le_max_left _ _))
  obtain ⟨La, hLa⟩ := acceptProb_ge_half hf₀
  obtain ⟨DE, hDE, -, -, -⟩ := Prescribed.vpField_isC1SpaceField hT₀ hf hfs
  have hE := hDE.toIsLipSpaceField
  refine ⟨max La 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Na, hNa⟩ := hLa L ((le_max_left _ _).trans hL)
  obtain ⟨CE, hCE0, hCE⟩ := aux_energy_tail_uniform_vpField.{u} hT₀ hf hfs hT
  set M₀ : ℝ := (1 + V ^ 2 + L + 1) / 2 + 1 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  refine ⟨tailLevel M₀ (3 / 2 + CE + 2 * 1) T, fun A hA => ?_⟩
  obtain ⟨Cwin, hCwin0, hprep⟩ := prep_parameters A T
  refine ⟨Cwin, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨c, hc, hwin'⟩ := hwin
  obtain ⟨hlim1, -, -, hev⟩ := hprep ν hpos hν0 ⟨c, hc, hwin'⟩
  have hΓ := tendsto_gammaN_atTop hpos hν0 (hCwin0.trans_lt hc) hwin'
  have hall : ∀ᶠ N : ℕ in atTop, Na ≤ N ∧ 1 ≤ N ∧ ν N ≤ 1 ∧ 0 ≤ gammaN N (ν N) ∧
      ∀ s ∈ Icc (0 : ℝ) T, bParam A N (ν N) s ≤ 1 := by
    filter_upwards [eventually_ge_atTop Na, eventually_ge_atTop 1, hev,
      hΓ.eventually (eventually_ge_atTop 0), eventually_bParam_le_one A T hA hpos hν0 hlim1]
      with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3.2.2.2.1, h4, h5⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hall
  refine ⟨N₀, fun N hN η hη χ hχ ψ ξc hψ hξc Ω mΩ P _ X₀ V₀ W ξ hlaunch hξm hξ hind => ?_⟩
  obtain ⟨hNaN, hN1, hν1, hΓ0, hb1⟩ := hN₀ N hN
  have hν : 0 < ν N := hpos N hN1
  set R := RParam N (ν N) with hRdef
  have hR1 : 1 ≤ R := by
    rw [hRdef, RParam]; exact Real.one_le_exp (by positivity)
  have hR0 : 0 < R := by linarith
  set a := aParam N (ν N)
  have ha : 0 < a := aParam_pos hN1 hν
  set b := bParam A N (ν N)
  have hb : Continuous b := continuous_bParam A N (ν N)
  have hbpos : ∀ s, 0 < b s := fun s => bParam_pos A s hN1 hν hν1
  -- `P(𝒜) ≥ 1/2`
  have hind2 : IndepFun ξ (fun ω => (X₀ ω, V₀ ω)) P :=
    hind.comp measurable_id measurable_fst
  have hhalf := hNa η hη χ hχ N hNaN hN1 R hR1 P X₀ V₀ W ξ hlaunch hξm hξ hind2
  set S := {ω | ξ ω < acceptFactor χ η R N (X₀ ω)} with hSdef
  have hP : P S ≠ 0 := by
    intro h0
    rw [measureReal_def, h0] at hhalf
    norm_num at hhalf
  refine ⟨hP, ?_⟩
  obtain ⟨hQp, -, W', hW'm, hae, hBF, hZm⟩ :=
    accepted_brownianFiltration hη hL0 hχ hR0 hN1 hlaunch hξm hind hP
  set Q := P[|S]
  set ℱ := HRS.generatedFiltration Q (fun ω => ((X₀ ω, V₀ ω) : PS N)) hlaunch.1 W' hW'm
  -- `Q`-a.s. facts on the initial sample
  have hX₀m : Measurable X₀ := measurable_fst.comp hlaunch.1
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ hR0 hN1).continuous
  have hSm : MeasurableSet S := measurableSet_lt hξm (hacc_c.measurable.comp hX₀m)
  have hξ0 : ∀ᵐ ω ∂P, 0 ≤ ξ ω := by
    have h : ∀ᵐ x ∂(P.map ξ), x ∈ Icc (0 : ℝ) 1 := by
      rw [hξ.map_eq]; exact ae_restrict_mem measurableSet_Icc
    filter_upwards [ae_of_ae_map hξm.aemeasurable h] with ω hω using hω.1
  have hvb : ∀ᵐ ω ∂P, ∀ i, ‖V₀ ω i‖ ≤ V := by
    filter_upwards [ae_mem_tsupport hlaunch hf₀] with ω hω i
    simpa using hvel _ (hω i)
  have hQacc : ∀ᵐ ω ∂Q, 0 < acceptFactor χ η R N (X₀ ω) ∧ ∀ i, ‖V₀ ω i‖ ≤ V := by
    filter_upwards [ae_cond_mem hSm, cond_absolutelyContinuous.ae_le hξ0,
      cond_absolutelyContinuous.ae_le hvb] with ω h1 h2 h3
    exact ⟨h2.trans_lt h1, h3⟩
  have hZU : ∀ᵐ ω ∂Q, ((X₀ ω, V₀ ω) : PS N) ∈ noColl N := by
    filter_upwards [hQacc] with ω h
    exact mem_noColl_of_accept hχ hR0 (y := (X₀ ω, V₀ ω)) h.1
  obtain ⟨Y₀, hY₀m, hY₀U, hY₀Z⟩ := exists_noColl_modification (ℱ := ℱ) hZm hZU
  have hH₀ : ∀ᵐ ω ∂Q, pairEnergy (potentialLocal ψ a) N (Y₀ ω) ≤ M₀ := by
    filter_upwards [hY₀Z, hQacc] with ω h1 h2
    rw [h1]
    exact (pairEnergy_le_M0_of_accept_RParam hη hL0 hχ hN1 hν (y := (X₀ ω, V₀ ω)) h2.2
      h2.1).2 ψ hψ a ha
  refine ⟨W', ℱ, Y₀, hae, hBF, hY₀m, hY₀U, hY₀Z, ?_, fun τ Y hsol hYU hmax => ?_⟩
  · obtain ⟨τ, Y, -, -, hsol, hYU, -, -⟩ :=
      aux_exists_maximal hBF hψ hξc ha hb hbpos hE (ν N) Y₀ hY₀m hY₀U
    exact ⟨τ, Y, hsol, hYU⟩
  · have hN0 : N ≠ 0 := by omega
    exact hCE 1 zero_le_one ψ ξc a b hψ hξc ha hb hbpos hb1 M₀ hM₀0 Q ℱ N W' hBF hN0 (ν N) hν
      hν1 Y₀ hY₀m hY₀U hH₀ τ Y hsol hYU hmax

end TerminalFieldCoulomb.Hierarchy
