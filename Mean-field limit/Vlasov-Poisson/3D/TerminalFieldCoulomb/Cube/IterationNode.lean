import Mathlib
import TerminalFieldCoulomb.Cube.VolterraNode
import TerminalFieldCoulomb.Cube.IterationSupField
import TerminalFieldCoulomb.Cube.IterationFailure
import TerminalFieldCoulomb.Hierarchy.AuxModification
import TerminalFieldCoulomb.Recovery.ClipTransfer

/-!
# The `cube_iteration` (the corresponding source passage)

Source (the corresponding source passage): "Since `L = o(J)`, `p a² = o(r)`.  Iteration of the positive scalar integral
inequality (the `n`th convolution integral is `t^{2n}/(2n)!`) gives
`sup_{t ≤ T} ‖D_t‖_p ≤ C_T r exp(6J/p + C_T √p)`."  (the corresponding source passage): the actual unclipped argument
satisfies `‖(K*ψ_a)*μ_s^x - E‖_∞ / b → 0` under `cube:condition` with the threshold
`C_T' = 16(8 + C_v)`, and "the error probability is `O_T(N⁻⁸)`".

* `cube_iteration_sup`: the sup bound `‖D_t‖_p ≤ C_d r exp(6J/p + C_v √p)` for all `t ∈ [0,T]`
  at `p = pC N`, outside an event of probability `≤ 3/N⁸`, eventually along `𝓕`.  It applies
  `cube_volterra` (black box), then `volterra_sup_bound_cube` pathwise with
  `u s = ‖D_s‖_p`, `Nm3 = N⁻³`, `Nm10 = K₂ N⁻¹⁰`, and `cube_failure_terms_le` for the three
  exponential tails.  `C_d = 2K₁ + 1`, `C_v = √K T` are fixed before `ν`, `𝓕` and `N`.
* `cube_iteration`: the same constants, together with the no-clip conclusion: under
  `cube:condition` with threshold `16(8 + C_v)`, eventually along `𝓕`,
  `P{¬ (T < τ ∧ NoClipOn … T)} ≤ 3/N⁸` (via `cube_arg_over_b`).
* `cube_iteration_noClip_of_profile`: the no-clip output in the shape of the hypothesis `hnc` of
  `cube_original_transfer` along `remainingIndices ν`, **except that the clip profile `ξ` is
  fixed before `L₁`** (the constants of `cube_volterra` are chosen after `ξ`; A133 D1), with
  `W' ≈ W` and a.e. collision-freeness;
* `cube_iteration_hnc`: exactly the revised `hnc` of `cube_original_transfer`
  (`ξ₀ = fun s => smoothTransition ((4 - s)/3)`, one `W`, collision-freeness for every `ω`).

Data as in `cube_volterra`: `a = aC`, `b = bC`, `ν = ν N`, `R = RParam`, `ψ = selfConv φ`,
`E = clampField 1 f T`, `J = Jc N`, `r = rC`, `p = pC N`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential
  TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Recovery

universe u

/-- Cutting the lifetime to `0` off the (a.s.) collision-free paths: the solution property, the
a.s. value `τ = ⊤` and the a.s. agreement are kept, and collision-freeness holds for every `ω`. -/
theorem exists_noColl_tau_cut {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {b : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N}
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N} (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) :
    ∃ τ' : Ω → WithTop ℝ, HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ' Y ∧
      (∀ᵐ ω ∂P, τ' ω = ⊤) ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y t ω ∈ noColl N) ∧
      ∀ᵐ ω ∂P, τ' ω = τ ω := by
  classical
  set G : Ω → Prop := fun ω => ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N
  have hlt : ∀ ω (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < (if G ω then τ ω else ((0 : ℝ) : WithTop ℝ)) →
      G ω ∧ (t : WithTop ℝ) < τ ω := fun ω t ht h => by
    by_cases hG : G ω
    · simp only [hG, ↓reduceIte] at h; exact ⟨hG, h⟩
    · simp only [hG, ↓reduceIte, WithTop.coe_lt_coe] at h; linarith
  refine ⟨fun ω => if G ω then τ ω else ((0 : ℝ) : WithTop ℝ),
    ⟨hY.adapted, hY.init, fun ω t ht h => hY.cont ω t ht (hlt ω t ht h).2, ?_⟩, ?_,
    fun ω t ht h => (hlt ω t ht h).1 t ht (hlt ω t ht h).2, ?_⟩
  · filter_upwards [hY.eq] with ω hω t ht h
    exact hω t ht (hlt ω t ht h).2
  · filter_upwards [hτ, hYU] with ω h1 h2
    show (if G ω then τ ω else _) = ⊤
    rw [ite_eq_left_iff.2 (fun h => absurd h2 h), h1]
  · filter_upwards [hYU] with ω h2
    show (if G ω then τ ω else _) = τ ω
    exact ite_eq_left_iff.2 (fun h => absurd h2 h)

/-- **`cube_iteration`, the sup bound** (the corresponding source passage): with `C_d, C_v ≥ 0` fixed before `ν`, `𝓕`
and `N`, eventually along `𝓕`, outside an event of probability at most `3/N⁸`,
`‖D_t‖_p ≤ C_d r exp(6J/p + C_v √p)` for every `t ∈ [0,T]` (`p = pC N`). -/
theorem cube_iteration_sup {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx → ∀ {T : ℝ}, 0 < T →
    ∃ Cd Cv : ℝ, 0 ≤ Cd ∧ 0 ≤ Cv ∧
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
      (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
      (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ᶠ N in 𝓕,
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ},
        HRS.IsBrownianFiltration P ℱ W →
      ∀ {Y₀ : Ω → PS N}, (∀ s : ℝ, Measurable[ℱ s] Y₀) →
      ∀ {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N},
        HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift (selfConv φ) ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y →
        (∀ᵐ ω ∂P, τ ω = ⊤) →
        (∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N) →
      ∀ {χ η : ℝ → ℝ} {pm : ℝ}, IsExcessCut η Lx → ContDiff ℝ 2 η →
        IsAcceptCut χ → ContDiff ℝ 2 χ →
        P.map Y₀ = volume.withDensity (fun y =>
          ENNReal.ofReal (preparedDensityPS (N := N) χ η (RParam N (ν N)) pm f₀ y)) →
      P {ω | ¬ ∀ t ∈ Icc (0 : ℝ) T,
          eLpNorm (cubeSignedD φ (aC N (ν N)) N (Y t ω).1 (spatialDensity f t))
              (ENNReal.ofReal (pC N)) volume ≤
            ENNReal.ofReal (Cd * rC N (ν N) *
              Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N)))} ≤
        ENNReal.ofReal (3 / (N : ℝ) ^ 8) := by
  obtain ⟨L₀, hL₀⟩ := cube_volterra.{u} hf₀ hf hfs hφ hφs hξ
  refine ⟨L₀, fun Lx hLx T hT => ?_⟩
  obtain ⟨K₁, K, K₂, hK₁, hK, hK₂, cT, CP, cp, CM, hcT, hcp, hV⟩ := hL₀ Lx hLx hT
  refine ⟨2 * K₁ + 1, Real.sqrt K * T, by positivity, by positivity, ?_⟩
  intro ν 𝓕 hpos h𝓕 hL hcond
  obtain ⟨C, hC0, hVN⟩ := hV hpos h𝓕 hL hcond
  filter_upwards [hVN, volterra_sup_bound_cube hpos h𝓕 hL hcond hK₁ hK hT.le zero_le_one hK₂,
    cube_failure_terms_le hpos h𝓕 hL hcond hcT hcp (le_max_right CP 0) (le_max_right CM 0) hC0,
    mesh_scalars_eventually hpos h𝓕 hL hcond zero_le_one] with N hVN hsupN hfail hsc
  obtain ⟨hN1, ha, -, -, -, -, hr0, -⟩ := hsc
  obtain ⟨h6, hsupN⟩ := hsupN
  intro Ω mΩ P _ ℱ W hW Y₀ hY₀ τ Y hY hτ hYU χ η pm hη hη2 hχ hχ2 hlaw
  have hbad := hVN P ℱ hW hY₀ hY hτ hYU hη hη2 hχ hχ2 hlaw
  refine (measure_mono_ae ?_).trans (hbad.trans ?_)
  · filter_upwards [hτ] with ω hτω hnot hVω
    apply hnot
    -- the pathwise sup bound
    have hcont : ContinuousOn (fun s => Y s ω) (Icc 0 T) :=
      hY.cont ω T hT.le (by rw [hτω]; exact WithTop.coe_lt_top T)
    have hp2 : (2 : ℝ) ≤ pC N := by linarith
    set a := aC N (ν N) with ha_def
    set p := pC N with hp_def
    obtain ⟨M, hM⟩ := exists_uniform_bound_eLpNorm_cubeSignedD hf hfs hφ ha T
      (X := fun s => (Y s ω).1) (continuous_fst.comp_continuousOn hcont) hp2
    set u : ℝ → ℝ := fun s => (eLpNorm (cubeSignedD φ a N (Y s ω).1 (spatialDensity f s))
      (ENNReal.ofReal p) volume).toReal with hu_def
    -- measurability of `u` on `[0,T]`, through the clamped path
    have hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)) := by
      set Yc : ℝ → PS N := fun s => Y (projIcc 0 T hT.le s) ω with hYcdef
      have hYc : Continuous Yc :=
        hcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s => (projIcc 0 T hT.le s).2
      have hYeq : ∀ s ∈ Icc 0 T, Yc s = Y s ω := fun s hs => by
        simp only [hYcdef, projIcc_of_mem hT.le hs]
      have hm := aemeasurable_eLpNorm_cubeSignedD hf hfs hφ ha (X := fun s => (Yc s).1)
        (continuous_fst.comp hYc).measurable (by linarith : (0 : ℝ) < p)
      refine ((hm.mono_measure (Measure.restrict_mono (fun s hs => mem_Ici.2 hs.1)
        le_rfl)).ennreal_toReal.aestronglyMeasurable).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_
      simp only [hu_def, hYeq s hs]
    have hu0 : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ u s := fun s _ => ENNReal.toReal_nonneg
    have huM : ∀ s ∈ Icc (0 : ℝ) T, u s ≤ max M 0 := fun s hs =>
      ENNReal.toReal_le_of_le_ofReal (le_max_right M 0)
        ((hM s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    have hineq : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ K₁ * (rC N (ν N) * Real.exp (6 * Jc N / p) +
        ((N : ℝ) ^ 3)⁻¹ + p * a ^ 2) + K₂ * ((N : ℝ) ^ 10)⁻¹ +
        K * p * ∫ s in (0 : ℝ)..t, (t - s) * u s := fun t ht => by
      have hI : 0 ≤ ∫ s in (0 : ℝ)..t, (t - s) * u s :=
        intervalIntegral.integral_nonneg ht.1 fun s hs =>
          mul_nonneg (by linarith [hs.2]) ENNReal.toReal_nonneg
      have hp0 : 0 ≤ p := by linarith
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hVω p h6 t ht)
    have hbound := hsupN u ((N : ℝ) ^ 3)⁻¹ (K₂ * ((N : ℝ) ^ 10)⁻¹) (max M 0) (by positivity)
      (by positivity) (by rw [one_mul]) le_rfl hmeas hu0 huM hineq
    intro t ht
    have hfin : eLpNorm (cubeSignedD φ a N (Y t ω).1 (spatialDensity f t)) (ENNReal.ofReal p)
        volume ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM t ht)
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ((hbound t ht).trans (le_of_eq ?_))
    congr 2
    ring
  · -- the three exponential tails
    obtain ⟨h1, h2, h3⟩ := hfail
    have hN8 : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 8 := by positivity
    have h2' : CP * (N : ℝ) ^ 110 * Real.exp (-(cp * N * aC N (ν N) ^ 3)) ≤
        1 / (N : ℝ) ^ 8 := by
      refine le_trans ?_ h2
      rw [mul_assoc cp]
      gcongr
      exact le_max_left _ _
    have h3' : C * (81 * (CM * (N : ℝ) ^ 20) * (N : ℝ) ^ 36) *
        Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N)) ≤ 1 / (N : ℝ) ^ 8 := by
      refine le_trans ?_ (h3 (max CM 0 * (N : ℝ) ^ 20) (by positivity) le_rfl)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (Real.exp_pos _).le
      gcongr
      exact le_max_left _ _
    calc _ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 8) + ENNReal.ofReal (1 / (N : ℝ) ^ 8) +
          ENNReal.ofReal (1 / (N : ℝ) ^ 8) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2'))
            (ENNReal.ofReal_le_ofReal h3')
      _ = ENNReal.ofReal (3 / (N : ℝ) ^ 8) := by
          rw [← ENNReal.ofReal_add hN8 hN8, ← ENNReal.ofReal_add (add_nonneg hN8 hN8) hN8]
          congr 1; ring

/-- **`cube_iteration`** (the corresponding source passage): constants `C_d, C_v ≥ 0` fixed before `ν`, `𝓕` and `N`
such that (1) the sup bound of `cube_iteration_sup` holds outside probability `3/N⁸`, and (2) under
`cube:condition` with the source threshold `16(8 + C_v)`, eventually along `𝓕`, the clip is
inactive on `[0,T]` at every label of the actual sample (`NoClipOn`), with `T < τ`, outside
probability `3/N⁸`. -/
theorem cube_iteration {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx → ∀ {T : ℝ}, 0 < T →
    ∃ Cd Cv : ℝ, 0 ≤ Cd ∧ 0 ≤ Cv ∧
    (∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
      (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
      (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ᶠ N in 𝓕,
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ},
        HRS.IsBrownianFiltration P ℱ W →
      ∀ {Y₀ : Ω → PS N}, (∀ s : ℝ, Measurable[ℱ s] Y₀) →
      ∀ {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N},
        HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift (selfConv φ) ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y →
        (∀ᵐ ω ∂P, τ ω = ⊤) →
        (∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N) →
      ∀ {χ η : ℝ → ℝ} {pm : ℝ}, IsExcessCut η Lx → ContDiff ℝ 2 η →
        IsAcceptCut χ → ContDiff ℝ 2 χ →
        P.map Y₀ = volume.withDensity (fun y =>
          ENNReal.ofReal (preparedDensityPS (N := N) χ η (RParam N (ν N)) pm f₀ y)) →
      P {ω | ¬ ∀ t ∈ Icc (0 : ℝ) T,
          eLpNorm (cubeSignedD φ (aC N (ν N)) N (Y t ω).1 (spatialDensity f t))
              (ENNReal.ofReal (pC N)) volume ≤
            ENNReal.ofReal (Cd * rC N (ν N) *
              Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N)))} ≤
        ENNReal.ofReal (3 / (N : ℝ) ^ 8)) ∧
    (∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
      (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
      (∃ c, 16 * (8 + Cv) < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ᶠ N in 𝓕,
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ},
        HRS.IsBrownianFiltration P ℱ W →
      ∀ {Y₀ : Ω → PS N}, (∀ s : ℝ, Measurable[ℱ s] Y₀) →
      ∀ {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N},
        HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift (selfConv φ) ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y →
        (∀ᵐ ω ∂P, τ ω = ⊤) →
        (∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N) →
      ∀ {χ η : ℝ → ℝ} {pm : ℝ}, IsExcessCut η Lx → ContDiff ℝ 2 η →
        IsAcceptCut χ → ContDiff ℝ 2 χ →
        P.map Y₀ = volume.withDensity (fun y =>
          ENNReal.ofReal (preparedDensityPS (N := N) χ η (RParam N (ν N)) pm f₀ y)) →
      P {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn (selfConv φ) (aC N (ν N))
          (fun _ => bC N (ν N)) (clampField 1 f T) N (fun s => Y s ω) T)} ≤
        ENNReal.ofReal (3 / (N : ℝ) ^ 8)) := by
  obtain ⟨L₀, hL₀⟩ := cube_iteration_sup.{u} hf₀ hf hfs hφ hφs hξ
  refine ⟨L₀, fun Lx hLx T hT => ?_⟩
  obtain ⟨Cd, Cv, hCd, hCv, hsup⟩ := hL₀ Lx hLx hT
  refine ⟨Cd, Cv, hCd, hCv, hsup, ?_⟩
  intro ν 𝓕 hpos h𝓕 hL hcond
  have hcond0 : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ) := by
    obtain ⟨c, hc, hcL⟩ := hcond
    exact ⟨c, by linarith, hcL⟩
  obtain ⟨C₁, C₂, -, -, hargev, htend⟩ := cube_arg_over_b hφ hφs hf hfs T hpos h𝓕 hL hCd hCv hcond
  filter_upwards [hsup hpos h𝓕 hL hcond0, hargev, htend.eventually (gt_mem_nhds one_pos),
    mesh_scalars_eventually hpos h𝓕 hL hcond0 zero_le_one] with N hsupN hargN hsmN hsc
  obtain ⟨-, -, -, hb, -⟩ := hsc
  intro Ω mΩ P _ ℱ W hW Y₀ hY₀ τ Y hY hτ hYU χ η pm hη hη2 hχ hχ2 hlaw
  refine (measure_mono_ae ?_).trans (hsupN P ℱ hW hY₀ hY hτ hYU hη hη2 hχ hχ2 hlaw)
  filter_upwards [hτ] with ω hτω hnot hsupω
  apply hnot
  refine ⟨by rw [hτω]; exact WithTop.coe_lt_top T, fun s hs i => ?_⟩
  have h := hargN s hs (Y s ω).1 (hsupω s hs) ((Y s ω).1 i)
  show ‖_‖ ≤ bC N (ν N)
  rw [clampField_of_mem hs, one_smul]
  have h1 := h.trans hsmN.le
  rwa [div_le_iff₀ hb, one_mul] at h1

/-- **The no-clip output of `cube_iteration` in the shape of `hnc`** (`cube_original_transfer`,
the corresponding source passage), with the clip profile `ξ` fixed **before** `L₁` (A133 D1: the constants of
`cube_volterra`/`cube_operator` are chosen after `ξ`).  Along `remainingIndices ν`, with
`C_T' = 16(8 + C_v)` and `c_G = 3` chosen before `ν`. -/
theorem cube_iteration_noClip_of_profile {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ Metric.closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ}
    (hξ : IsClipProfile ξ) {T : ℝ} (hT : 0 < T) :
    ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∃ CTp : ℝ, 0 ≤ CTp ∧ ∃ cG : ℝ, 0 ≤ cG ∧
      ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, CTp < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
      ∀ᶠ N : ℕ in remainingIndices ν,
        ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
          (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
          {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
          (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
          {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
          {Y : ℝ → Ω → PS N}
          (_hY : HRS.IsAdditiveSDESolution P ℱ W
            (auxDrift (selfConv φ) ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
            (noiseVec N (ν N)) Y₀ τ Y)
          (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
          (_hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
          (_hlaw : P.map Y₀ = volume.withDensity fun y =>
            ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
          P {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn (selfConv φ) (aC N (ν N))
            (fun _ => bC N (ν N)) (clampField 1 f T) N (fun s => Y s ω) T)} ≤
            ENNReal.ofReal (cG / (N : ℝ) ^ 8) := by
  obtain ⟨L₀, hL₀⟩ := cube_iteration.{0} hf₀ hf hfs hφ hφs hξ
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨Cd, Cv, -, hCv, -, hnc⟩ := hL₀ L hL hT
  refine ⟨16 * (8 + Cv), by positivity, 3, by norm_num, fun ν hpos _ hwin => ?_⟩
  filter_upwards [hnc hpos (remainingIndices_le ν) (remainingIndices_eventually ν) hwin]
    with N hN
  intro Ω mΩ P _ ℱ W W' hW' hae η χ p hη hη2 hχ hχ2 _ Y₀ hY₀ τ Y hY hτ hYU hlaw
  have hYW' := isAdditiveSDESolution_of_ae_eq_noise hae hY
  obtain ⟨τ', hY', hτ', hYU', hττ⟩ := exists_noColl_tau_cut hYW' hτ hYU
  refine (measure_mono_ae ?_).trans (hN P ℱ hW' hY₀ hY' hτ' hYU' hη hη2 hχ hχ2 hlaw)
  filter_upwards [hττ] with ω h hω
  simpa only [mem_ofPred_eq, h] using hω

/-- **`cube_iteration`, exactly in the revised shape of `hnc`** (`cube_original_transfer`, A133
D1 fix): the clip profile is `ξ₀ = fun s => smoothTransition ((4 - s)/3)`, one Brownian
filtration `W`, and collision-freeness for every `ω`.  Specialization of
`cube_iteration_noClip_of_profile` (`W' = W`). -/
theorem cube_iteration_hnc {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ Metric.closedBall (0 : Space) (1 / 2)) {T : ℝ} (hT : 0 < T) :
    ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∃ CTp : ℝ, 0 ≤ CTp ∧ ∃ cG : ℝ, 0 ≤ cG ∧
      ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, CTp < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
      ∀ᶠ N : ℕ in remainingIndices ν,
        ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ mΩ) {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
          (_hW : HRS.IsBrownianFiltration P ℱ W)
          {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
          (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
          {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
          {Y : ℝ → Ω → PS N}
          (_hY : HRS.IsAdditiveSDESolution P ℱ W
            (auxDrift (selfConv φ) (fun s => Real.smoothTransition ((4 - s) / 3)) (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
            (noiseVec N (ν N)) Y₀ τ Y)
          (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
          (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
          (_hlaw : P.map Y₀ = volume.withDensity fun y =>
            ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
          P {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn (selfConv φ) (aC N (ν N))
            (fun _ => bC N (ν N)) (clampField 1 f T) N (fun s => Y s ω) T)} ≤
            ENNReal.ofReal (cG / (N : ℝ) ^ 8) := by
  obtain ⟨L₁, hL₁⟩ := cube_iteration_noClip_of_profile hf₀ hf hfs hφ hφs
    isClipProfile_smoothTransition hT
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨CTp, hCTp, cG, hcG, h⟩ := hL₁ L hL
  refine ⟨CTp, hCTp, cG, hcG, fun ν hpos hν0 hwin => ?_⟩
  filter_upwards [h ν hpos hν0 hwin] with N hN
  intro Ω mΩ P _ ℱ W hW η χ p hη hη2 hχ hχ2 hp Y₀ hY₀ τ Y hY hτ hYU hlaw
  exact hN P ℱ hW (ae_of_all _ fun _ _ => rfl) hη hη2 hχ hχ2 hp hY₀ hY hτ
    (ae_of_all _ hYU) hlaw

end TerminalFieldCoulomb.Cube
