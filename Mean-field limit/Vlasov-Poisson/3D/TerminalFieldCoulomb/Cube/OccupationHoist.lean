import Mathlib
import TerminalFieldCoulomb.Cube.OccupationCube
import TerminalFieldCoulomb.Cube.OccupationST

/-!
# `cube_occupation` along the cube parameters, with the constants hoisted before `ν` and `𝓕`

Advisory A96: `occupation_ss_cube` places `∃ Bs` after `ν` and `𝓕`.  The proof gives more: `C₀`, `L₀`,
`Bs` (and `K`) come from `occupation_ss` / `occupation_st` before any parameter sequence is chosen, so
they are independent of `ν`, `𝓕`.

* `occ_cube_bridge`: the transfer from the `atTop`-shaped premises of `occupation_ss`/`occupation_st`
  to the `𝓕`-eventual `cube_parameters` bundle (the argument of `occupation_ss_cube`), for an arbitrary
  conclusion predicate `Φ N q ν a R`.
* `occupation_ss_cube_hoist`: `occupation_ss_cube` with `∃ C0 L₀ Bs` before `ν`, `𝓕`.
* `occupation_st_cube`: the `s ≤ t` version (`occupation_st`) along the cube parameters, likewise.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u v

/-- Transfer from the `atTop` premises of `occupation_ss`/`occupation_st` to the cube parameters
along `𝓕 ≤ atTop` (the argument of `occupation_ss_cube`), for any conclusion `Φ`. -/
theorem occ_cube_bridge {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    (Φ : ℕ → ℝ → ℝ → ℝ → ℝ → Prop)
    (H : ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      (∀ᶠ N in atTop, a N ^ (-3 / q N) ≤ Real.exp 2) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N → Φ N (q N) (ν N) (a N) (Rs N)) :
    ∀ᶠ N in 𝓕, 1 ≤ N →
      Φ N (qC N : ℝ) (ν N) (aC N (ν N)) (RParam N (ν N)) := by
  obtain ⟨c, hc, hcN⟩ := hcond
  have hev := cube_parameters_eventually hpos h𝓕 hL ⟨c, hc, hcN⟩
  have hev1 : ∀ᶠ N in 𝓕, 1 ≤ N := Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)
  obtain ⟨S, hS𝓕, hSP⟩ := Filter.eventually_iff_exists_mem.1 (hev.and hev1)
  set h : ℕ → ℝ := fun N => Real.exp 4 * 3 ^ 16 *
    (Jc N * Real.exp (-((17 / 50 * c) * Jc N ^ (1 / 3 : ℝ)))) with hh
  have hJ0 : ∀ N : ℕ, 0 ≤ Jc N := fun N => Real.log_natCast_nonneg N
  have hh0 : ∀ N, 0 ≤ h N := fun N => by
    have := hJ0 N
    simp only [hh]; positivity
  have hhtend : Tendsto h atTop (𝓝 0) := by
    have := (occ_tendsto_majorant (κ := 17 / 50 * c) (by positivity)).const_mul
      (Real.exp 4 * 3 ^ 16)
    rw [mul_zero] at this
    exact this
  have hSb : ∀ N ∈ S, 4 ≤ (qC N : ℝ) ∧ 0 < ν N ∧ ν N ≤ 1 ∧ 0 < aC N (ν N) ∧
      1 ≤ RParam N (ν N) ∧ aC N (ν N) ^ (-3 / (qC N : ℝ)) ≤ Real.exp 2 := by
    intro N hN
    obtain ⟨⟨hL0, -, ha0, -, -, hν1, hq4, -, haq, -, -, -, -, -, -, hR, -⟩, hN1⟩ := hSP N hN
    refine ⟨hq4, hpos N hN1, hν1, ha0, ?_, haq⟩
    rw [hR]; exact Real.one_le_exp (by positivity)
  have hg : ∀ᶠ N in atTop, N ∈ S → (qC N : ℝ) * Comparison.kappa (aC N (ν N)) (qC N : ℝ) ^ 2 *
      (1 + 2 * RParam N (ν N)) ^ 16 / ν N ≤ h N := by
    filter_upwards [hcN] with N hcN' hN
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg1, -⟩, -⟩ := hSP N hN
    have hy : 0 < Jc N ^ (1 / 3 : ℝ) := by
      by_contra hneg
      have h0 : Jc N ^ (1 / 3 : ℝ) = 0 :=
        le_antisymm (not_lt.1 hneg) (Real.rpow_nonneg (hJ0 N) _)
      rw [h0, div_zero] at hcN'
      linarith
    have hLc : c * Jc N ^ (1 / 3 : ℝ) ≤ Lc N (ν N) := by
      rw [lt_div_iff₀ hy] at hcN'; exact hcN'.le
    refine hg1.trans ?_
    simp only [hh]
    have e : Real.exp (-(17 / 50 * Lc N (ν N))) ≤
        Real.exp (-((17 / 50 * c) * Jc N ^ (1 / 3 : ℝ))) :=
      Real.exp_le_exp.2 (by nlinarith [hLc])
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (hJ0 N)) (by positivity)
  obtain ⟨q', ν', a', Rs', heq, h4, hν, haq', htend⟩ := occ_exists_modified
    (fun N => (qC N : ℝ)) ν (fun N => aC N (ν N)) (fun N => RParam N (ν N)) S hhtend hh0 hSb hg
  obtain ⟨N0, hN0⟩ := H q' ν' a' Rs' (Eventually.of_forall h4) (Eventually.of_forall hν) htend
    (Eventually.of_forall haq')
  filter_upwards [hS𝓕, Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop N0)] with N hNS hNge
  intro hN1
  obtain ⟨hq_e, hν_e, ha_e, hR_e⟩ := heq N hNS
  have hO2 := hN0 N hNge hN1
  rw [hq_e, hν_e, ha_e, hR_e] at hO2
  exact hO2

/-- **`cube_occupation` at `s = t` along the cube parameters, constants hoisted** (the corresponding source passage--the corresponding source passage). `∃ C0 L₀ Bs` precede `ν` and `𝓕`. -/
theorem occupation_ss_cube_hoist {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) {θ : Space → ℝ} (hθ : IsRadialMollifier θ) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ (∀ y, θ y ≤ C0) ∧
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs : ℝ, 0 < Bs ∧
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (_hpos : ∀ N, 1 ≤ N → 0 < ν N) (_h𝓕 : 𝓕 ≤ atTop)
      (_hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
      (_hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)),
    ∀ᶠ N in 𝓕, 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < aC N (ν N))
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ RParam N (ν N)) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (aC N (ν N)) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, ((qC N : ℝ)) * b s ^ 2 ≤ ν N) →
      ∀ s ∈ Icc 0 t, ∀ x : Space,
        P {ω | occC1 C0 Bs < (1 / (N : ℝ)) * ∑ i : Fin N, mollScale θ (aC N (ν N)) (x - (Y s ω).1 i)} ≤
          ENNReal.ofReal (2 * Real.exp (16 * RParam N (ν N) - N * (aC N (ν N)) ^ 3)) := by
  obtain ⟨C0, hC0, hθC, L₀, hL₀⟩ := occupation_ss.{u} hf₀ hφ hθ
  refine ⟨C0, hC0, hθC, L₀, fun L hLL T hT ME BE hBE => ?_⟩
  obtain ⟨Bs, hBs, hO⟩ := hL₀ L hLL hT ME BE hBE
  refine ⟨Bs, hBs, fun {ν} {𝓕} hpos h𝓕 hL hcond => ?_⟩
  refine occ_cube_bridge hpos h𝓕 hL hcond
    (fun N q ν' a R =>
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a) b E N)
          (noiseVec N (ν')) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (R) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, (q) * b s ^ 2 ≤ ν') →
      ∀ s ∈ Icc 0 t, ∀ x : Space,
        P {ω | occC1 C0 Bs < (1 / (N : ℝ)) * ∑ i : Fin N, mollScale θ (a) (x - (Y s ω).1 i)} ≤
          ENNReal.ofReal (2 * Real.exp (16 * R - N * (a) ^ 3)))
    (fun q ν' a Rs hq hν h1 haq => ?_)
  obtain ⟨N0, hN0⟩ := hO q ν' a Rs hq hν h1 haq
  exact ⟨N0, hN0⟩

/-- **`cube_occupation` for `s ≤ t` along the cube parameters** (the corresponding source passage--the corresponding source passage); `∃ C0 L₀ Bs K` precede `ν` and `𝓕`. `A_{s,t}(x) = (1/N) Σ_i P_{s,t}[θ_a(x-·)](Z_i(s))` with `P_{s,t}` the prescribed transition of `E` with diffusion `ν N`. -/
theorem occupation_st_cube {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) {θ : Space → ℝ} (hθ : IsRadialMollifier θ) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ (∀ y, θ y ≤ C0) ∧
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs K : ℝ, 0 < Bs ∧ 0 ≤ K ∧
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (_hpos : ∀ N, 1 ≤ N → 0 < ν N) (_h𝓕 : 𝓕 ≤ atTop)
      (_hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
      (_hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)),
    ∀ᶠ N in 𝓕, 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < aC N (ν N))
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ RParam N (ν N)) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (aC N (ν N)) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, ((qC N : ℝ)) * b s ^ 2 ≤ ν N) →
      ∀ s ∈ Icc 0 t, ∀ x : Space,
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (B' : ℝ≥0 → Ω' → Space), IsBrownian3 P' B' →
        P {ω | occC1G C0 Bs K < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P' B' (ν N) E s t θ (aC N (ν N)) x ((Y s ω).1 i, (Y s ω).2 i)} ≤
          ENNReal.ofReal (2 * Real.exp (16 * RParam N (ν N) - N * (aC N (ν N)) ^ 3)) := by
  obtain ⟨C0, hC0, hθC, L₀, hL₀⟩ := occupation_st.{u, v} hf₀ hφ hθ
  refine ⟨C0, hC0, hθC, L₀, fun L hLL T hT ME BE hBE => ?_⟩
  obtain ⟨Bs, K, hBs, hK0, hO⟩ := hL₀ L hLL hT ME BE hBE
  refine ⟨Bs, K, hBs, hK0, fun {ν} {𝓕} hpos h𝓕 hL hcond => ?_⟩
  refine occ_cube_bridge hpos h𝓕 hL hcond
    (fun N q ν' a R =>
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a) b E N)
          (noiseVec N (ν')) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (R) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, (q) * b s ^ 2 ≤ ν') →
      ∀ s ∈ Icc 0 t, ∀ x : Space,
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (B' : ℝ≥0 → Ω' → Space), IsBrownian3 P' B' →
        P {ω | occC1G C0 Bs K < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P' B' (ν') E s t θ (a) x ((Y s ω).1 i, (Y s ω).2 i)} ≤
          ENNReal.ofReal (2 * Real.exp (16 * R - N * (a) ^ 3)))
    (fun q ν' a Rs hq hν h1 haq => ?_)
  obtain ⟨N0, hN0⟩ := hO q ν' a Rs hq hν h1 haq
  exact ⟨N0, hN0⟩

end TerminalFieldCoulomb.Cube
