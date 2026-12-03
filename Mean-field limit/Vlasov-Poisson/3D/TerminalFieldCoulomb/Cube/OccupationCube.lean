import Mathlib
import TerminalFieldCoulomb.Cube.OccupationBridge
import TerminalFieldCoulomb.Cube.Parameters

/-!
# `cube_occupation` at `s = t` along the cube parameters (supporting estimate `cube_occupation`, the corresponding source passage--the corresponding source passage)

`occupation_ss_cube` is `occupation_ss` for the Section-4 parameters `a = aC N (ν N)`, `q = qC N`,
`R = RParam N (ν N)` along `𝓕 ≤ atTop` with the registered `cube_parameters` premises
(`hpos`, `h𝓕`, `hL`, `hcond`) verbatim.  The `atTop` premises of `occupation_ss` are obtained from the
`𝓕`-eventual `cube_parameters_eventually` by `occ_exists_modified`: the smallness
`(q/ν)κ²(1+2R)^16 ≤ e⁴3^16 J e^{-17L/50}` holds on a set `S ∈ 𝓕`, and `L ≥ c J^{1/3}` eventually at
`atTop` (`hcond`) gives the explicit `atTop`-null majorant `e⁴3^16 J e^{-(17c/50)J^{1/3}}`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- The `atTop`-null majorant `J e^{-κ J^{1/3}}` along `J = log N`. -/
theorem occ_tendsto_majorant {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun N : ℕ => Jc N * Real.exp (-(κ * Jc N ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
  have hJ : Tendsto Jc atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun N => Jc N ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hJ
  have h1 : Tendsto (fun x : ℝ => x ^ (3 : ℝ) * Real.exp (-κ * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 κ hκ
  refine (h1.comp hy).congr' ?_
  filter_upwards [hJ.eventually_ge_atTop 0] with N hN
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hN]
  norm_num

/-- **`cube_occupation` at `s = t` along the cube parameters** (the corresponding source passage--the corresponding source passage). -/
theorem occupation_ss_cube {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) {θ : Space → ℝ} (hθ : IsRadialMollifier θ) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ (∀ y, θ y ≤ C0) ∧
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs : ℝ, 0 < Bs ∧ ∀ᶠ N in 𝓕, 1 ≤ N →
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
      (∀ s ∈ Icc 0 t, (qC N : ℝ) * b s ^ 2 ≤ ν N) →
      ∀ s ∈ Icc 0 t, ∀ x : Space,
        P {ω | occC1 C0 Bs < (1 / (N : ℝ)) * ∑ i : Fin N, mollScale θ (aC N (ν N)) (x - (Y s ω).1 i)} ≤
          ENNReal.ofReal (2 * Real.exp (16 * RParam N (ν N) - N * aC N (ν N) ^ 3)) := by
  obtain ⟨C0, hC0, hθC, L₀, hL₀⟩ := occupation_ss.{u} hf₀ hφ hθ
  refine ⟨C0, hC0, hθC, L₀, fun L hLL T hT ME BE hBE => ?_⟩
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
  obtain ⟨Bs, hBs, hO⟩ := hL₀ L hLL hT ME BE hBE
  refine ⟨Bs, hBs, ?_⟩
  obtain ⟨N0, hN0⟩ := hO q' ν' a' Rs' (Eventually.of_forall h4) (Eventually.of_forall hν) htend
    (Eventually.of_forall haq')
  filter_upwards [hS𝓕, Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop N0)] with N hNS hNge
  intro hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ ha hb hbpos DE hE hEM BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp
    Y₀ hY₀ τ Y hY hτ hYU hlaw t ht htT hqb s hs x
  obtain ⟨hq_e, hν_e, ha_e, hR_e⟩ := heq N hNS
  have hO2 := hN0 N hNge hN1 (Ω := Ω) (mΩ := mΩ)
  rw [hq_e, hν_e, ha_e, hR_e] at hO2
  exact hO2 P ℱ hW' hae hψ hξ ha hb hbpos hE hEM hBE₁ hη hη2 hχ hχ2 hR hp hY₀ hY hτ hYU hlaw ht htT
    hqb s hs x

end TerminalFieldCoulomb.Cube
