import Mathlib
import TerminalFieldCoulomb.Hierarchy.PairImpulseExact
import TerminalFieldCoulomb.Cube.OccupationHolder

/-!
# Occupation bound, `k`-particle form (supporting estimate `cube_occupation`, the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage--the corresponding source passage): "The ordinary marginal bound with `w = 1` gives a constant `C` such that for
every nonnegative `G` and `k` distinct labels,
`E ∏_{i≤k} G(Z_i(s)) ≤ 2 e^{16R} [C ‖G‖_{L^{q'}(σ)}]^k`."

`occupation_kparticle` is this statement for the exact auxiliary system, in the quantifier shape of
`hier_zeta_limit_ordinary` (constants `Bs` before the parameter sequences, `N₀` after them).  The proof:
the ordinary bound gives a density `H` of the labelled law with `‖P_k H‖_q ≤ 2 Bs^k ordWeight(R,k)`;
zero diagonal mass lets the exact `g_L` (junk value at `0`) be replaced by its nonnegative clip;
`occ_holder_density` is Hölder with the `k`-particle weight; `ordWeight R k ≤ e^{16R}`.
`G` is `ℝ≥0∞`-valued and measurable on `Phase1`; `occNorm` is `‖G‖_{L^{q'}(σ)}` with `q' = q/(q-1)`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- `lintegral` form of an `L^q` bound given in real-integral form. -/
theorem occ_lintegral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {q M : ℝ} (hq : 0 < q) (hint : Integrable (fun x => ‖f x‖ ^ q) μ)
    (hbd : (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) ≤ M) :
    (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal M := by
  have e : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [e, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbd

/-- **`k`-particle occupation bound** (the corresponding source passage--the corresponding source passage) for the exact auxiliary system. -/
theorem occupation_kparticle {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs : ℝ, 0 < Bs ∧
    ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a N) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
      ∀ k, 1 ≤ k → k ≤ N → ∀ ι : Fin k ↪ Fin N, ∀ s ∈ Icc 0 t,
      ∀ G : Phase1 → ℝ≥0∞, Measurable G →
        ∫⁻ ω, ∏ i : Fin k, G ((Y s ω).1 (ι i), (Y s ω).2 (ι i)) ∂P ≤
          ENNReal.ofReal (2 * Real.exp (16 * Rs N)) *
            (ENNReal.ofReal Bs * occNorm (q N).conjExponent G) ^ k := by
  obtain ⟨L₀, hL₀⟩ := hier_zeta_limit_ordinary.{u} hf₀ hφ
  refine ⟨L₀, fun L hL T hT ME BE hBE => ?_⟩
  obtain ⟨Bs, hBs, hord⟩ := hL₀ L hL hT ME BE hBE
  refine ⟨Bs, hBs, fun q ν a Rs hq hν h1 => ?_⟩
  obtain ⟨N0, hN0⟩ := hord q ν a Rs hq hν h1
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
  refine ⟨max N0 N2, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ ha hb hbpos DE hE hEM
    BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ τ Y hY hτ hYU hlaw t ht htT hqb
    k hk1 hkN ι s hs G hG => ?_⟩
  have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_right hN)
  have hq1 : 1 < q N := by linarith
  have hR0 : 0 ≤ Rs N := by linarith
  have hO := hN0 N (le_of_max_le_left hN) hN1 P ℱ hW' hae hψ hξ ha hb hbpos hE hEM hBE₁ hη hη2
    hχ hχ2 hR hp hY₀ hY hτ hYU hlaw ht htT hqb
  have hYsm : ∀ s, Measurable (Y s) := fun s => (hY.adapted s).mono (ℱ.le s) le_rfl
  obtain ⟨H, hHm, hH0, hlawk, hint, hbd⟩ := hO k hk1 hkN ι s hs
  have hX : Measurable fun ω (l : Fin k) => ((Y s ω).1 (ι l), (Y s ω).2 (ι l)) :=
    (measurable_labelProj ι).comp (hYsm s)
  -- zero diagonal mass
  set D : Set (Fin k → Phase1) := {Z | ∃ i j, i ≠ j ∧ (Z i).1 = (Z j).1} with hD
  have hDm : MeasurableSet D := by
    have : D = ⋃ i, ⋃ j, ⋃ _ : i ≠ j, {Z : Fin k → Phase1 | (Z i).1 = (Z j).1} := by
      ext Z; simp [hD]
    rw [this]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hXD : ∀ᵐ ω ∂P, (fun (l : Fin k) => ((Y s ω).1 (ι l), (Y s ω).2 (ι l))) ∉ D := by
    filter_upwards [hτ] with ω hω
    have := hYU ω s hs.1 (by rw [hω]; exact WithTop.coe_lt_top s)
    rintro ⟨i, j, hij, hEq⟩
    exact this (ι i) (ι j) (fun h => hij (ι.injective h)) hEq
  have hdiag := density_ae_zero_of_law hX hHm hH0 hlawk hDm hXD
  -- clip of the local potential
  obtain ⟨hGm, hG0, hGe⟩ := potentialLocal_clip_facts hψ ha
  set G' : Space → ℝ := fun x => max (potentialLocal ψ (a N) x) 0 with hG'
  have hae' : (fun Z => retWeight N G' Z * H Z) =ᵐ[volume]
      fun Z => retWeight N (potentialLocal ψ (a N)) Z * H Z := by
    filter_upwards [hdiag] with Z hZ
    by_cases h0 : Z ∈ D
    · simp [hZ h0]
    · rw [retWeight_congr_pairs]
      intro i i' hii'
      refine hGe _ (sub_ne_zero.2 ?_)
      intro hEq
      exact h0 ⟨i, i', hii', hEq⟩
  have hbd0 := occ_lintegral_rpow_le (μ := volume)
    (f := fun Z => retWeight N (potentialLocal ψ (a N)) Z * H Z) (by linarith) hint hbd
  have hcongr : ∫⁻ Z, ‖retWeight N G' Z * H Z‖ₑ ^ q N =
      ∫⁻ Z, ‖retWeight N (potentialLocal ψ (a N)) Z * H Z‖ₑ ^ q N :=
    lintegral_congr_ae (by filter_upwards [hae'] with Z hZ; rw [hZ])
  have hPm : Measurable fun Z : Fin k → Phase1 => retWeight N G' Z := measurable_retWeight hGm
  have hmain := occ_holder_density (N := N) hG0 hq1 hHm hH0 hPm hG
  have hFm : Measurable fun Z : Fin k → Phase1 => ∏ i, G (Z i) :=
    Finset.measurable_prod _ fun i _ => hG.comp (measurable_pi_apply i)
  have hlaw' := lintegral_comp_of_law hX hHm hlawk hFm
  have hord1 := ordWeight_le_exp hR0 hk1
  have hBk : 0 ≤ Bs ^ k := pow_nonneg hBs.le k
  calc ∫⁻ ω, ∏ i : Fin k, G ((Y s ω).1 (ι i), (Y s ω).2 (ι i)) ∂P
      = ∫⁻ Z, ENNReal.ofReal (H Z) * ∏ i, G (Z i) := hlaw'
    _ ≤ (∫⁻ Z, ‖retWeight N G' Z * H Z‖ₑ ^ q N) ^ (1 / q N) *
        (occNorm (q N).conjExponent G) ^ k := hmain
    _ ≤ ENNReal.ofReal (2 * Bs ^ k * ordWeight (Rs N) k) *
        (occNorm (q N).conjExponent G) ^ k := by
      gcongr
      rw [hcongr]; exact hbd0
    _ ≤ ENNReal.ofReal (2 * Bs ^ k * Real.exp (16 * Rs N)) *
        (occNorm (q N).conjExponent G) ^ k := by
      gcongr
    _ = _ := by
      have e : ENNReal.ofReal (2 * Bs ^ k * Real.exp (16 * Rs N)) =
          ENNReal.ofReal (2 * Real.exp (16 * Rs N)) * ENNReal.ofReal Bs ^ k := by
        rw [← ENNReal.ofReal_pow hBs.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [e, mul_pow]
      ring

end TerminalFieldCoulomb.Cube
