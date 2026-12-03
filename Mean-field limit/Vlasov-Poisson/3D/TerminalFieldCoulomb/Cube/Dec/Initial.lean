import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.Dec.PresFlowUnif
import TerminalFieldCoulomb.Cube.Dec.MarkUnif
import TerminalFieldCoulomb.Cube.CubeInitialMk

/-!
# Decoupled, f₀-uniform initial bounds (A92 refactor, STAGE 8; A90(B))

`cube_initial_exp_mass_le(_param)_unif`, `cube_initial_level_norm_le_unif`, `cubeDensD_zero`,
`cube_initial_Mk_le_unif`: the registered initial-time bounds with the test mollifier `φ`
independent of the drift mollifier `ψ` (which stays in `potentialSmooth`, `zetaAuxDrift`), and with
the constants `C, C_h` (and `C₀ = initConstBd Lx r Mf` as before) chosen BEFORE `f₀`, depending only
on `T, r, Mf, Lx, ψ, φ, M, B` (`r` support radius, `Mf` sup bound of `f₀`).  The generic
`levelNormQ_prepared_init_exp_weight_le`, `centered_exp_mean_bounds` are reused unchanged.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u

/-- **Level-zero exponential mass at `s = 0`, f₀-uniform** (`C, C_h` depend only on
`T, R, c, φ, M, B`; `R`, `c` the support radius and sup bound of `f₀`): (the corresponding source passage): `(∫ f₀ w(0))^N ≤ exp(C N d²/a)` and
`∫ f₀ w(0) ≥ 1`, `w(0) = e^{d(u(0) - m)}`, `m = ∫ f₀ u(0)`, `u(0) = P_{0,t} h`,
`h = K_a^ℓ(x - ·)`, whenever `2 |d| C_h a⁻² ≤ 1` (the source's "`w` bounded above and below").
`C, C_h` depend only on `T`, `f₀`, `φ`, `M`, `B`. -/
theorem cube_initial_exp_mass_le_unif {T : ℝ} (R c : ℝ)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) → ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ) (N : ℕ),
        Continuous (presTransition P Bm ν E 0 t (testH φ a x ℓ)) ∧
        (∀ z, |presTransition P Bm ν E 0 t (testH φ a x ℓ) z| ≤ Ch * (a ^ 2)⁻¹) ∧
        ∫ z, |presTransition P Bm ν E 0 t (testH φ a x ℓ) z| ^ 2 * f₀ z ≤ C / a ∧
        (2 * |d| * (Ch * (a ^ 2)⁻¹) ≤ 1 →
        1 ≤ ∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH φ a x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH φ a x ℓ) y)) ∧
        (∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH φ a x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH φ a x ℓ) y))) ^ N ≤
          Real.exp (C * ((N : ℝ) * d ^ 2 / a))) := by
  obtain ⟨C, hC0, hC⟩ := cube_prescribed_flow_bounds_unif.{u} (T := T) R c hφ M B hB
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hφ
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro f₀ hf₀ hcf hRf Ω _ P _ Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ d N
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  have hEL := hE.toIsLipSpaceField
  have hu0c : Continuous (presTransition P Bm ν E 0 t (testH φ a x ℓ)) :=
    continuous_presTransition_initial hBm ν hEL hCh2.continuous hb0 0 t
  have hu0b : ∀ z, |presTransition P Bm ν E 0 t (testH φ a x ℓ) z| ≤ Ch * (a ^ 2)⁻¹ := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => testH φ a x ℓ (presFlow E (noisePath Bm ν ω) 0 z t))
      (C := Ch * (a ^ 2)⁻¹)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb0 _)
    simpa [presTransition] using this
  have hS := (hC hf₀ hcf hRf P Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ).2.2
  refine ⟨hu0c, hu0b, hS, fun hd => ?_⟩
  obtain ⟨-, h1, h2⟩ := centered_exp_mean_bounds hf₀ hu0c hu0b hS hd
  refine ⟨h1, ?_⟩
  set Z := ∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH φ a x ℓ) z -
    ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH φ a x ℓ) y)) with hZ
  have hy : 0 ≤ d ^ 2 * (C / a) := by positivity
  calc Z ^ N ≤ (1 + d ^ 2 * (C / a)) ^ N := pow_le_pow_left₀ (by linarith) h2 N
    _ ≤ Real.exp (d ^ 2 * (C / a)) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d ^ 2 * (C / a))]) N
    _ = Real.exp (C * ((N : ℝ) * d ^ 2 / a)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **The same at the cube scales** (the corresponding source passage): at `a = aC N ν`, `d = ± dC N ν`, using
`|d| a⁻² = e^{-7L/8}` (`abs_d_mul_inv_sq`) and `N d²/a = e^{-L}` (`N_dC_sq_div_aC`):
`1 ≤ ∫ f₀ w(0)` and `(∫ f₀ w(0))^N ≤ exp(C e^{-L})`, provided `2 C_h e^{-7L/8} ≤ 1`
(true eventually, since `e^{-7L/8} → 0` in `cube_parameters`). -/
theorem cube_initial_exp_mass_le_param_unif {T : ℝ} (R c : ℝ)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) → ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm →
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ (N : ℕ) (ν : ℝ), 1 ≤ N → 0 < ν → ν ≤ 1 → aC N ν < 1 →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), (d = dC N ν ∨ d = -dC N ν) →
        Continuous (presTransition P Bm ν E 0 t (testH φ (aC N ν) x ℓ)) ∧
        (∀ z, |presTransition P Bm ν E 0 t (testH φ (aC N ν) x ℓ) z| ≤ Ch * ((aC N ν) ^ 2)⁻¹) ∧
        ∫ z, |presTransition P Bm ν E 0 t (testH φ (aC N ν) x ℓ) z| ^ 2 * f₀ z ≤ C / aC N ν ∧
        (2 * Ch * Real.exp (-(7 * Lc N ν / 8)) ≤ 1 →
        1 ≤ ∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH φ (aC N ν) x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH φ (aC N ν) x ℓ) y)) ∧
        (∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH φ (aC N ν) x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH φ (aC N ν) x ℓ) y))) ^ N ≤
          Real.exp (C * Real.exp (-Lc N ν))) := by
  obtain ⟨C, Ch, hC0, hCh0, H⟩ := cube_initial_exp_mass_le_unif.{u} (T := T) R c hφ M B hB
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro f₀ hf₀ hcf hRf Ω _ P _ Bm hBm E DE hE hM hDE N ν hN hν hν1 ha1 t ht x ℓ d hd
  obtain ⟨hc, hb, hS, H'⟩ := H hf₀ hcf hRf P Bm hBm ν ⟨hν.le, hν1⟩ E DE hE hM hDE (aC N ν) (aC_pos hN) ha1 t ht x ℓ d N
  refine ⟨hc, hb, hS, fun hsmall => ?_⟩
  have hdd := abs_d_mul_inv_sq (N := N) (ν := ν) hN hd
  have hd2 : d ^ 2 = dC N ν ^ 2 := by rcases hd with h | h <;> rw [h]; ring
  have hsm : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) ≤ 1 := by
    have : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) = 2 * Ch * (|d| * (aC N ν ^ 2)⁻¹) := by ring
    rw [this, hdd]; exact hsmall
  obtain ⟨h1, h2⟩ := H' hsm
  refine ⟨h1, h2.trans (Real.exp_le_exp.2 (le_of_eq ?_))⟩
  rw [hd2, N_dC_sq_div_aC hN]

/-- **`M_k(0) ≤ C e^{16R} C₀^k` for the cube mark** (the corresponding source passage).  At the cube scales (`a = aC N ν`,
`d = ± dC N ν`, `2 C_h e^{-7L/8} ≤ 1`, `L = Lc N ν ≥ 0`) and the level-zero mark
`w(0) = cubeExpMark d m (cubeGp ..) 0` with `m = ∫ f₀ u(0)`,
`‖P_k H_k(0)‖_q ≤ 2 e^{C} C₀^k e^{16 R}` with `C₀ = initConstBd Lx r Mf` (excess-cut level `Lx`
of `η`, fixed and independent of `R`, `N`, the cube `L`), for every `k ≤ N`, `q ≥ 1`.
`C, C_h` depend only on `T`, `f₀`, `ψ`, `M`, `B`. -/
theorem cube_initial_level_norm_le_unif {T : ℝ} {Lx : ℝ} (hLx : 0 ≤ Lx) (r Mf : ℝ)
    {ψ φ : Space → ℝ} (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ Mf) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) → ∀ {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
      [IsProbabilityMeasure P₂] (Bm : ℝ≥0 → Ω₂ → Space), IsBrownian3 P₂ Bm →
      ∀ (ρ : Space → ℝ) (E : ℝ → Space → Space) (DE' : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE' →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE' r x‖ ≤ B) →
      ∀ (N : ℕ) (ν : ℝ), 1 ≤ N → 0 < ν → ν ≤ 1 → aC N ν < 1 → 0 ≤ Lc N ν →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), (d = dC N ν ∨ d = -dC N ν) →
        2 * Ch * Real.exp (-(7 * Lc N ν / 8)) ≤ 1 →
      ∀ m0 : ℝ, m0 = cubeM0D f₀ P₂ Bm ν ρ E φ (aC N ν) x ℓ t →
      ∀ {q : ℝ}, 1 ≤ q → ∀ (ζ : ℝ), 0 < ζ → ζ < aC N ν →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ), IsExcessCut η Lx → IsAcceptCut χ → 0 < R → 1 / 2 ≤ p →
      ∀ k ≤ N,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N ν) x) q
            (preparedDensityPS χ η R p f₀)
            (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC N ν) x ℓ t) 0) k ^ (1 / q) ≤
          2 * Real.exp C * initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
  obtain ⟨C, Ch, hC0, hCh0, H⟩ := cube_initial_exp_mass_le_param_unif.{u} (T := T) r Mf hφ M B hB
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro f₀ hf₀ hMf hr Ω₂ _ P₂ _ Bm hBm ρ E DE' hE hM hDE N ν hN hν hν1 ha1 hL t ht x ℓ d hd hsm m0 hm0 q hq ζ
    hζ hζa η χ R p hη hχ hR hp k hk
  obtain ⟨hc, hb, hS, H'⟩ := H hf₀ hMf hr P₂ Bm hBm (spaceMollify ρ E) DE' hE hM hDE N ν hN hν hν1 ha1 t ht x ℓ
    d hd
  obtain ⟨-, hZN⟩ := H' hsm
  have hsm' : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) ≤ 1 := by
    have hdd := abs_d_mul_inv_sq (N := N) (ν := ν) hN hd
    have : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) = 2 * Ch * (|d| * (aC N ν ^ 2)⁻¹) := by ring
    rw [this, hdd]; exact hsm
  have hmain := levelNormQ_prepared_init_exp_weight_le hf₀ hLx hr hMf hc hb hS
    (S := C / aC N ν) hsm' hq ψ ζ (aC N ν) hψ hζ hζa η χ R p N hη hχ hR hN hp hk
  have hw : cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC N ν) x ℓ t) 0 = fun z : Phase1 =>
      Real.exp (d * (presTransition P₂ Bm ν (spaceMollify ρ E) 0 t (testH φ (aC N ν) x ℓ)
        (toPhaseL z) - ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t
          (testH φ (aC N ν) x ℓ) y)) := by
    funext z; simp only [cubeExpMark, cubeGpD, hm0, cubeM0D]
  rw [hw]
  refine hmain.trans ?_
  have hexp : Real.exp (C * Real.exp (-Lc N ν)) ≤ Real.exp C := Real.exp_le_exp.2 (by
    have : Real.exp (-Lc N ν) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith)
  have hZ : (∫ z, f₀ z * Real.exp (d * (presTransition P₂ Bm ν (spaceMollify ρ E) 0 t
      (testH φ (aC N ν) x ℓ) z - ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t
        (testH φ (aC N ν) x ℓ) y))) ^ N ≤ Real.exp C := hZN.trans hexp
  have h0 := initConstBd_nonneg Lx r Mf hLx
  calc _ ≤ 2 * Real.exp C * initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
        gcongr
    _ = _ := rfl

/-- **The cube density at `s = 0` is the launch density** (the path weight is `1` at `s = 0` and
the flow is the identity). -/
theorem cubeDensD_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW : HRS.IsBrownianFiltration P ℱ W) {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {ρ : Space → ℝ}
    {E : ℝ → Space → Space} (hE : IsLipSpaceField (spaceMollify ρ E)) {ν : ℝ}
    {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ}
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space)
    (x : Space) (ℓ : Fin 3) (d T : ℝ) {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
        (noiseVec N ν) (fun s => W s ω) y t) = y) :
    cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ 0 =
      preparedDensityPS (N := N) χ η R p f₀ := by
  funext z
  unfold cubeDensD pathWeightedDens
  have hid : ∀ ω, Ψ 0 ω z = z := fun ω => by
    have h := hΨ 0 le_rfl ω z
    rwa [HRS.picardLim_of_nonpos _ (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) _
      (hW.cont ω) (hW.zero ω) z le_rfl] at h
  simp only [hid, pathAction, intervalIntegral.integral_same, mul_zero,
    Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 1600000 in
/-- **`M_k(0) ≤ C e^{16R} C₀^k` for the cube marked marginal** (the corresponding source passage): for the cube data of
`cube_lq_integrated_identity_GL_smooth` (`N = k + m`, `a = aC N ν`, `d = ± dC N ν`, `T ≥ 0`,
`m0 = ∫ f₀ u(0)`, `2 C_h e^{-7L/8} ≤ 1`, cube `L ≥ 0`), with `H_0 = cubeHc ..`, `φ = logWeight`
of `G_L = Φ_ζ - Φ_a`:
`(∫ (e^{φ} H_k(0))^q)^{1/q} ≤ 2 e^{C} C₀^k e^{16 R}`, `C₀ = initConstBd Lx r Mf`
(`Lx` the fixed excess-cut level of `η`), `q ≥ 1`. -/
theorem cube_initial_Mk_le_unif {T : ℝ} (hT : 0 ≤ T) {Lx : ℝ} (hLx : 0 ≤ Lx) (r Mf : ℝ)
    {ψ φ : Space → ℝ} (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ Mf) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
      [IsProbabilityMeasure P] (k m : ℕ) {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
      (hW : HRS.IsBrownianFiltration P ℱ W) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
      {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
      {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (Bm : ℝ≥0 → Ω₂ → Space), IsBrownian3 P₂ Bm →
      ∀ (ρ : Space → ℝ) (E : ℝ → Space → Space) (DE' : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE' →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE' r x‖ ≤ B) →
      ∀ (ν : ℝ), 1 ≤ k + m → 0 < ν → ν ≤ 1 → aC (k + m) ν < 1 → 0 ≤ Lc (k + m) ν →
      ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), (d = dC (k + m) ν ∨ d = -dC (k + m) ν) →
        2 * Ch * Real.exp (-(7 * Lc (k + m) ν / 8)) ≤ 1 →
      ∀ m0 : ℝ, m0 = cubeM0D f₀ P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ T →
      ∀ {q : ℝ}, 1 ≤ q → ∀ (ζ : ℝ), 0 < ζ → ζ < aC (k + m) ν →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ), IsExcessCut η Lx → IsAcceptCut χ → 0 < R → 1 / 2 ≤ p →
      ∀ {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)},
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim
          (zetaAuxDrift ψ ξ ζ (aC (k + m) ν) b (spaceMollify ρ E) (k + m))
          (noiseVec (k + m) ν) (fun s => W s ω) y t) = y) →
        (∫ Z, (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x -
            potentialSmooth ψ (aC (k + m) ν) x) Z) *
          cubeHc k m T (cubeDensD P ψ φ ξ ζ (aC (k + m) ν) b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
            (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ T)) 0 Z) ^ q) ^ (1 / q) ≤
          2 * Real.exp C * initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
  obtain ⟨C, Ch, hC0, hCh0, H⟩ := cube_initial_level_norm_le_unif.{u} (T := T) hLx r Mf hψ hφ M B hB
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro f₀ hf₀ hMf hr Ω mΩ P ℱ _ k m W hW ξ hξ b hb hbpos Ω₂ _ P₂ _ Bm hBm ρ E DE' hE hM hDE ν hN hν hν1 ha1 hL x
    ℓ d hd hsm m0 hm0 q hq ζ hζ hζa η χ R p hη hχ hR hp Ψ hΨ
  have hbound := H hf₀ hMf hr P₂ Bm hBm ρ E DE' hE hM hDE (k + m) ν hN hν hν1 ha1 hL T ⟨hT, le_rfl⟩ x ℓ d hd
    hsm m0 hm0 hq ζ hζ hζa η χ R p hη hχ hR hp k (Nat.le_add_right k m)
  have hp0 : 0 ≤ p := by linarith
  have hG0 := cubeDensD_zero (φ := φ) hW hψ hξ hζ (aC_pos hN) hb hbpos hE.toIsLipSpaceField P₂ Bm x ℓ d T
    (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀) hΨ
  have hGnn : ∀ z, 0 ≤ preparedDensityPS (N := k + m) χ η R p f₀ z :=
    preparedDensityPS_nonneg hf₀ hχ hp0
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  have hw0 : ∀ z, 0 ≤ cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ T) 0 z :=
    fun z => (Real.exp_pos _).le
  have hint : (∫ Z, (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x -
            potentialSmooth ψ (aC (k + m) ν) x) Z) *
          cubeHc k m T (cubeDensD P ψ φ ξ ζ (aC (k + m) ν) b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
            (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ T)) 0 Z) ^ q) =
      levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC (k + m) ν) x) q
        (preparedDensityPS χ η R p f₀)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ T) 0) k := by
    rw [levelNormQ_eq_integral_exp_logWeight hGp0 hGnn hw0]
    simp only [cubeHc, tclamp_eq (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), hG0]
  rw [hint]
  exact hbound

end TerminalFieldCoulomb.Cube
