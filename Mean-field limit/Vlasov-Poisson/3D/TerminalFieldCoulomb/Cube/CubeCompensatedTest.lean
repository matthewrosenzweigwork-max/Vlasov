import Mathlib
import TerminalFieldCoulomb.Cube.CubeLevelZero
import TerminalFieldCoulomb.Cube.CubeAbsorbedFamily
import TerminalFieldCoulomb.Cube.CubeBarrier
import TerminalFieldCoulomb.Cube.CubeLevelRep
import TerminalFieldCoulomb.Cube.CubeCoeffEventually
import TerminalFieldCoulomb.Cube.CubeInitialMk

/-!
# The compensated product test at fixed smooth data (`cube_compensated_test`, smooth form;
the corresponding source passage)

`cube_compensated_test_smooth`: glue of the 5c pieces.  For fixed `t > 0`, `f₀` (admissible, `C²`),
mollifier `ψ`, field bounds `M, B ≥ 0` and the fixed excess level `Lx ≥ 0` of the cut `η`
(the corresponding source passage; separate from the cube `L_c = log(N^{2/3} ν)`), there is a constant `A₀ > 0` (`= 2 e^{C_i}`,
independent of `N, R, ζ, ρ, E, x, ℓ, d`) such that eventually along `𝓕`, for every cube system at
`N` (`a = aC N (ν N)`, `q = qC N`, `b = bC N (ν N)`, `d = ± dC N (ν N)`, any inverse-flow family `Ψ`,
smooth `ρ`, `C¹` field `E`, `0 < ζ < a`, `1/2 ≤ p`, any `R > 0`), the level-zero mass
`H₀(s) = ∫ F_N(s) ∏_j w(s,z_j)` satisfies `H₀(s) ≤ A₀ e^{16R + s}` on `[0, t]`.

Proof: `cube_barrier_of_absorbed` (comparison against `U B^k`, `U = A e^{s}`, `A = A₀ e^{16R}`),
fed by `cube_level_representation` (`hNc, hgi, hrep`), `cube_absorbed_data` (`hbd`, via the guard
`0 < N_k ⇒ 0 < N_k^{1/q}`), `cube_coeff_contact_eventually` (`hsmall`, with `B(s) ≤ B(t)`),
`cube_levelNormQ_eq_all` + `cube_initial_Mk_le` (`hinit`), `cube_levelNormQ_of_lt` (`htop`), and
at `k = 0` the level-zero identity `levelNormQ … 0 ^ (1/q) = H₀`.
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
/-- **ii5: the compensated product test at fixed smooth data** (the corresponding source passage): see the module
docstring. -/
theorem cube_compensated_test_smooth {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {t : ℝ} (ht : 0 < t) {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB0 : 0 ≤ B) {Lx : ℝ} (hLx : 0 ≤ Lx) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ᶠ N in 𝓕,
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
      (testH ψ (aC N (ν N)) x ℓ) y)
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) N)
      (noiseVec N (ν N)) (fun r => W r ω) y s) = y),
    ∀ s ∈ Icc 0 t,
      markedMarginalCast 0 N (Nat.zero_add N)
        (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ s)
        (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) s)
        (fun j => isEmptyElim j) ≤ A₀ * Real.exp (16 * R + s) := by
  -- (2) the constants, before `N`
  obtain ⟨C, Cδ, hC, hCδ, habs⟩ := cube_absorbed_data.{u, v} hpos h𝓕 hL hcond ht hf₀ hf₀2 hψ M B hB0
  obtain ⟨r, hr⟩ : ∃ r, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := hf₀.2.2.1.isCompact.isBounded.exists_norm_le
    exact ⟨r, fun z hz => hr z (subset_tsupport _ hz)⟩
  obtain ⟨Mf, hMf⟩ : ∃ Mf, ∀ z, f₀ z ≤ Mf := by
    obtain ⟨Mf, hMf⟩ := hf₀.2.1.continuous.bounded_above_of_compact_support hf₀.2.2.1
    exact ⟨Mf, fun z => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMf z)⟩
  obtain ⟨Ci, Chi, hCi, hChi, hinit⟩ := cube_initial_Mk_le.{u, v} (T := t) ht.le hf₀ hLx hr hMf hψ M B hB0
  have hC₀ : 0 ≤ initConstBd Lx r Mf := initConstBd_nonneg _ _ _ hLx
  set C₀ := initConstBd Lx r Mf with hC₀def
  have hmax : 0 < 2 * max C₀ 1 := by have := le_max_right C₀ 1; linarith
  set B₀ := 2 * max C₀ 1 * Real.exp ((C + 1) * t) with hB₀def
  have hB₀0 : 0 ≤ B₀ := by positivity
  refine ⟨2 * Real.exp Ci, by positivity, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h7, -⟩ := cube_parameters_limits hpos h𝓕 hL hcond
  have hinitsm : ∀ᶠ N in 𝓕, 2 * Chi * Real.exp (-(7 * Lc N (ν N) / 8)) ≤ 1 := by
    have := h7.const_mul (2 * Chi)
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  filter_upwards [habs, cube_coeff_contact_eventually hpos h𝓕 hL hcond ht.le hC hB₀0,
    cube_coeff_contact_eventually hpos h𝓕 hL hcond ht.le hCδ hB₀0,
    cube_absorbed_scalars_eventually hpos h𝓕 hL hcond 0, cube_parameters_eventually hpos h𝓕 hL hcond,
    hinitsm] with N habsN hct1 hct2 hsc hpar hism
  obtain ⟨hN1, ha, ha1, hq4, hν, hν1, -, hbpos, -, -, -⟩ := hsc
  have hLp : 0 < Lc N (ν N) := hpar.1
  have hq1 : (1 : ℝ) ≤ qC N := by linarith
  have hq0 : (0 : ℝ) < qC N := by linarith
  have hJ0 : 0 ≤ Jc N := Real.log_nonneg (Nat.one_le_cast.2 hN1)
  have hκ0 : 0 ≤ kappaC N (ν N) := Real.rpow_nonneg ha.le _
  intro Ω mΩ P ℱ _ W hW ξ hξ ζ hζ hζa ρ hρ hρc hρ0 hρ1 E DE hE hM' hB' Y₀ hY₀ Y hY χ η R p hη hη2
    hχ hχ2 hR hN hp hlaw Ω₂ _ P₂ _ Bm hBm x ℓ d m0 hd hm0 Ψ hΨ
  have hp0 : 0 ≤ p := by linarith
  have hbpos' : ∀ s : ℝ, 0 < (fun _ : ℝ => bC N (ν N)) s := fun _ => hbpos
  have hd' := abs_eq_dC_of_pm hN1 hd
  -- the mollified field
  obtain ⟨hEm, hMm, hBm', -⟩ := isC1SpaceField_spaceMollify
    (hρ.continuous.integrable_of_hasCompactSupport hρc) hρ0 hρ1 hE hM'
  have hBm'' := hBm' B hB'
  have habs' := habsN hW hξ hζ hζa hρ hρc hρ0 hρ1 hE hM' hB' hY₀ hY hη hη2 hLx hχ hχ2 hR hN hp0 hlaw
    P₂ Bm hBm x ℓ d m0 hd hm0 hΨ
  -- (3) the level norms
  obtain ⟨Nf, hNf⟩ : ∃ Nf : ℕ → ℝ → ℝ, ∀ k s, Nf k s = levelNormQ N
      (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ)
      (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ s)
      (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) s) k := ⟨_, fun _ _ => rfl⟩
  have hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s := fun j s _ => by
    rw [hNf]; exact levelNormQ_nonneg j
  have htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0 := fun j hj s _ => by
    rw [hNf]; exact cube_levelNormQ_of_lt hj
  have key : ∀ k ≤ N, ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 t ∧
      ContinuousOn (Nf k) (Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ u in (0 : ℝ)..s, g u) ∧
      ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nf k u →
        CubeAbsorbedData k N (qC N : ℝ) (ν N) (kappaC N (ν N)) C
          (kappaC N (ν N) * |d| * (t - u) / aC N (ν N) ^ 3)
          (|d| * bC N (ν N) * (t - u) / aC N (ν N) ^ 3)
          (Cδ * (kappaC N (ν N) * |d| * (t - u) * Jc N))
          (Cδ * ((ν N) * d ^ 2 * (t - u) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N))
          (g u) (Nf k u ^ (1 / (qC N : ℝ))) (Nf (k + 1) u ^ (1 / (qC N : ℝ)))
          (Nf (k + 2) u ^ (1 / (qC N : ℝ))) := by
    intro k hk
    obtain ⟨m, hkm⟩ : ∃ m, k + m = N := ⟨N - k, by omega⟩
    obtain ⟨hI, hc, hrep⟩ := cube_level_representation.{u} k m hkm hW hψ hξ hζ ha hζa
      (b := fun _ => bC N (ν N)) continuous_const hbpos' hρ hρc hρ0 hρ1 hE hM' hB' hB0 hν.le hY₀ hY
      hf₀ hf₀2 hη hη2 hLx hχ hχ2 hR hN hp0 hlaw P₂ Bm hBm x ℓ d m0 ht hΨ (q := (qC N : ℝ))
      rfl rfl rfl rfl rfl rfl rfl (by linarith)
    have hb := habs' k hk m hkm rfl rfl rfl rfl rfl rfl rfl
    refine ⟨_, hI, ?_, ?_, ?_⟩
    · rw [show Nf k = _ from funext (hNf k)]; exact hc
    · intro s hs; simp only [hNf]; exact hrep s hs
    · filter_upwards [hb] with u hu huI hN0
      simp only [hNf] at hN0 ⊢
      exact hu huI (Real.rpow_pos_of_pos hN0 _)
  choose! g hgi hNc hrep hbd using key
  -- (8) the initial bounds
  have hinitN : ∀ k ≤ N, Nf k 0 ^ (1 / (qC N : ℝ)) ≤ 2 * Real.exp Ci * Real.exp (16 * R) * C₀ ^ k := by
    intro k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
    have hlev := cube_levelNormQ_eq_all P hψ ξ hζ hζa (fun _ => bC N (ν N)) ρ E (ν N) hf₀ hχ hp0 P₂
      Bm x ℓ d m0 t W Ψ (η := η) (R := R) (q := (qC N : ℝ)) k m hm.symm 0 h0
    rw [hNf, ← hlev]
    subst hm
    have := hinit k m hW hξ continuous_const hbpos' P₂ Bm hBm ρ E (spaceMollifyDeriv ρ DE) hEm hMm
      hBm'' (ν (k + m)) hN hν hν1 ha1 hLp.le x ℓ d hd hism m0 hm0 hq1 ζ hζ hζa η χ R p hη hχ hR hp hΨ
    calc _ ≤ _ := this
      _ = _ := by ring
  -- (6),(7) smallness on `[0,t]`
  have hsmall : ∀ s ∈ Icc 0 t,
      C * ((qC N : ℝ) / ν N * kappaC N (ν N) ^ 2 * (2 * max C₀ 1 * Real.exp ((C + 1) * s)) ^ 2 +
        kappaC N (ν N) * |d| * (t - s) / aC N (ν N) ^ 3 * (2 * max C₀ 1 * Real.exp ((C + 1) * s)) +
          |d| * bC N (ν N) * (t - s) / aC N (ν N) ^ 3) ≤ 1 ∧
      (N : ℝ) * (Cδ * (kappaC N (ν N) * |d| * (t - s) * Jc N) *
          (2 * max C₀ 1 * Real.exp ((C + 1) * s)) ^ 2 +
        Cδ * ((ν N) * d ^ 2 * (t - s) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N) *
          (2 * max C₀ 1 * Real.exp ((C + 1) * s))) ≤ 1 := by
    intro s hs
    obtain ⟨-, h1⟩ := hct1
    obtain ⟨-, h2⟩ := hct2
    obtain ⟨c1, -⟩ := h1 d hd (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨-, c2⟩ := h2 d hd (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hτ : 0 ≤ t - s := by linarith [hs.2]
    set τ := t - s with hτdef
    have hBs : 2 * max C₀ 1 * Real.exp ((C + 1) * s) ≤ B₀ :=
      mul_le_mul_of_nonneg_left (cubeExp_mono_of_le hC hs.2) hmax.le
    have hBs0 : 0 ≤ 2 * max C₀ 1 * Real.exp ((C + 1) * s) := by positivity
    have ha3 : 0 < aC N (ν N) ^ 3 := pow_pos ha 3
    refine ⟨?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC) c1
      have hA0 : 0 ≤ (qC N : ℝ) / ν N * kappaC N (ν N) ^ 2 := by positivity
      have hE0 : 0 ≤ kappaC N (ν N) * |d| * τ / aC N (ν N) ^ 3 := by positivity
      gcongr
    · have hJ : 0 ≤ Cδ * (kappaC N (ν N) * |d| * τ * Jc N) := by positivity
      have hJ' : 0 ≤ Cδ * ((ν N) * d ^ 2 * τ ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N) := by
        have := Real.rpow_nonneg ha.le (-3 - 3 / (qC N : ℝ))
        have := hν.le
        positivity
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      calc _ = (N : ℝ) * (Cδ * (kappaC N (ν N) * |d| * τ * Jc N) * (2 * max C₀ 1 *
              Real.exp ((C + 1) * s)) ^ 2 + Cδ * ((ν N) * d ^ 2 * τ ^ 2 *
              aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N) * (2 * max C₀ 1 * Real.exp ((C + 1) * s))) := rfl
        _ ≤ (N : ℝ) * (Cδ * (kappaC N (ν N) * |d| * τ * Jc N) * B₀ ^ 2 +
            Cδ * ((ν N) * d ^ 2 * τ ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N) * B₀) := by
            gcongr
        _ = _ := by ring
        _ ≤ 1 := c2
  -- (5) nonnegativity of the coefficients on `[0,t]`
  have hε₁ : ∀ s ∈ Icc 0 t, 0 ≤ kappaC N (ν N) * |d| * (t - s) / aC N (ν N) ^ 3 := fun s hs => by
    have : 0 ≤ t - s := by linarith [hs.2]
    have := pow_pos ha 3
    positivity
  have hδ₁ : ∀ s ∈ Icc 0 t, 0 ≤ Cδ * (kappaC N (ν N) * |d| * (t - s) * Jc N) := fun s hs => by
    have : 0 ≤ t - s := by linarith [hs.2]
    positivity
  have hδ₂ : ∀ s ∈ Icc 0 t,
      0 ≤ Cδ * ((ν N) * d ^ 2 * (t - s) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N) :=
    fun s hs => by
    have := Real.rpow_nonneg ha.le (-3 - 3 / (qC N : ℝ))
    have := hν.le
    positivity
  have hA : 0 < 2 * Real.exp Ci * Real.exp (16 * R) := by positivity
  have hmain := cube_barrier_of_absorbed (q := (qC N : ℝ)) (ν := ν N) (κ := kappaC N (ν N))
    (C := C) (C₀ := C₀) (A := 2 * Real.exp Ci * Real.exp (16 * R)) (t := t) (N := N) (Nf := Nf)
    (g := g)
    (ε₁ := fun u => kappaC N (ν N) * |d| * (t - u) / aC N (ν N) ^ 3)
    (ε₂ := fun u => |d| * bC N (ν N) * (t - u) / aC N (ν N) ^ 3)
    (δ₁ := fun u => Cδ * (kappaC N (ν N) * |d| * (t - u) * Jc N))
    (δ₂ := fun u => Cδ * ((ν N) * d ^ 2 * (t - u) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N))
    hq1 hν hC hC₀ hA ht.le hε₁ hδ₁ hδ₂ hnn htop hNc hgi hrep hbd hsmall hinitN
  intro s hs
  have h0 := hmain 0 (Nat.zero_le N) s hs
  simp only [pow_zero, mul_one] at h0
  have hH0 : 0 ≤ markedMarginalCast 0 N (Nat.zero_add N)
      (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ s)
      (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) s) (fun j => isEmptyElim j) :=
    markedMarginal_nonneg 0 N
      (fun y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp0) _ _ _ _ _ _ _ _)
      (fun z => (Real.exp_pos _).le) _
  have e0 := cube_levelNormQ_zero_rpow_of_nonneg
    (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) hq0
    (cubeDens P ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ s)
    (cubeExpMark d m0 (cubeGp P₂ Bm (ν N) ρ E ψ (aC N (ν N)) x ℓ t) s) hH0
  rw [← hNf] at e0
  rw [← e0]
  calc _ ≤ _ := h0
    _ = _ := by rw [Real.exp_add]; ring

end TerminalFieldCoulomb.Cube
