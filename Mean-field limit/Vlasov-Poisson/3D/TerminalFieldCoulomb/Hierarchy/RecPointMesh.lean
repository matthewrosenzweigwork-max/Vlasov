import Mathlib
import TerminalFieldCoulomb.Hierarchy.RecPointTail

/-!
# eq:pointtail on the deterministic space-time mesh (`rec_point_tail`; the corresponding source passage)

Source (the corresponding source passage): "The exponent in this fixed-time estimate dominates `log N` because
`u³ log(2/u)` is increasing on `(0,1)`, so `Na³m ≥ log(2N^{1/3})`, and `m → ∞`. … Apply
eq:pointtail to each component on a deterministic space-time mesh of gap at most `N^{-12}` in
`[0,T] × [−N², N²]³`. It has polynomial cardinality. … Use the preceding time point …"

The DEPGRAPH places the mesh union bound on the `rec_noclip` edge (the corresponding source passage); this file supplies the
mesh-level consequence of `rec_point_tail` that `rec_noclip` consumes. The Lipschitz
interpolation between mesh points, the bounded-energy event and the path agreement stay with
`rec_noclip` (not started here).

* `exists_preceding_grid`: one-dimensional grid with gap `≤ δ`, containing the left end point,
  every point preceded by a grid point within `δ`.
* `exists_space_mesh`: the mesh of `[−ρ, ρ]³` with coordinate gap `≤ δ`.
* `log_div_three_le_mul_aParam_cube_mParam`: `N a³ m ≥ log N / 3` (monotonicity of `u³ log(2/u)`
  in the form `a³ log(2/a) ≥ a₀³ log(2/a₀)` for `a ≥ a₀ = N^{-1/3}`).
* `exists_noclip_mesh`: time mesh in `[0, T]` containing `t = 0` with preceding points within
  `N^{-12}`, space mesh of `[−N², N²]³` within `N^{-12}`, cardinality `≤ 64 (T+2) N^{54}`.
* `rec_point_tail_mesh`: the union of the eq:pointtail events over the mesh and the three
  components has probability `≤ N^{-8}` for all large `N`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

/-- A one-dimensional grid of gap at most `δ` in `[lo, hi]` containing `lo`: every point has a
preceding grid point within `δ`; at most `(hi − lo)/δ + 2` points. -/
theorem exists_preceding_grid {lo hi δ : ℝ} (hlh : lo ≤ hi) (hδ : 0 < δ) :
    ∃ G : Finset ℝ, (∀ g ∈ G, g ∈ Icc lo hi) ∧ lo ∈ G ∧
      (∀ y ∈ Icc lo hi, ∃ g ∈ G, g ≤ y ∧ y - g ≤ δ) ∧ (G.card : ℝ) ≤ (hi - lo) / δ + 2 := by
  set K := ⌈(hi - lo) / δ⌉₊ with hK
  refine ⟨(Finset.range (K + 1)).image fun i : ℕ => min hi (lo + i * δ), ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨le_min hlh (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]), min_le_left _ _⟩
  · exact Finset.mem_image.2 ⟨0, by simp, by simp [hlh]⟩
  · intro y hy
    set i := ⌊(y - lo) / δ⌋₊ with hi'
    have h0 : 0 ≤ (y - lo) / δ := div_nonneg (by linarith [hy.1]) hδ.le
    have hfl : (i : ℝ) ≤ (y - lo) / δ := Nat.floor_le h0
    have hlt : (y - lo) / δ < i + 1 := Nat.lt_floor_add_one _
    have hle : lo + i * δ ≤ y := by
      have := (le_div_iff₀ hδ).1 hfl; linarith
    have hiK : i ≤ K :=
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hy.2]) hδ.le)).trans
        (Nat.floor_le_ceil _)
    refine ⟨min hi (lo + i * δ), Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩, ?_, ?_⟩
    · exact (min_le_right _ _).trans hle
    · rw [min_eq_right (hle.trans hy.2)]
      have := (div_lt_iff₀ hδ).1 hlt
      linarith
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hlh) hδ.le)
    linarith

/-- A spatial mesh of the cube `[−ρ, ρ]³` with coordinate gap at most `δ` and at most
`(2ρ/δ + 2)³` points. -/
theorem exists_space_mesh {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) :
    ∃ X : Finset Space, (∀ y : Space, (∀ k, |y k| ≤ ρ) → ∃ x ∈ X, ∀ k, |y k - x k| ≤ δ) ∧
      (X.card : ℝ) ≤ (2 * ρ / δ + 2) ^ 3 := by
  classical
  obtain ⟨G, hGI, -, hGy, hGc⟩ := exists_preceding_grid (by linarith : -ρ ≤ ρ) hδ
  refine ⟨(Fintype.piFinset fun _ : Fin 3 => G).image fun g => WithLp.toLp 2 g, ?_, ?_⟩
  · intro y hy
    have hmem : ∀ k, y k ∈ Icc (-ρ) ρ := fun k => abs_le.1 (hy k)
    choose g hgG hgle hgδ using fun k => hGy (y k) (hmem k)
    refine ⟨WithLp.toLp 2 g, Finset.mem_image.2 ⟨g, Fintype.mem_piFinset.2 hgG, rfl⟩, fun k => ?_⟩
    rw [abs_of_nonneg (by linarith [hgle k])]
    exact hgδ k
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
    have : -ρ ≤ ρ := by linarith
    have e : (ρ - -ρ) / δ + 2 = 2 * ρ / δ + 2 := by ring
    rw [e] at hGc
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hGc 3

/-- `N a³ m ≥ log N / 3` for `a = max {N^{-1/3}, ν} ≤ 1`, `m = log (2/a)` (the corresponding source passage: `u³ log (2/u)` is
increasing on `(0, 1)`). -/
theorem log_div_three_le_mul_aParam_cube_mParam {N : ℕ} (hN : 1 ≤ N) {ν : ℝ}
    (ha1 : aParam N ν ≤ 1) :
    Real.log N / 3 ≤ N * aParam N ν ^ 3 * mParam N ν := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set a₀ : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ)) with ha₀
  have ha₀0 : 0 < a₀ := Real.rpow_pos_of_pos hN0 _
  set a := aParam N ν with ha
  have haa : a₀ ≤ a := le_max_left _ _
  have ha0 : 0 < a := ha₀0.trans_le haa
  set r := a / a₀ with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ ha₀0]; linarith
  have hNa₀ : (N : ℝ) * a₀ ^ 3 = 1 := by
    rw [ha₀, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num [Real.rpow_neg_one]
    field_simp
  have hNa : (N : ℝ) * a ^ 3 = r ^ 3 := by
    have : a = a₀ * r := by rw [hr]; field_simp
    rw [this, mul_pow, ← mul_assoc, hNa₀, one_mul]
  have hm : mParam N ν = Real.log (2 / a) := rfl
  have hmlog2 : Real.log 2 ≤ mParam N ν := by
    rw [hm]; exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ha0]; linarith)
  have hl2 : (1 : ℝ) / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogN : Real.log N / 3 ≤ mParam N ν + Real.log r := by
    have e : Real.log (2 / a₀) = Real.log 2 + Real.log N / 3 := by
      rw [ha₀, Real.rpow_neg hN0.le, div_inv_eq_mul, Real.log_mul (by norm_num)
        (Real.rpow_pos_of_pos hN0 _).ne', Real.log_rpow hN0]
      ring
    have e2 : Real.log (2 / a₀) = mParam N ν + Real.log r := by
      rw [hm, hr, ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  have hlr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hcube : 3 * (r - 1) ≤ r ^ 3 - 1 := by nlinarith [sq_nonneg (r - 1)]
  have hm0 : 0 ≤ mParam N ν := by linarith
  rw [hNa]
  nlinarith [mul_le_mul_of_nonneg_right hcube hm0, mul_le_mul_of_nonneg_left hmlog2
    (by linarith : (0 : ℝ) ≤ 3 * (r - 1))]

/-- The deterministic space-time mesh of the corresponding source passage: times in `[0, T]` including `t = 0`, each
`s ∈ [0, T]` preceded by a mesh time within `N^{-12}`; points of `[−N², N²]³` within coordinate
distance `N^{-12}` of a mesh point; polynomial cardinality `≤ 64 (T + 2) N^{54}`. -/
theorem exists_noclip_mesh {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (Tm : Finset ℝ) (Xm : Finset Space), 0 ∈ Tm ∧ (∀ t ∈ Tm, t ∈ Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, ∃ t ∈ Tm, t ≤ s ∧ s - t ≤ 1 / (N : ℝ) ^ 12) ∧
      (∀ y : Space, (∀ k, |y k| ≤ (N : ℝ) ^ 2) → ∃ x ∈ Xm, ∀ k, |y k - x k| ≤ 1 / (N : ℝ) ^ 12) ∧
      (Tm.card : ℝ) * Xm.card ≤ 64 * (T + 2) * (N : ℝ) ^ 54 := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ : (0 : ℝ) < 1 / (N : ℝ) ^ 12 := by positivity
  obtain ⟨Tm, hTI, hT0, hTy, hTc⟩ := exists_preceding_grid hT hδ
  obtain ⟨Xm, hXy, hXc⟩ := exists_space_mesh (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2) hδ
  refine ⟨Tm, Xm, hT0, hTI, hTy, hXy, ?_⟩
  have h1 : (Tm.card : ℝ) ≤ (T + 2) * (N : ℝ) ^ 12 := by
    have e : (T - 0) / (1 / (N : ℝ) ^ 12) + 2 = T * (N : ℝ) ^ 12 + 2 := by
      rw [sub_zero, one_div, div_inv_eq_mul]
    have hp : (1 : ℝ) ≤ (N : ℝ) ^ 12 := one_le_pow₀ hN0
    rw [e] at hTc; nlinarith
  have h2 : (Xm.card : ℝ) ≤ 64 * (N : ℝ) ^ 42 := by
    have e : 2 * (N : ℝ) ^ 2 / (1 / (N : ℝ) ^ 12) + 2 = 2 * (N : ℝ) ^ 14 + 2 := by
      field_simp
    have hp : (1 : ℝ) ≤ (N : ℝ) ^ 14 := one_le_pow₀ hN0
    have h4 : 2 * (N : ℝ) ^ 14 + 2 ≤ 4 * (N : ℝ) ^ 14 := by linarith
    calc (Xm.card : ℝ) ≤ (2 * (N : ℝ) ^ 14 + 2) ^ 3 := by rw [← e]; exact hXc
      _ ≤ (4 * (N : ℝ) ^ 14) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
      _ = 64 * (N : ℝ) ^ 42 := by ring
  calc (Tm.card : ℝ) * Xm.card ≤ ((T + 2) * (N : ℝ) ^ 12) * (64 * (N : ℝ) ^ 42) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = 64 * (T + 2) * (N : ℝ) ^ 54 := by ring

set_option maxHeartbeats 1600000 in
/-- **`rec_point_tail` on the mesh** (the corresponding source passage): eq:pointtail applied to each component on the
deterministic space-time mesh of gap `N^{-12}` in `[0, T] × [−N², N²]³` (with `t = 0` a mesh time
and every `s ∈ [0, T]` preceded by a mesh time) has total probability at most `N^{-8}` for all
large `N`; the exponent `R N a³ m²/8` dominates `log N` since `N a³ m ≥ log N / 3` and `m → ∞`.
The mesh depends only on `N` and `T`. -/
theorem rec_point_tail_mesh {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {T : ℝ} (hT : 0 < T) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ A : ℝ, 0 < A ∧
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
    ∃ N0 : ℕ, ∀ N, N0 ≤ N →
    ∃ (Tm : Finset ℝ) (Xm : Finset Space), 0 ∈ Tm ∧ (∀ t ∈ Tm, t ∈ Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, ∃ t ∈ Tm, t ≤ s ∧ s - t ≤ 1 / (N : ℝ) ^ 12) ∧
      (∀ y : Space, (∀ k, |y k| ≤ (N : ℝ) ^ 2) → ∃ x ∈ Xm, ∀ k, |y k - x k| ≤ 1 / (N : ℝ) ^ 12) ∧
      (Tm.card : ℝ) * Xm.card ≤ 64 * (T + 2) * (N : ℝ) ^ 54 ∧
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift ψ ξ (aParam N (ν N)) (bParam A N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ = volume.withDensity fun y =>
          ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
        P {ω | ∃ t ∈ Tm, ∃ x ∈ Xm, ∃ ℓ : Fin 3, bParam A N (ν N) t / 4 <
            |(N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ (aParam N (ν N)) x ℓ ((Y t ω).1 j) -
              coulombField f t x ℓ|} ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 8) := by
  obtain ⟨L₀, hL₀⟩ := rec_point_tail hf₀ hf hfs hφ hT
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨A, hA0, C_T, hC_T, htail⟩ := hL₀ L hL
  obtain ⟨C_T', hC_T', hprep⟩ := prep_parameters A T
  refine ⟨A, hA0, max C_T C_T', le_max_of_le_left hC_T, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨c, hc, hwin'⟩ := hwin
  obtain ⟨N0, hN0⟩ := htail ν hpos hν0 ⟨c, lt_of_le_of_lt (le_max_left _ _) hc, hwin'⟩
  obtain ⟨-, -, -, hbasic⟩ := hprep ν hpos hν0 ⟨c, lt_of_le_of_lt (le_max_right _ _) hc, hwin'⟩
  have hΓ := tendsto_gammaN_atTop hpos hν0 (by linarith [le_max_left C_T C_T']) hwin'
  have hm := (tendsto_mParam_atTop hpos hν0).2
  set c₁ := Real.log (768 * (T + 2)) with hc₁
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hbasic.and ((hΓ.eventually_ge_atTop 0).and
    ((hm.eventually_ge_atTop (24 * (62 + |c₁|))).and (eventually_ge_atTop 3))))
  refine ⟨max N0 N1, fun N hN => ?_⟩
  obtain ⟨⟨ha0, ha1, -, hν1, hm1, -⟩, hΓN, hmbig, hN3⟩ := hN1 N (le_of_max_le_right hN)
  have hN1' : 1 ≤ N := by omega
  obtain ⟨Tm, Xm, hT0, hTI, hTy, hXy, hcard⟩ := exists_noclip_mesh hT.le hN1'
  refine ⟨Tm, Xm, hT0, hTI, hTy, hXy, hcard, ?_⟩
  intro Ω mΩ P _ ℱ W W' hW' hae ψ ξ hψ hξ η χ p hη hη2 hχ hχ2 hp Y₀ hY₀ τ Y hY hτ hYU hlaw
  have hνN : 0 < ν N := hpos N hN1'
  have hR1 : 1 ≤ RParam N (ν N) := by unfold RParam; exact Real.one_le_exp (by positivity)
  set a := aParam N (ν N) with ha
  set m := mParam N (ν N) with hmdef
  set R := RParam N (ν N) with hRdef
  set E8 := 4 * Real.exp (-(1 / 8 * R * N * a ^ 3 * m ^ 2)) with hE8
  set S : ℝ → Space → Fin 3 → Set Ω := fun t x ℓ => {ω | bParam A N (ν N) t / 4 <
      |(N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ ((Y t ω).1 j) - coulombField f t x ℓ|}
    with hS
  have hpt : ∀ t ∈ Tm, ∀ x ℓ, P (S t x ℓ) ≤ ENNReal.ofReal E8 := fun t ht x ℓ =>
    hN0 N (le_of_max_le_left hN) P ℱ hW' hae hψ hξ hη hη2 hχ hχ2 hp hY₀ hY hτ hYU hlaw t
      (hTI t ht) x ℓ
  have hE80 : 0 ≤ E8 := by positivity
  -- the real bound
  have hreal : (Tm.card : ℝ) * Xm.card * 3 * E8 ≤ 1 / (N : ℝ) ^ 8 := by
    have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hlogN : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have hNam := log_div_three_le_mul_aParam_cube_mParam hN1' (ν := ν N) ha1.le
    have hm0 : 0 ≤ m := by linarith
    have hΘ : m * Real.log N / 24 ≤ 1 / 8 * R * N * a ^ 3 * m ^ 2 := by
      have h1 : m * (Real.log N / 3) ≤ m * (N * a ^ 3 * m) := mul_le_mul_of_nonneg_left hNam hm0
      have h2 : 0 ≤ (R - 1) * (N * a ^ 3 * m ^ 2) := by
        have : 0 ≤ (N : ℝ) * a ^ 3 * m ^ 2 := by positivity
        exact mul_nonneg (by linarith) this
      nlinarith
    have hc₁ : 62 * Real.log N + c₁ ≤ m * Real.log N / 24 := by
      have h1 : 24 * (62 + |c₁|) * Real.log N ≤ m * Real.log N :=
        mul_le_mul_of_nonneg_right hmbig (by linarith)
      have h2 : |c₁| ≤ |c₁| * Real.log N := le_mul_of_one_le_right (abs_nonneg _) hlogN
      have h3 : c₁ ≤ |c₁| := le_abs_self _
      nlinarith
    have hexp : Real.exp (-(1 / 8 * R * N * a ^ 3 * m ^ 2)) ≤
        Real.exp (-(62 * Real.log N + c₁)) := Real.exp_le_exp.2 (by linarith)
    have hN62 : Real.exp (62 * Real.log N) = (N : ℝ) ^ 62 := by
      rw [show (62 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 62) by
        rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    have hT2 : 0 < T + 2 := by linarith
    have hc₁e : Real.exp c₁ = 768 * (T + 2) := Real.exp_log (by positivity)
    have hval : Real.exp (-(62 * Real.log N + c₁)) = 1 / ((N : ℝ) ^ 62 * (768 * (T + 2))) := by
      rw [Real.exp_neg, Real.exp_add, hN62, hc₁e, one_div]
    rw [hval] at hexp
    have hcard0 : 0 ≤ (Tm.card : ℝ) * Xm.card := by positivity
    calc (Tm.card : ℝ) * Xm.card * 3 * E8
        = ((Tm.card : ℝ) * Xm.card) * (12 * Real.exp (-(1 / 8 * R * N * a ^ 3 * m ^ 2))) := by
          rw [hE8]; ring
      _ ≤ (64 * (T + 2) * (N : ℝ) ^ 54) * (12 * (1 / ((N : ℝ) ^ 62 * (768 * (T + 2))))) := by
          gcongr
      _ = 1 / (N : ℝ) ^ 8 := by field_simp; ring
  have hsub : {ω | ∃ t ∈ Tm, ∃ x ∈ Xm, ∃ ℓ : Fin 3, bParam A N (ν N) t / 4 <
      |(N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ ((Y t ω).1 j) - coulombField f t x ℓ|} ⊆
      ⋃ t ∈ Tm, ⋃ x ∈ Xm, ⋃ ℓ : Fin 3, S t x ℓ := by
    intro ω hω
    obtain ⟨t, ht, x, hx, ℓ, h⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨t, ht, x, hx, ℓ, h⟩
  calc P _ ≤ P (⋃ t ∈ Tm, ⋃ x ∈ Xm, ⋃ ℓ : Fin 3, S t x ℓ) := measure_mono hsub
    _ ≤ ∑ t ∈ Tm, P (⋃ x ∈ Xm, ⋃ ℓ : Fin 3, S t x ℓ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Tm, ∑ x ∈ Xm, ∑ ℓ : Fin 3, P (S t x ℓ) := by
      refine Finset.sum_le_sum fun t _ => (measure_biUnion_finset_le _ _).trans ?_
      exact Finset.sum_le_sum fun x _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ t ∈ Tm, ∑ x ∈ Xm, ∑ ℓ : Fin 3, ENNReal.ofReal E8 :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun ℓ _ => hpt t ht x ℓ
    _ = ENNReal.ofReal ((Tm.card : ℝ) * Xm.card * 3 * E8) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Tm.card : ℝ) * Xm.card * 3),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Tm.card : ℝ) * Xm.card),
        ENNReal.ofReal_mul (Nat.cast_nonneg _ : (0 : ℝ) ≤ (Tm.card : ℝ)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, Nat.cast_ofNat]
      ring
    _ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 8) := ENNReal.ofReal_le_ofReal hreal


end TerminalFieldCoulomb.Hierarchy
