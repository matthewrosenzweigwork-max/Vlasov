import Mathlib
import TerminalFieldCoulomb.Cube.MeshResidualLip
import TerminalFieldCoulomb.Cube.ResidualUniform
import TerminalFieldCoulomb.Cube.Parameters
import TerminalFieldCoulomb.Cube.CubeAbsorbedScalars
import TerminalFieldCoulomb.Cube.OccupationNet
import TerminalFieldCoulomb.Cube.OccupationBad

/-!
# `cube_mesh_residual` (supporting estimate; source the corresponding source passage)

Source (the corresponding source passage): "Apply (cube:residual) simultaneously for `t ∈ 𝒯_N` and a mesh of gap `N⁻¹⁰` in
`B_{R_N}`.  Its number of points, with the three components, is polynomial in `N`, and
`e^{L/16} ≫ J`.  Both the field and its signed response are Lipschitz in `x` with deterministic
polynomial bounds. ...  Consequently outside an event of probability `o(1)` the vector norm of the
residual in (cube:residual) is at most `C r` for all `t ∈ 𝒯_N`, `|x| ≤ R_N`."

* `cube_mesh_residual`: for every deterministic finite set `M ⊆ [0,T]` of times (in particular the
  mesh exported by `cube_occupation`; only `M ⊆ [0,T]` and `card M` enter), the event that some
  `t ∈ M`, `‖x‖ ≤ N²` has `‖residual(t, x)‖ > 9 r` has probability at most
  `C · 81 |M| N³⁶ · e^{16R - ϑ r}`, with `R = RParam N (ν N)` and `C` the `t`-uniform constant of
  `cube_residual_uniform`.  The three components, the `N⁻¹⁰`-net of `B_{N²}` and the mesh are
  handled by the union bound; the passage from the net to every `x` uses `residual_lip_x`
  (field `C a⁻³`, response integrand `C a⁻⁴`, `a⁻¹ ≤ N^{1/3}`, `N⁻¹⁰` gap).
* `cube_mesh_residual_small`: for meshes with `|M_N| ≤ C_M N²⁰` the bound is `o(1)` along `𝓕`
  (`R/(ϑ r) → 0`, `ϑ r / log N → ∞`, `cube_parameters`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u v


theorem mesh_scalars_eventually {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {CL : ℝ} (hCL : 0 ≤ CL) :
    ∀ᶠ N in 𝓕, 1 ≤ N ∧ 0 < aC N (ν N) ∧ aC N (ν N) < 1 ∧ 0 < bC N (ν N) ∧ bC N (ν N) ≤ 1 ∧
      1 ≤ RParam N (ν N) ∧ 0 < rC N (ν N) ∧
      CL * (aC N (ν N) ^ 4)⁻¹ * (((N : ℝ) ^ 10)⁻¹) ≤ rC N (ν N) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in 𝓕, CL + 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    (hn.eventually (eventually_ge_atTop (CL + 1))).filter_mono h𝓕
  filter_upwards [cube_parameters_eventually hpos h𝓕 hL hcond,
    cube_absorbed_scalars_eventually hpos h𝓕 hL hcond 0, hbig] with N hp hsc hb
  obtain ⟨hLp, -, ha, ha1, -, hν1, -, -, -, hainv, -, -, -, hbν, hγ, hRP, -⟩ := hp
  obtain ⟨hN1, -, -, -, -, -, -, hbpos, -, -, -⟩ := hsc
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  set n : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) with hn_def
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hN3 : (N : ℝ) = n ^ 3 := by
    rw [hn_def, ← Real.rpow_natCast, ← Real.rpow_mul hNp.le]; norm_num
  have hbound : bC N (ν N) ≤ 1 := by
    have h1 : bC N (ν N) ^ 2 ≤ 1 := hbν.trans hν1
    nlinarith [hbpos]
  have hr1 : 1 ≤ RParam N (ν N) := by rw [hRP]; exact Real.one_le_exp (by linarith)
  have hHc : Hc N = n⁻¹ := by
    unfold Hc; rw [Real.rpow_neg hNp.le]
  have hrC : Hc N ≤ rC N (ν N) := by
    unfold rC
    calc Hc N = Hc N * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by
          rw [hHc]; positivity)
  have ha4 : (aC N (ν N) ^ 4)⁻¹ ≤ n ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hainv 4
  refine ⟨hN1, ha, ha1, hbpos, hbound, hr1, rC_pos hN1, ?_⟩
  refine le_trans ?_ hrC
  rw [hHc, hN3, ← pow_mul]
  have h1 : CL * (aC N (ν N) ^ 4)⁻¹ ≤ CL * n ^ 4 := mul_le_mul_of_nonneg_left ha4 hCL
  calc CL * (aC N (ν N) ^ 4)⁻¹ * ((n ^ (3 * 10))⁻¹) ≤ CL * n ^ 4 * ((n ^ (3 * 10))⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ n⁻¹ := by
        have : CL * n ^ 4 * (n ^ (3 * 10))⁻¹ = CL * (n ^ 26)⁻¹ := by
          field_simp
        rw [this, mul_inv_le_iff₀ (pow_pos hn0 26)]
        have e : n⁻¹ * n ^ 26 = n ^ 25 := by field_simp
        rw [e]
        have h25 : n ≤ n ^ 25 := by
          calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ 25 := pow_le_pow_right₀ hn1 (by norm_num)
        linarith



/-- Polynomial prefactors cost nothing (the corresponding source passage): `K N^k e^{16R - ϑ r} → 0` for `R = RParam`,
`ϑ r = e^{L/16}`, from `R/(ϑ r) → 0` and `ϑ r / J → ∞`. -/
theorem mesh_rate_tendsto {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    (K : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ => K * (N : ℝ) ^ k *
      Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N))) 𝓕 (𝓝 0) := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := cube_parameters_limits hpos h𝓕 hL hcond
  set x : ℕ → ℝ := fun N => thetaC N (ν N) * rC N (ν N) with hx
  set R : ℕ → ℝ := fun N => RParam N (ν N) with hR
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hxJ : Tendsto (fun N => x N / Jc N) 𝓕 atTop := h5
  have hxinf : Tendsto x 𝓕 atTop := by
    have := hxJ.atTop_mul_atTop₀ hJ
    refine this.congr' ?_
    filter_upwards [hJ.eventually (eventually_gt_atTop 0)] with N hN
    field_simp
  have hJx : Tendsto (fun N => Jc N / x N) 𝓕 (𝓝 0) := by
    have := hxJ.inv_tendsto_atTop
    refine this.congr fun N => ?_
    simp [inv_div]
  have hRx : Tendsto (fun N => R N / x N) 𝓕 (𝓝 0) := h6
  have hfac : Tendsto (fun N => 1 - (k : ℝ) * (Jc N / x N) - 16 * (R N / x N)) 𝓕 (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hJx.const_mul (k : ℝ))).sub
      (hRx.const_mul 16)
    simpa using this
  have hbig : Tendsto (fun N => x N * (1 - (k : ℝ) * (Jc N / x N) - 16 * (R N / x N))) 𝓕 atTop :=
    hxinf.atTop_mul_pos one_pos hfac
  have hexp : Tendsto (fun N => (k : ℝ) * Jc N + 16 * R N - x N) 𝓕 atBot := by
    have := tendsto_neg_atTop_atBot.comp hbig
    refine this.congr' ?_
    filter_upwards [hxinf.eventually (eventually_gt_atTop 0)] with N hN
    simp only [Function.comp]
    field_simp
    ring
  have h1 := Real.tendsto_exp_atBot.comp hexp
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp h𝓕 |>.eventually_gt_atTop 0 |>.mono
      fun N h => h, Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N hN hN1
  simp only [Function.comp]
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNe : (N : ℝ) ^ k = Real.exp ((k : ℝ) * Jc N) := by
    unfold Jc
    rw [mul_comm, Real.exp_mul, Real.exp_log hNp, Real.rpow_natCast]
  rw [mul_assoc, hNe, ← Real.exp_add]
  simp only [hR, hx]
  congr 2
  ring


theorem norm_euclid3_le_sum (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ≤ ∑ i, |v i| := by
  calc ‖v‖ = ‖∑ i, EuclideanSpace.single i (v i)‖ := by
        congr 1; ext j; simp
    _ ≤ ∑ i, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ = ∑ i, |v i| := by simp

/-- The `N⁻¹⁰`-net of `B_{N²}` has at most `27 N³⁶` points. -/
theorem mesh_net_card (N : ℕ) (hN : 1 ≤ N) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 3)), (F.card : ℝ) ≤ 27 * (N : ℝ) ^ 36 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ (N : ℝ) ^ 2 → ∃ y ∈ F, ‖x - y‖ ≤ ((N : ℝ) ^ 10)⁻¹ := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨F, hc, hF⟩ := occ_exists_net (R := (N : ℝ) ^ 2) (δ := ((N : ℝ) ^ 10)⁻¹) (by positivity)
  refine ⟨F, ?_, hF⟩
  have e : (N : ℝ) ^ 2 / ((N : ℝ) ^ 10)⁻¹ = ((N ^ 12 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [e, Nat.ceil_natCast] at hc
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast hN)
  have h2 : (2 * ((N ^ 12 : ℕ) : ℝ) + 1) ≤ 3 * (N : ℝ) ^ 12 := by push_cast; linarith
  refine hc.trans ?_
  calc (2 * ((N ^ 12 : ℕ) : ℝ) + 1) ^ 3 ≤ (3 * (N : ℝ) ^ 12) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2 3
    _ = _ := by ring

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`cube_mesh_residual`** (the corresponding source passage): the residual bound of `cube_residual_uniform` holds
simultaneously for the times of an arbitrary deterministic finite mesh `M ⊆ [0,T]`, all `x` in the
ball `B_{N²}` (`R_N = N²`) and the three components.  Binders and premises are those of
`cube_residual_uniform` with `R = RParam N (ν N)`; `C` is chosen before `N` (it is the
constant of `cube_residual_uniform`).  The vector norm of the residual is at most `9 r`
(`C r` in the source), except on an event of probability at most
`C · 81 |M| N³⁶ e^{16R - ϑ r}`. -/
theorem cube_mesh_residual {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx →
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
    (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
    (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ {T : ℝ}, 0 < T →
    ∀ {ψ φ : Space → ℝ}, IsRadialMollifier ψ → IsRadialMollifier φ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in 𝓕, ∀ (M : Finset ℝ), (∀ t ∈ M, t ∈ Icc 0 T) →
    ∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (auxDrift ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N) (noiseVec N (ν N))
      Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N)
    {χ η : ℝ → ℝ} {p : ℝ} (hη : IsExcessCut η Lx) (hη2 : ContDiff ℝ 2 η)
    (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η (RParam N (ν N)) p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm),
      P {ω | ∃ t ∈ M, ∃ x : Space, ‖x‖ ≤ (N : ℝ) ^ 2 ∧ 9 * rC N (ν N) <
        ‖(WithLp.toLp 2 fun ℓ : Fin 3 =>
          ((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ (aC N (ν N)) x ℓ ((Y t ω).1 j) -
              ∫ z, f t z * testH φ (aC N (ν N)) x ℓ z) -
            ∫ s in (0 : ℝ)..t, rieszT P₂ Bm (ν N) (clampField 1 f T) φ (aC N (ν N)) s t N
              (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
              (fun i => clipTerm ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N s
                (Y s ω).1 i) x ℓ : EuclideanSpace ℝ (Fin 3))‖} ≤
        ENNReal.ofReal (C * (81 * (M.card : ℝ) * (N : ℝ) ^ 36) *
          Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N))) := by
  obtain ⟨L₁, h₁⟩ := cube_residual_uniform.{u, v} hf₀ hf hfs
  refine ⟨L₁, fun Lx hLx ν 𝓕 hpos h𝓕 hL hcond T hT ψ φ hψ hφ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h₁ Lx hLx hpos h𝓕 hL hcond hT hψ hφ
  obtain ⟨CL, hCL0, hCL⟩ := residual_lip_x.{u} hf hfs hT.le hφ hψ
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, mesh_scalars_eventually hpos h𝓕 hL hcond hCL0] with N hN hsc
  obtain ⟨hN1, ha, ha1, hb, hb1, hR1, hr0, hLr⟩ := hsc
  intro M hM Ω mΩ P ℱ _ W hW ξ hξ Y₀ hY₀ τ Y hY hτ hYU χ η p hη hη2 hχ hχ2 hlaw Ω₂ _ P₂ _ Bm hBm
  obtain ⟨F, hFcard, hF⟩ := mesh_net_card N hN1
  set a := aC N (ν N) with ha_def
  set r := rC N (ν N) with hr_def
  set ε : ℝ := C * Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N)) with hε
  set Rs : ℝ → ℝ → Space → Fin 3 → Ω → ℝ := fun t _ x ℓ ω =>
    ((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ ((Y t ω).1 j) -
        ∫ z, f t z * testH φ a x ℓ z) -
      ∫ s in (0 : ℝ)..t, rieszT P₂ Bm (ν N) (clampField 1 f T) φ a s t N
        (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
        (fun i => clipTerm ψ ξ a (fun _ => bC N (ν N)) (clampField 1 f T) N s (Y s ω).1 i) x ℓ
    with hRs
  have hnull : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Icc 0 T) :=
    occ_sde_ae_continuousOn hY hτ hT.le
  set S : Finset (ℝ × Space × Fin 3) := M ×ˢ (F ×ˢ (Finset.univ : Finset (Fin 3))) with hS
  have hsub : {ω | ∃ t ∈ M, ∃ x : Space, ‖x‖ ≤ (N : ℝ) ^ 2 ∧ 9 * r <
        ‖(WithLp.toLp 2 fun ℓ : Fin 3 => Rs t t x ℓ ω : EuclideanSpace ℝ (Fin 3))‖} ⊆
      {ω | ¬ ContinuousOn (fun s => Y s ω) (Icc 0 T)} ∪
        ⋃ q ∈ S, {ω | 2 * r < |Rs q.1 q.1 q.2.1 q.2.2 ω|} := by
    intro ω hω
    by_cases hcont : ContinuousOn (fun s => Y s ω) (Icc 0 T)
    · right
      obtain ⟨t, htM, x, hx, hlt⟩ := hω
      obtain ⟨y, hyF, hxy⟩ := hF x hx
      by_contra hno
      simp only [mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at hno
      have hnet : ∀ ℓ, |Rs t t y ℓ ω| ≤ 2 * r := fun ℓ =>
        hno (t, y, ℓ) (by simp [hS, htM, hyF]) 
      have htT := hM t htM
      have hcl : ContinuousOn (fun s => Y s ω) (Icc 0 t) :=
        hcont.mono (Icc_subset_Icc_right htT.2)
      have hvec : ∀ ℓ, |Rs t t x ℓ ω| ≤ 3 * r := fun ℓ => by
        have hl := hCL hξ P₂ Bm hBm (ν N) ha ha1.le hb hb1 hN1 htT (fun j => (Y t ω).1 j)
          (fun s => Y s ω) hcl x y ℓ
        have h1 : CL * (a ^ 4)⁻¹ * ‖x - y‖ ≤ r := by
          refine le_trans ?_ hLr
          exact mul_le_mul_of_nonneg_left hxy (by positivity)
        have h2 : |Rs t t x ℓ ω - Rs t t y ℓ ω| ≤ r := hl.trans h1
        calc |Rs t t x ℓ ω| = |(Rs t t x ℓ ω - Rs t t y ℓ ω) + Rs t t y ℓ ω| := by ring_nf
          _ ≤ |Rs t t x ℓ ω - Rs t t y ℓ ω| + |Rs t t y ℓ ω| := abs_add_le _ _
          _ ≤ 3 * r := by linarith [hnet ℓ]
      have hn := norm_euclid3_le_sum (WithLp.toLp 2 fun ℓ : Fin 3 => Rs t t x ℓ ω)
      have : ∑ ℓ : Fin 3, |(WithLp.toLp 2 fun ℓ : Fin 3 => Rs t t x ℓ ω : EuclideanSpace ℝ (Fin 3)) ℓ|
          ≤ 9 * r := by
        calc _ ≤ ∑ _ℓ : Fin 3, 3 * r := Finset.sum_le_sum fun ℓ _ => hvec ℓ
          _ = 9 * r := by simp; ring
      linarith
    · left; exact hcont
  have hbd : ∀ q ∈ S, P {ω | 2 * r < |Rs q.1 q.1 q.2.1 q.2.2 ω|} ≤ ENNReal.ofReal ε := by
    intro q hq
    simp only [hS, Finset.mem_product, Finset.mem_univ, and_true] at hq
    exact hN (hM q.1 hq.1) hW hξ hY₀ hY hτ hYU hη hη2 hχ hχ2 hR1 hlaw P₂ Bm hBm q.2.1 q.2.2
  have hcardS : (S.card : ℝ) ≤ 81 * (M.card : ℝ) * (N : ℝ) ^ 36 := by
    simp only [hS, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    have : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hFcard this]
  have hε0 : 0 ≤ ε := by positivity
  calc _ ≤ P ({ω | ¬ ContinuousOn (fun s => Y s ω) (Icc 0 T)} ∪
        ⋃ q ∈ S, {ω | 2 * r < |Rs q.1 q.1 q.2.1 q.2.2 ω|}) := measure_mono hsub
    _ ≤ P {ω | ¬ ContinuousOn (fun s => Y s ω) (Icc 0 T)} +
        P (⋃ q ∈ S, {ω | 2 * r < |Rs q.1 q.1 q.2.1 q.2.2 ω|}) := measure_union_le _ _
    _ ≤ 0 + ∑ q ∈ S, P {ω | 2 * r < |Rs q.1 q.1 q.2.1 q.2.2 ω|} := by
        gcongr
        · exact (ae_iff.1 hnull).le
        · exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ S, ENNReal.ofReal ε := by
        rw [zero_add]; exact Finset.sum_le_sum hbd
    _ = ENNReal.ofReal ((S.card : ℝ) * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (S.card : ℝ) * ε ≤ (81 * (M.card : ℝ) * (N : ℝ) ^ 36) * ε :=
              mul_le_mul_of_nonneg_right hcardS hε0
          _ = _ := by simp only [hε]; ring

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`cube_mesh_residual` is `o(1)`** (the corresponding source passage: "outside an event of probability `o(1)`"): for a
deterministic mesh family `M N ⊆ [0,T]` with `|M N| ≤ C_M N²⁰` (as exported by `cube_occupation`:
gap `N⁻²⁰`, at most `C_M N²⁰` points; only these two properties enter), the failure probability
of `cube_mesh_residual` is bounded by `C · 81 C_M N⁵⁶ e^{16R - ϑ r}`, which tends to `0` along `𝓕`. -/
theorem cube_mesh_residual_small {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx →
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
    (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
    (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ {T : ℝ}, 0 < T →
    ∀ {ψ φ : Space → ℝ}, IsRadialMollifier ψ → IsRadialMollifier φ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (CM : ℝ) (M : ℕ → Finset ℝ), (∀ N, ∀ t ∈ M N, t ∈ Icc 0 T) →
    (∀ N, ((M N).card : ℝ) ≤ CM * (N : ℝ) ^ 20) →
    Tendsto (fun N : ℕ => C * (81 * CM * (N : ℝ) ^ 56) *
      Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N))) 𝓕 (𝓝 0) ∧
    ∀ᶠ N in 𝓕,
    ∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (auxDrift ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N) (noiseVec N (ν N))
      Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N)
    {χ η : ℝ → ℝ} {p : ℝ} (hη : IsExcessCut η Lx) (hη2 : ContDiff ℝ 2 η)
    (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η (RParam N (ν N)) p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm),
      P {ω | ∃ t ∈ M N, ∃ x : Space, ‖x‖ ≤ (N : ℝ) ^ 2 ∧ 9 * rC N (ν N) <
        ‖(WithLp.toLp 2 fun ℓ : Fin 3 =>
          ((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ (aC N (ν N)) x ℓ ((Y t ω).1 j) -
              ∫ z, f t z * testH φ (aC N (ν N)) x ℓ z) -
            ∫ s in (0 : ℝ)..t, rieszT P₂ Bm (ν N) (clampField 1 f T) φ (aC N (ν N)) s t N
              (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
              (fun i => clipTerm ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N s
                (Y s ω).1 i) x ℓ : EuclideanSpace ℝ (Fin 3))‖} ≤
        ENNReal.ofReal (C * (81 * CM * (N : ℝ) ^ 56) *
          Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N))) := by
  obtain ⟨L₀, h⟩ := cube_mesh_residual.{u, v} hf₀ hf hfs
  refine ⟨L₀, fun Lx hLx ν 𝓕 hpos h𝓕 hL hcond T hT ψ φ hψ hφ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h Lx hLx hpos h𝓕 hL hcond hT hψ hφ
  refine ⟨C, hC0, fun CM M hM hcard => ⟨?_, ?_⟩⟩
  · have := mesh_rate_tendsto hpos h𝓕 hL hcond (C * 81 * CM) 56
    refine this.congr fun N => ?_
    ring
  · filter_upwards [hC] with N hN
    intro Ω mΩ P ℱ _ W hW ξ hξ Y₀ hY₀ τ Y hY hτ hYU χ η p hη hη2 hχ hχ2 hlaw Ω₂ _ P₂ _ Bm hBm
    refine (hN (M N) (hM N) hW hξ hY₀ hY hτ hYU hη hη2 hχ hχ2 hlaw P₂ Bm hBm).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have he : 0 ≤ Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N)) :=
      (Real.exp_pos _).le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 36 := by positivity
    have : 81 * ((M N).card : ℝ) * (N : ℝ) ^ 36 ≤ 81 * CM * (N : ℝ) ^ 56 := by
      calc 81 * ((M N).card : ℝ) * (N : ℝ) ^ 36 ≤ 81 * (CM * (N : ℝ) ^ 20) * (N : ℝ) ^ 36 := by
            gcongr; exact hcard N
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC0) he

end TerminalFieldCoulomb.Cube
