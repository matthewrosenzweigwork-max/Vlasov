import Mathlib
import TerminalFieldCoulomb.Cube.VolterraNodeAux
import TerminalFieldCoulomb.Cube.VolterraAllT
import TerminalFieldCoulomb.Cube.MeshResidual
import TerminalFieldCoulomb.Cube.OccupationPathwise
import TerminalFieldCoulomb.Cube.SignedDTail
import TerminalFieldCoulomb.Cube.VolterraAbsorption
import TerminalFieldCoulomb.Existence.StandardLaunchExists

/-!
# The `cube_volterra` (the corresponding source passage)

Source (the corresponding source passage): "Minkowski and (cube:operator) therefore give for `t ∈ 𝒯_N`
`‖D_t‖_p ≤ C_T(r e^{6J/p} + N⁻³ + p a²) + C_T p ∫₀ᵗ (t-s)‖D_s‖_p ds`. … Thus (cube:volterra)
holds for every `t`, with an added `O(N⁻¹⁰)`."

`cube_volterra` assembles the pathwise estimate `cube_volterra_path_all_t` on the good event
`𝓔_N ∩ (occupation-exceptional event)ᶜ ∩ (mesh-residual event)ᶜ` (intersected with the null set
off which `τ = ⊤` and the integrated equation hold), with one mesh time `t₀ ≤ t` of the
occupation mesh `M N` serving the mesh residual (`9 r` on `B_{N²}`), the exceptional measure
(`N⁻³⁰`) and the far-field tail (`c N⁻³`, at `t₀`).  The auxiliary Brownian motion in the
representation is the noise of particle `0` of a standard launch (`exists_standardLaunch`), so
the statement assumes none.

Data: `a = aC`, `b = bC`, `ν = ν N`, `R = RParam`, `ψ = selfConv φ` in the clip,
`E = clampField 1 f T`, `φ` a radial mollifier supported in `B_{1/2}` (such a `φ` exists:
`exists_radialMollifier_half`), `J = Jc N = log N`, `r = rC`.  The bound holds simultaneously for
all `p ≥ 6` (the source's `p = max (2, J^{2/3})` is eventually `≥ 6`, `cube_p_ge_six`) and all
`t ∈ [0, T]`, in the additive form consumed by `volterra_sup_bound_cube`:

`‖D_t‖_p ≤ K₁ (r e^{6J/p} + N⁻³ + p a²) + K₂ N⁻¹⁰ + K p ∫₀ᵗ (t-s) ‖D_s‖_p ds`,

with `K₁, K, K₂` fixed before `ν`, `𝓕` and `N`.  The exceptional-time term
`C_T p t a⁻³ b N⁻³⁰` is absorbed into `p a²` (`a⁻³ ≤ N`, `b ≤ 1`), the mesh error
`C_L a⁻³ (C_E √N + 1)(t - t₀)` is the `K₂ N⁻¹⁰` term, and the `a²` inside the Volterra integral
contributes `C_T (T²/2) p a²`.  The failure probability is the sum of the three source bounds:
`P(𝓔_Nᶜ) ≤ e^{-c_T N/ν}`, the occupation bound `C_P N¹¹⁰ e^{-c_p N a³}` and the mesh-residual bound
`C · 81 |M| N³⁶ e^{16R - ϑ r}` with `|M| ≤ C_M N²⁰`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential
  TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed

universe u

/-- **`cube_volterra`** (the corresponding source passage), see the module docstring. -/
theorem cube_volterra {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx → ∀ {T : ℝ}, 0 < T →
    ∃ K₁ K K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K ∧ 0 ≤ K₂ ∧ ∃ cT CP cp CM : ℝ, 0 < cT ∧ 0 < cp ∧
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
      (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
      (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in 𝓕,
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
      P {ω | ¬ ∀ p : ℝ, 6 ≤ p → ∀ t ∈ Icc (0 : ℝ) T,
          eLpNorm (cubeSignedD φ (aC N (ν N)) N (Y t ω).1 (spatialDensity f t))
              (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal
              (K₁ * (rC N (ν N) * Real.exp (6 * Jc N / p) + ((N : ℝ) ^ 3)⁻¹ +
                  p * aC N (ν N) ^ 2) + K₂ * ((N : ℝ) ^ 10)⁻¹ +
                K * p * ∫ s in (0 : ℝ)..t, (t - s) *
                  (eLpNorm (cubeSignedD φ (aC N (ν N)) N (Y s ω).1 (spatialDensity f s))
                    (ENNReal.ofReal p) volume).toReal)} ≤
        ENNReal.ofReal (Real.exp (-(cT * N / ν N))) +
          ENNReal.ofReal (CP * (N : ℝ) ^ 110 * Real.exp (-(cp * N * aC N (ν N) ^ 3))) +
          ENNReal.ofReal (C * (81 * (CM * (N : ℝ) ^ 20) * (N : ℝ) ^ 36) *
            Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N))) := by
  -- the auxiliary Brownian motion of the representation
  obtain ⟨Ω₁, m₁, P₁, hP₁, X₀₁, V₀₁, W₁, hL₁std⟩ := exists_standardLaunch hf₀ 1
  have hBm := IsStandardLaunch.isBrownian3 hL₁std 0
  obtain ⟨Lo, hLo⟩ := cube_occupation.{u, 0} hf₀ hφ
  obtain ⟨Lm, hLm⟩ := cube_mesh_residual.{0, u} hf₀ hf hfs
  refine ⟨max Lo Lm, fun Lx hLx T hT => ?_⟩
  obtain ⟨DE, hE, ⟨BE, -, hDE⟩, ⟨ME, -, hEM⟩, -⟩ := vpField_isC1SpaceField hT.le hf hfs
  obtain ⟨C₁, -, CE, cT, CP, cp, CM, hcT, hcp, M, hM, hocc⟩ :=
    hLo Lx ((le_max_left _ _).trans hLx) hT ME
  obtain ⟨CT, hCT, CL, hCL, hall⟩ := cube_volterra_path_all_t.{0} hf hfs hφ hφs hξ T C₁
  obtain ⟨c, hc, htail⟩ := eLpNorm_tail_cubeSignedD_event_le.{u} hf hfs hφ T CE
  set CE' : ℝ := max CE 0 with hCE'
  have hCE'0 : 0 ≤ CE' := le_max_right _ _
  refine ⟨90 + c + CT * T + CT * (T ^ 2 / 2), CT, CL * (CE' + 1), by positivity, hCT,
    by positivity, cT, CP, cp, CM, hcT, hcp, ?_⟩
  intro ν 𝓕 hpos h𝓕 hL hcond
  have hψ : IsRadialMollifier (selfConv φ) :=
    isRadialMollifier_selfConv hφ.smooth hφ.radial hφ.nonneg hφ.integral_eq_one hφs
  obtain ⟨C, hC0, hmesh⟩ := hLm Lx ((le_max_right _ _).trans hLx) hpos h𝓕 hL hcond hT hψ hφ
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hocc hpos h𝓕 hL hcond, hmesh, htail.filter_mono h𝓕,
    mesh_scalars_eventually hpos h𝓕 hL hcond zero_le_one,
    cube_aC_inv_cube_le hpos h𝓕 hL hcond] with N hoN hmN htN hsc haN
  obtain ⟨hN1, ha, ha1, hb, hb1, -, hr0, -⟩ := hsc
  intro Ω mΩ P _ ℱ W hW Y₀ hY₀ τ Y hY hτ hYU χ η pm hη hη2 hχ hχ2 hlaw
  have haN' : (aC N (ν N) ^ 3)⁻¹ ≤ N := by rw [← inv_pow]; exact haN
  obtain ⟨hEc, hOcc⟩ := hoN hN1 P ℱ (W := W) hW (Filter.Eventually.of_forall fun _ _ => rfl)
    hψ hξ hE hEM hDE hη hη2 hχ hχ2 hY₀ hY hτ hYU hlaw
  have hOcc' := hOcc P₁ (W₁ 0) hBm
  have hMes := hmN (M N) (hM N hN1).2.2.1 hW hξ hY₀ hY hτ hYU hη hη2 hχ hχ2 hlaw P₁ (W₁ 0) hBm
  have hcard : C * (81 * ((M N).card : ℝ) * (N : ℝ) ^ 36) *
        Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N)) ≤
      C * (81 * (CM * (N : ℝ) ^ 20) * (N : ℝ) ^ 36) *
        Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N)) := by
    have h1 := (hM N hN1).2.2.2.2
    gcongr
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hEc hOcc'))
    (hMes.trans (ENNReal.ofReal_le_ofReal hcard))))
  filter_upwards [hτ, hY.eq] with ω hτω hEq hbad
  by_contra hn
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at hn
  obtain ⟨⟨hωE', hωO⟩, hωM⟩ := hn
  have hωE : ω ∈ occEnergyEvent N T CE Y := by
    by_contra h
    exact hωE' h
  apply hbad
  intro p hp t ht
  have hτt : ∀ s : ℝ, (s : WithTop ℝ) < τ ω := fun s => by
    rw [hτω]; exact WithTop.coe_lt_top s
  have hcont : ContinuousOn (fun s => Y s ω) (Icc 0 T) := hY.cont ω T hT.le (hτt T)
  obtain ⟨t₀, ht₀M, ht₀t, ht₀d⟩ := (hM N hN1).2.2.2.1 t ht
  have ht₀I : t₀ ∈ Icc 0 T := (hM N hN1).2.2.1 t₀ ht₀M
  -- the position equation and the velocity bound on `𝓔_N`
  have hpe : ∀ u ∈ Icc (0 : ℝ) T, ∀ i,
      (Y u ω).1 i = (Y₀ ω).1 i + ∫ s in Icc 0 u, (Y s ω).2 i := fun u hu i => by
    obtain ⟨hint, heq⟩ := hEq u hu.1 (hτt u)
    exact occ_pos_eq (b := auxDrift (selfConv φ) ξ (aC N (ν N)) (fun _ => bC N (ν N))
      (clampField 1 f T) N) (fun _ _ => rfl) hint heq i
  have hvel : ∀ i, ∀ s ∈ Icc (0 : ℝ) T, ‖(Y s ω).2 i‖ ≤ CE' * Real.sqrt N := fun i s hs => by
    have h1 := hωE s hs i
    have h2 : CE * Real.sqrt N ≤ CE' * Real.sqrt N :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    linarith [norm_nonneg ((Y s ω).1 i)]
  have hδx : ∀ j, ‖(Y t ω).1 j - (Y t₀ ω).1 j‖ ≤ CE' * Real.sqrt N * (t - t₀) := fun j =>
    norm_pos_sub_le_of_integral_eq hcont ht₀I.1 ht₀t ht.2 j (hvel j) (hpe t ht j)
      (hpe t₀ ht₀I j)
  have hd0 : 0 ≤ t - t₀ := sub_nonneg.2 ht₀t
  -- the pathwise estimate at the mesh time `t₀ ≤ t`
  have hmain := hall P₁ (W₁ 0) hBm (ν N) (aC N (ν N)) ha ha1.le (bC N (ν N)) hb N
    (fun s => Y s ω) hcont p (by linarith) t₀ t ht₀I.1 ht₀t ht.2 (CE' * Real.sqrt N * (t - t₀))
    (by positivity) hδx ((N : ℝ) ^ 2) (9 * rC N (ν N)) (((N : ℝ) ^ 30)⁻¹)
    (fun x hx => by
      by_contra hlt
      exact hωM ⟨t₀, ht₀M, x, hx, not_le.1 hlt⟩)
    ((occ_hdelta_of_not_mem (G := occEnergyEvent N T CE Y) (M := {t₀})
      (δ := ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹))
      (bad := fun ω s => ∃ x : Space,
        2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
          occU P₁ (W₁ 0) (ν N) (clampField 1 f T) s t₀ φ (aC N (ν N)) x ((Y s ω).1 i, (Y s ω).2 i) ∨
        2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
          occU P₁ (W₁ 0) (ν N) (clampField 1 f T) s s φ (aC N (ν N)) x ((Y s ω).1 i, (Y s ω).2 i))
      hωE (by
        rintro ⟨-, t', ht', hlt⟩
        rw [Finset.mem_singleton] at ht'
        subst ht'
        exact hωO ⟨hωE, t', ht₀M, hlt⟩) t₀ (Finset.mem_singleton_self _)).2)
  have htl := htN (aC N (ν N)) ha Y ω hωE t₀ ht₀I p hp
  have hball := volume_closedBall_sq_rpow_le hN1 (by linarith : (1 : ℝ) ≤ p)
  -- real bookkeeping
  set a := aC N (ν N) with ha_def
  set b := bC N (ν N) with hb_def
  set r := rC N (ν N) with hr_def
  set e := Real.exp (6 * Jc N / p) with he_def
  set u : ℝ → ℝ := fun s => (eLpNorm (cubeSignedD φ a N (Y s ω).1 (spatialDensity f s))
    (ENNReal.ofReal p) volume).toReal with hu_def
  have hp0 : 0 ≤ p := by linarith
  have hu0 : ∀ s, 0 ≤ u s := fun s => ENNReal.toReal_nonneg
  have hui : IntervalIntegrable u volume 0 t :=
    intervalIntegrable_toReal_eLpNorm_cubeSignedD hf hfs hφ ha hcont (by linarith) ht.1 ht.2
  set I : ℝ := ∫ s in (0 : ℝ)..t, (t - s) * u s with hI_def
  have hsplit : ∫ s in (0 : ℝ)..t, (t - s) * (u s + a ^ 2) = I + a ^ 2 * (t ^ 2 / 2) := by
    have h1 : IntervalIntegrable (fun s => (t - s) * u s) volume 0 t :=
      hui.continuousOn_mul (by fun_prop)
    have h2 : IntervalIntegrable (fun s => (t - s) * a ^ 2) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ => (t - s) * a ^ 2).intervalIntegrable _ _
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
    simp
    ring
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun s hs =>
    mul_nonneg (by linarith [hs.2]) (hu0 s)
  have hx1 : 0 ≤ 5 * e * (√3 * (9 * r)) := by positivity
  have hx2 : 0 ≤ c * ((N : ℝ) ^ 3)⁻¹ := by positivity
  have hx3 : 0 ≤ CT * p * t * (a ^ 3)⁻¹ * b * ((N : ℝ) ^ 30)⁻¹ := by
    have := ht.1; positivity
  have hx4 : 0 ≤ CL * (a ^ 3)⁻¹ * (CE' * Real.sqrt N * (t - t₀) + (t - t₀)) := by positivity
  have hx5 : 0 ≤ CT * p * ∫ s in (0 : ℝ)..t, (t - s) * (u s + a ^ 2) := by
    rw [hsplit]; have := ht.1; positivity
  have hfin : eLpNorm (cubeSignedD φ a N (Y t ω).1 (spatialDensity f t)) (ENNReal.ofReal p)
      volume ≤ ENNReal.ofReal (5 * e * (√3 * (9 * r)) + c * ((N : ℝ) ^ 3)⁻¹ +
        CT * p * t * (a ^ 3)⁻¹ * b * ((N : ℝ) ^ 30)⁻¹ +
        CL * (a ^ 3)⁻¹ * (CE' * Real.sqrt N * (t - t₀) + (t - t₀)) +
        CT * p * ∫ s in (0 : ℝ)..t, (t - s) * (u s + a ^ 2)) := by
    rw [ENNReal.ofReal_add (by positivity) hx5, ENNReal.ofReal_add (by positivity) hx4,
      ENNReal.ofReal_add (by positivity) hx3, ENNReal.ofReal_add hx1 hx2,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 5 * e),
      ENNReal.ofReal_mul (by have := ht.1; positivity : 0 ≤ CT * p * t * (a ^ 3)⁻¹ * b)]
    refine hmain.trans ?_
    gcongr
  refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the scalar inequality
  have f1 : 5 * e * (√3 * (9 * r)) ≤ 90 * (r * e) := by
    have h3 : √3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : 0 ≤ r * e := by positivity
    nlinarith
  have f3 := exc_term_le hN1 hCT hp0 ht.1 ht.2 ha ha1.le haN' hb hb1
  have f4 := mesh_term_le hN1 hCL hCE'0 ha haN' ht₀t ht₀d
  have f5 : CT * p * ∫ s in (0 : ℝ)..t, (t - s) * (u s + a ^ 2) ≤
      CT * p * I + CT * (T ^ 2 / 2) * (p * a ^ 2) := by
    rw [hsplit]
    have ht2 : t ^ 2 / 2 ≤ T ^ 2 / 2 := by
      have := pow_le_pow_left₀ ht.1 ht.2 2
      linarith
    have hc0 : 0 ≤ CT * p * a ^ 2 := by positivity
    calc CT * p * (I + a ^ 2 * (t ^ 2 / 2)) = CT * p * I + CT * p * a ^ 2 * (t ^ 2 / 2) := by
          ring
      _ ≤ CT * p * I + CT * p * a ^ 2 * (T ^ 2 / 2) := by
          have := mul_le_mul_of_nonneg_left ht2 hc0
          linarith only [this]
      _ = CT * p * I + CT * (T ^ 2 / 2) * (p * a ^ 2) := by ring
  have hrest : 0 ≤ 90 * ((N : ℝ) ^ 3)⁻¹ + 90 * (p * a ^ 2) + c * (r * e) + c * (p * a ^ 2) +
      CT * T * (r * e) + CT * T * ((N : ℝ) ^ 3)⁻¹ +
      CT * (T ^ 2 / 2) * (r * e + ((N : ℝ) ^ 3)⁻¹) := by positivity
  have hK : (90 + c + CT * T + CT * (T ^ 2 / 2)) * (r * e + ((N : ℝ) ^ 3)⁻¹ + p * a ^ 2) =
      90 * (r * e) + c * ((N : ℝ) ^ 3)⁻¹ + CT * T * (p * a ^ 2) +
        CT * (T ^ 2 / 2) * (p * a ^ 2) +
        (90 * ((N : ℝ) ^ 3)⁻¹ + 90 * (p * a ^ 2) + c * (r * e) + c * (p * a ^ 2) +
          CT * T * (r * e) + CT * T * ((N : ℝ) ^ 3)⁻¹ +
          CT * (T ^ 2 / 2) * (r * e + ((N : ℝ) ^ 3)⁻¹)) := by ring
  have hre : r * Real.exp (6 * Jc N / p) = r * e := rfl
  rw [hre, hK]
  linarith only [f1, f3, f4, f5, hrest]

end TerminalFieldCoulomb.Cube
