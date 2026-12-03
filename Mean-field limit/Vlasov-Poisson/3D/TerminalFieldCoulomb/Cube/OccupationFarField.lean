import Mathlib
import TerminalFieldCoulomb.Cube.OccupationEnergyEvent
import TerminalFieldCoulomb.Cube.OccupationTransition
import TerminalFieldCoulomb.Hierarchy.JLimitPresGrad

/-!
# Far field of `A_{s,t}` on the bounded-energy event (the corresponding source passage, route note A104)

On `𝓔_N`, for `‖x‖` large, `A_{s,t}(x) = (1/N) Σ_i occU(Z_i(s))` is small: `occU` is the expectation
of `θ_a(x - Y_t)` over the independent Brownian space, the support of `θ_a` forces `‖x - Y_t‖ ≤ a`,
and pathwise `‖Y_t - y‖ ≤ (t-s)(‖v‖ + (t-s) M) + ∫ₛᵗ ‖w_r - w_s‖ dr`.  The integral is controlled by
Markov's inequality and the Gaussian moment `lintegral_noise_cube_le`.

* `occ_pres_pos_bound`: the pathwise position increment bound;
* `occ_noise_integral_tail`: `P'(∫ₛᵗ ‖w_r - w_s‖ dr > ρ) ≤ T (5 + 1728 T²)/ρ`;
* `occ_far_st_single`, `occ_far_st`: the bound on `occU` and on `A_{s,t}`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Existence

/-- **Pathwise position increment** of the prescribed flow for a bounded field. -/
theorem occ_pres_pos_bound {E : ℝ → Space → Space} {w : ℝ → Space} (hE : IsLipSpaceField E)
    (hw : Continuous w) {M : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) {s t : ℝ} (hst : s ≤ t) (z : Phase) :
    ‖(presFlow E w s z t).pos - z.pos‖ ≤
      (t - s) * (‖z.vel‖ + (t - s) * M) + ∫ r in s..t, ‖w r - w s‖ := by
  have hc := continuous_presFlow hE hw s z
  have hcU : Continuous fun τ => (presFlow E w s z τ).vel := continuous_vel.comp hc
  have hcw : Continuous fun τ => ‖w τ - w s‖ := (hw.sub continuous_const).norm
  have e : (presFlow E w s z t).pos - z.pos = ∫ r in s..t, (presFlow E w s z r).vel := by
    rw [(presFlow_integral hE hw s z t).1]; abel
  have hf : ∀ r ∈ Icc s t, ‖(presFlow E w s z r).vel‖ ≤
      ‖z.vel‖ + (t - s) * M + ‖w r - w s‖ := by
    intro r hr
    have h1 := norm_presFlow_vel_sub_le hE hw hM s z r
    have h2 : |r - s| * M ≤ (t - s) * M := by
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
      rw [abs_of_nonneg (by linarith [hr.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) hM0
    have := norm_le_insert' ((presFlow E w s z r).vel) z.vel
    linarith
  have hfi : IntervalIntegrable (fun r => ‖z.vel‖ + (t - s) * M + ‖w r - w s‖) volume s t :=
    (continuous_const.add hcw).intervalIntegrable _ _
  rw [e]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
  refine (intervalIntegral.integral_mono_on hst (hcU.norm.intervalIntegrable _ _) hfi hf).trans ?_
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hcw.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]

/-- **Markov bound for the integrated Brownian increment**: for a measurable continuous-path
version `gp` of the noise, `P'(∫ₛᵗ ‖w_r - w_s‖ dr > ρ) ≤ T(5 + 1728T²)/ρ` when `t - s ≤ T`,
uniformly in `ν ∈ [0,1]`. -/
theorem occ_noise_integral_tail {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) {gp : Ω' → C(ℝ, Space)} (hgp : Measurable gp)
    (hgpe : ∀ᵐ ω ∂P', ⇑(gp ω) = noisePath B' ν ω) {s t T : ℝ} (hst : s ≤ t) (htT : t - s ≤ T)
    {ρ : ℝ} (hρ : 0 < ρ) :
    P' {ω | ρ < ∫ r in s..t, ‖gp ω r - gp ω s‖} ≤ ENNReal.ofReal (T * (5 + 1728 * T ^ 2) / ρ) := by
  have hT : 0 ≤ T := by linarith
  set F : ℝ × Ω' → ℝ≥0∞ := fun p => ENNReal.ofReal ‖gp p.2 p.1 - gp p.2 s‖ with hF
  have hu : Measurable (uncurry fun (r : ℝ) (ω : Ω') => ‖gp ω r - gp ω s‖) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) (fun r => ?_)
    · exact ((gp ω).continuous.sub continuous_const).norm
    · exact (((continuous_eval_const r).measurable.comp hgp).sub
        ((continuous_eval_const s).measurable.comp hgp)).norm
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hu
  set Gl : Ω' → ℝ≥0∞ := fun ω => ∫⁻ r in Ioc s t, F (r, ω) with hGl
  have hGlm : Measurable Gl := hFm.lintegral_prod_left'
  -- the first moment
  have hmom : ∀ r ∈ Ioc s t, ∫⁻ ω, F (r, ω) ∂P' ≤ ENNReal.ofReal (5 + 1728 * T ^ 2) := by
    intro r hr
    have hcube := hB.lintegral_noise_cube_le hν (T := T) (s := s) (t := r)
      (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]) (A := 0) (κ := 1)
      le_rfl zero_le_one
    have hae : ∀ᵐ ω ∂P', F (r, ω) ≤ 1 + ENNReal.ofReal
        ((0 + 1 * ‖noisePath B' ν ω r - noisePath B' ν ω s‖) ^ 3) := by
      filter_upwards [hgpe] with ω hω
      simp only [hF]
      rw [show gp ω r = noisePath B' ν ω r from by rw [← hω],
        show gp ω s = noisePath B' ν ω s from by rw [← hω]]
      set g := ‖noisePath B' ν ω r - noisePath B' ν ω s‖
      have hg : 0 ≤ g := norm_nonneg _
      have : g ≤ 1 + g ^ 3 := by
        rcases le_total g 1 with h | h
        · have := pow_nonneg hg 3; linarith
        · have : g ≤ g ^ 3 := by nlinarith [sq_nonneg g, sq_nonneg (g - 1)]
          linarith
      calc ENNReal.ofReal g ≤ ENNReal.ofReal (1 + g ^ 3) := ENNReal.ofReal_le_ofReal this
        _ = 1 + ENNReal.ofReal ((0 + 1 * g) ^ 3) := by
          rw [ENNReal.ofReal_add zero_le_one (pow_nonneg hg 3)]; simp
    calc ∫⁻ ω, F (r, ω) ∂P' ≤ ∫⁻ ω, (1 + ENNReal.ofReal
          ((0 + 1 * ‖noisePath B' ν ω r - noisePath B' ν ω s‖) ^ 3)) ∂P' := lintegral_mono_ae hae
      _ = 1 + ∫⁻ ω, ENNReal.ofReal
          ((0 + 1 * ‖noisePath B' ν ω r - noisePath B' ν ω s‖) ^ 3) ∂P' := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ 1 + ENNReal.ofReal (4 * 0 ^ 3 + 4 + 1728 * 1 ^ 4 * T ^ 2) := by gcongr
      _ = ENNReal.ofReal (5 + 1728 * T ^ 2) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          congr 1; ring
  have hS : {ω | ρ < ∫ r in s..t, ‖gp ω r - gp ω s‖} ⊆ {ω | ENNReal.ofReal ρ ≤ Gl ω} := by
    intro ω hω
    have hint : IntegrableOn (fun r => ‖gp ω r - gp ω s‖) (Ioc s t) :=
      (((gp ω).continuous.sub continuous_const).norm).integrableOn_Ioc
    have e : Gl ω = ENNReal.ofReal (∫ r in Ioc s t, ‖gp ω r - gp ω s‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun r => norm_nonneg _)]
    have hω' : ρ < ∫ r in s..t, ‖gp ω r - gp ω s‖ := hω
    show ENNReal.ofReal ρ ≤ Gl ω
    rw [e, ← intervalIntegral.integral_of_le hst]
    exact ENNReal.ofReal_le_ofReal hω'.le
  have hmark := mul_meas_ge_le_lintegral₀ hGlm.aemeasurable (ENNReal.ofReal ρ) (μ := P')
  have hswap : ∫⁻ ω, Gl ω ∂P' = ∫⁻ r in Ioc s t, ∫⁻ ω, F (r, ω) ∂P' := by
    simp only [hGl]
    exact lintegral_lintegral_swap (f := fun ω r => F (r, ω))
      ((hFm.comp measurable_swap).aemeasurable)
  have hI : ∫⁻ ω, Gl ω ∂P' ≤ ENNReal.ofReal (5 + 1728 * T ^ 2) * ENNReal.ofReal (t - s) := by
    rw [hswap]
    calc ∫⁻ r in Ioc s t, ∫⁻ ω, F (r, ω) ∂P' ≤ ∫⁻ r in Ioc s t, ENNReal.ofReal (5 + 1728 * T ^ 2) :=
          setLIntegral_mono' measurableSet_Ioc hmom
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]
  have hfin : ENNReal.ofReal ρ * P' {ω | ρ < ∫ r in s..t, ‖gp ω r - gp ω s‖} ≤
      ENNReal.ofReal ((5 + 1728 * T ^ 2) * T) := by
    calc _ ≤ ENNReal.ofReal ρ * P' {ω | ENNReal.ofReal ρ ≤ Gl ω} := by gcongr
      _ ≤ ∫⁻ ω, Gl ω ∂P' := hmark
      _ ≤ ENNReal.ofReal (5 + 1728 * T ^ 2) * ENNReal.ofReal (t - s) := hI
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htT (by positivity))
  have hρ' : ENNReal.ofReal ρ ≠ 0 := by simpa using hρ
  rw [show T * (5 + 1728 * T ^ 2) / ρ = (5 + 1728 * T ^ 2) * T / ρ by ring,
    ENNReal.ofReal_div_of_pos hρ]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hρ') (Or.inl ENNReal.ofReal_ne_top)).2
    (by rw [mul_comm]; exact hfin)

/-- Measurability of `ω ↦ ∫ₛᵗ ‖w_r(ω) - w_s(ω)‖ dr` for a measurable path family. -/
theorem occ_noise_integral_measurable {Ω' : Type*} [MeasurableSpace Ω'] {gp : Ω' → C(ℝ, Space)}
    (hgp : Measurable gp) (s t : ℝ) :
    Measurable fun ω => ∫ r in s..t, ‖gp ω r - gp ω s‖ := by
  have hu : Measurable (uncurry fun (r : ℝ) (ω : Ω') => ‖gp ω r - gp ω s‖) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) (fun r => ?_)
    · exact ((gp ω).continuous.sub continuous_const).norm
    · exact (((continuous_eval_const r).measurable.comp hgp).sub
        ((continuous_eval_const s).measurable.comp hgp)).norm
  have h := (hu.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc s t))).measurable
  simp only [intervalIntegral]
  exact (h.sub (hu.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc t s))).measurable)

/-- **Far field of `occU` for one particle**: if `‖z.pos‖, ‖z.vel‖ ≤ Cp`, `‖E‖ ≤ M`, `t - s ≤ T` and
`ρ + a + Cp + T (Cp + T M) < ‖x‖`, then `occU ≤ (C0/a³) · T(5 + 1728T²)/ρ`. -/
theorem occ_far_st_single {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {M : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) {θ : Space → ℝ} (hθ : IsRadialMollifier θ) {C0 : ℝ}
    (hθC : ∀ y, θ y ≤ C0) {a : ℝ} (ha : 0 < a) {s t T : ℝ} (hst : s ≤ t) (htT : t - s ≤ T)
    {Cp : ℝ} (z : Phase1) (hzp : ‖z.1‖ ≤ Cp) (hzv : ‖z.2‖ ≤ Cp) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Space} (hx : ρ + a + (Cp + T * (Cp + T * M)) < ‖x‖) :
    occU P' B' ν E s t θ a x z ≤ C0 / a ^ 3 * (T * (5 + 1728 * T ^ 2) / ρ) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P') hB.1 hB.ae_continuous ν
  have hT : 0 ≤ T := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hCp : 0 ≤ Cp := (norm_nonneg _).trans hzp
  have hC0 : 0 ≤ C0 := (hθ.nonneg 0).trans (hθC 0)
  set S : Set Ω' := {ω | ρ < ∫ r in s..t, ‖gp ω r - gp ω s‖} with hSdef
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (occ_noise_integral_measurable hgp s t)
  have hSP := occ_noise_integral_tail P' B' hB hν hgp hgpe hst htT hρ
  unfold occU
  rw [presTransition_eq_gp hgpe]
  have hpt : ∀ ω, mollScale θ a (x - (presFlow E (gp ω) s (WithLp.toLp 2 z) t).pos) ≤
      S.indicator (fun _ => C0 / a ^ 3) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      simp only [mollScale]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hθC _) (by positivity)
    · rw [Set.indicator_of_notMem hω]
      have hω' : ∫ r in s..t, ‖gp ω r - gp ω s‖ ≤ ρ := not_lt.1 hω
      have hb := occ_pres_pos_bound hE (gp ω).continuous hM hst (WithLp.toLp 2 z)
      have hv : ‖Phase.vel (WithLp.toLp 2 z)‖ ≤ Cp := hzv
      have hpz : ‖Phase.pos (WithLp.toLp 2 z)‖ ≤ Cp := hzp
      have h1 : (t - s) * (‖Phase.vel (WithLp.toLp 2 z)‖ + (t - s) * M) ≤ T * (Cp + T * M) := by
        have hts : 0 ≤ t - s := by linarith
        have : ‖Phase.vel (WithLp.toLp 2 z)‖ + (t - s) * M ≤ Cp + T * M := by
          have := mul_le_mul_of_nonneg_right htT hM0
          linarith
        calc _ ≤ (t - s) * (Cp + T * M) := mul_le_mul_of_nonneg_left this hts
          _ ≤ T * (Cp + T * M) := mul_le_mul_of_nonneg_right htT (by positivity)
      have hpos : ‖(presFlow E (gp ω) s (WithLp.toLp 2 z) t).pos‖ ≤ ρ + (Cp + T * (Cp + T * M)) := by
        have := norm_le_insert' (presFlow E (gp ω) s (WithLp.toLp 2 z) t).pos
          (Phase.pos (WithLp.toLp 2 z))
        linarith
      exact (occ_mollScale_eq_zero hθ ha hpos (by linarith)).le
  have hint : Integrable (S.indicator fun _ => C0 / a ^ 3) P' :=
    (integrable_const (C0 / a ^ 3)).indicator hSm
  have hnn : ∀ ω, 0 ≤ mollScale θ a (x - (presFlow E (gp ω) s (WithLp.toLp 2 z) t).pos) :=
    fun ω => hθ.mollScale_nonneg ha _
  calc ∫ ω, mollScale θ a (x - (presFlow E (gp ω) s (WithLp.toLp 2 z) t).pos) ∂P'
      ≤ ∫ ω, S.indicator (fun _ => C0 / a ^ 3) ω ∂P' :=
        integral_mono_of_nonneg (Eventually.of_forall hnn) hint (Eventually.of_forall hpt)
    _ = P'.real S * (C0 / a ^ 3) := by rw [integral_indicator_const _ hSm, smul_eq_mul]
    _ ≤ (T * (5 + 1728 * T ^ 2) / ρ) * (C0 / a ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSP).trans (ENNReal.toReal_ofReal (by positivity)).le
    _ = _ := by ring

/-- **Far field of `A_{s,t}` on `𝓔_N`, general radius** (the corresponding source passage): on the bounded-energy event,
for `ρ + a + C_T√N (1 + T) + T² M < ‖x‖`, `A_{s,t}(x) ≤ (C0/a³) · T(5 + 1728T²)/ρ`. -/
theorem occ_far_st {Ω : Type*} {N : ℕ} (hN : 1 ≤ N) {T CT : ℝ} {Y : ℝ → Ω → PS N} {ω : Ω}
    (hω : ω ∈ occEnergyEvent N T CT Y) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {M : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) {θ : Space → ℝ} (hθ : IsRadialMollifier θ) {C0 : ℝ}
    (hθC : ∀ y, θ y ≤ C0) {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Space}
    (hx : ρ + a + (CT * Real.sqrt N + T * (CT * Real.sqrt N + T * M)) < ‖x‖) :
    (1 / (N : ℝ)) * ∑ i : Fin N, occU P' B' ν E s t θ a x ((Y s ω).1 i, (Y s ω).2 i) ≤
      C0 / a ^ 3 * (T * (5 + 1728 * T ^ 2) / ρ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
  have hone : ∀ i : Fin N, occU P' B' ν E s t θ a x ((Y s ω).1 i, (Y s ω).2 i) ≤
      C0 / a ^ 3 * (T * (5 + 1728 * T ^ 2) / ρ) := by
    intro i
    have h := hω s hsT i
    have hp : ‖(Y s ω).1 i‖ ≤ CT * Real.sqrt N := by linarith [norm_nonneg ((Y s ω).2 i)]
    have hv : ‖(Y s ω).2 i‖ ≤ CT * Real.sqrt N := by linarith [norm_nonneg ((Y s ω).1 i)]
    have htsT : t - s ≤ T := by linarith
    exact occ_far_st_single P' B' hB hν hE hM hθ hθC ha hst htsT
      (Cp := CT * Real.sqrt N) ((Y s ω).1 i, (Y s ω).2 i) hp hv hρ hx
  calc (1 / (N : ℝ)) * ∑ i : Fin N, occU P' B' ν E s t θ a x ((Y s ω).1 i, (Y s ω).2 i)
      ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, C0 / a ^ 3 * (T * (5 + 1728 * T ^ 2) / ρ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hone i) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div, inv_mul_cancel₀ hN0.ne', one_mul]

/-- **Far field of `A_{s,t}`, eventually** (the corresponding source passage, `|x| > R_N = N²`, `a⁻³ ≤ N`, `a ≤ 1`): for every
`ε > 0` there is `N₁` (depending on `θ`-bound `C0`, `T`, `M`, `C_T`, `ε` only) such that for `N ≥ N₁`
and every configuration in `𝓔_N`, `A_{s,t}(x) ≤ ε` for all `‖x‖ > N²`, all `0 ≤ s ≤ t ≤ T`. -/
theorem occ_far_st_eventually {C0 T M CT : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hC0 : 0 ≤ C0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → 1 ≤ N → ∀ a : ℝ, 0 < a → a ≤ 1 → (a ^ 3)⁻¹ ≤ N →
      ∀ {Ω : Type*} {Y : ℝ → Ω → PS N} {ω : Ω}, ω ∈ occEnergyEvent N T CT Y →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (B' : ℝ≥0 → Ω' → Space), IsBrownian3 P' B' → ∀ {ν : ℝ}, ν ∈ Icc (0 : ℝ) 1 →
      ∀ {E : ℝ → Space → Space}, IsLipSpaceField E → (∀ r x, ‖E r x‖ ≤ M) →
      ∀ {θ : Space → ℝ}, IsRadialMollifier θ → (∀ y, θ y ≤ C0) →
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : Space, (N : ℝ) ^ 2 < ‖x‖ →
        (1 / (N : ℝ)) * ∑ i : Fin N, occU P' B' ν E s t θ a x ((Y s ω).1 i, (Y s ω).2 i) ≤ ε := by
  obtain ⟨N2, hN2⟩ := occ_sqrt_lt_sq (2 * CT * (1 + T) + 2 * T ^ 2 * M + 1)
  set K : ℝ := T * (5 + 1728 * T ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max N2 (max 1 ⌈2 * C0 * K / ε⌉₊), fun N hN hN1 a ha ha1 haN {Ω} Y ω hω Ω' _ P' _ B' hB ν hν E
    hE hM' θ hθ hθC s t hs hst htT x hx => ?_⟩
  have hN2' : N2 ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : ⌈2 * C0 * K / ε⌉₊ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsq : 1 ≤ Real.sqrt N := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  have hdet := hN2 N hN2'
  set Cn : ℝ := CT * Real.sqrt N with hCn
  set D : ℝ := Cn + T * (Cn + T * M) with hD
  have hDle : 2 * (D + 1) < (N : ℝ) ^ 2 := by
    have hM1 : T ^ 2 * M ≤ T ^ 2 * M * Real.sqrt N := le_mul_of_one_le_right (by positivity) hsq
    have : D = CT * Real.sqrt N * (1 + T) + T ^ 2 * M := by rw [hD, hCn]; ring
    nlinarith
  set ρ : ℝ := (N : ℝ) ^ 2 / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hx' : ρ + a + D < ‖x‖ := by linarith
  have hmain := occ_far_st hN1 hω P' B' hB hν hE hM' hθ hθC ha hs hst htT hρ0 hx'
  refine hmain.trans ?_
  have hCa : C0 / a ^ 3 ≤ C0 * N := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left haN hC0
  have hnum : 0 ≤ K / ρ := by positivity
  have hKρ : K / ρ = 2 * K / (N : ℝ) ^ 2 := by rw [hρ]; field_simp
  calc C0 / a ^ 3 * (K / ρ) ≤ C0 * N * (K / ρ) := mul_le_mul_of_nonneg_right hCa hnum
    _ = 2 * C0 * K / N := by rw [hKρ]; field_simp
    _ ≤ ε := by
      rw [div_le_iff₀ hN0]
      have : 2 * C0 * K / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN3)
      rw [div_le_iff₀ hε] at this
      linarith

end TerminalFieldCoulomb.Cube
