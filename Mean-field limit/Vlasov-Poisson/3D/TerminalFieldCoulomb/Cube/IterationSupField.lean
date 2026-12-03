import Mathlib
import TerminalFieldCoulomb.Cube.SignedEstimate
import TerminalFieldCoulomb.Cube.ParametersConsumers

/-!
# The clipped-argument estimate of `cube_iteration` (manuscript the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage--the corresponding source passage): "The control of the actual unclipped argument holds globally and at every
label by convolution Hölder,
`‖(K*ψ_a)*μ_s^x - E‖_∞ ≤ C a^{-3/p}‖D_s‖_p + C_T a² ≤ C_T r exp(7J/p + C_T √p) + C_T a²`.
Here `a^{-3/p} ≤ e^{J/p}` and `‖φ‖_{p/(p-1)}` is bounded independently of `p`.  Dividing the first
term by `b` gives at most `C_T q exp(-L/16 + (7 + C_v) J^{1/3})`", which tends to zero under
`cube:condition`; "the term `a²/b = qH` also vanishes".

The splitting of the field is that of `Cube/SignedIdentity.cube_signed_identity_field`:
`(K*ψ_a)*μ^x - E = φ_a * D_s + (K*ψ_a - K)*ρ_s` (so the far-field term is `pres_far_field`).

* `norm_phiConv_le`: `‖φ_a * D (z)‖ ≤ C_φ a^{-3/p} ‖D‖_p` (`C_φ = max 1 ‖φ‖_∞`), in `ℝ≥0∞`.
  Route note: this is the Hölder bound via Jensen against the probability density `φ_a`
  (`cube_signed_jensen`) and `φ_a ≤ a⁻³ C_φ`, which gives the same `a^{-3/p}` times a constant
  independent of `p` (`C_φ^{1/p} ≤ C_φ`), instead of the `L^{p'}` norm of `φ_a`.
* `cube_signed_sup_det`: `‖(K*ψ_a)*μ^x - E‖ ≤ C_φ a^{-3/p}‖D_s‖_p + C a²` for the source data
  (`C` from `pres_far_field`, before `a, s, N, x, p, z`).
* `cube_arg_over_b`: along `𝓕`, under `cube:condition` with threshold `16 (8 + C_v)`, if
  `‖D_s‖_p ≤ C_d r exp(6J/p + C_v √p)` then `‖arg‖ / b ≤ C₁ q exp(-L/16 + (7 + C_v) J^{1/3}) +
  C₂ (a²/b)`, and the bound tends to `0`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy
open TerminalFieldCoulomb.Prep

variable {φ ψ : Space → ℝ}

/-- `‖φ_a * D (z)‖ ≤ C_φ a^{-3/p} ‖D‖_p`, with `φ ≤ C_φ`, `1 ≤ C_φ`, `p ≥ 1`, `a > 0`. -/
theorem norm_phiConv_le (hφ : IsRadialMollifier φ) {Cφ : ℝ} (hC1 : 1 ≤ Cφ)
    (hCφ : ∀ x, φ x ≤ Cφ) {a : ℝ} (ha : 0 < a) {D : Space → Space}
    (hD : AEStronglyMeasurable D) {p : ℝ} (hp : 1 ≤ p) (z : Space) :
    ENNReal.ofReal ‖∫ y, mollScale φ a y • D (z - y)‖ ≤
      ENNReal.ofReal (Cφ * a ^ (-3 / p)) * eLpNorm D (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hp1 : 0 ≤ 1 / p := by positivity
  set m : ℝ := (a ^ 3)⁻¹ * Cφ with hm
  have hm0 : 0 ≤ m := by positivity
  have hfle : ∀ y, mollScale φ a y ≤ m := fun y => by
    unfold mollScale
    exact mul_le_mul_of_nonneg_left (hCφ _) (by positivity)
  set Λ : ℝ≥0∞ := ∫⁻ y, ‖D y‖ₑ ^ p with hΛ
  have hJ := cube_signed_jensen hφ ha hD hp z
  have hstep : ‖∫ y, mollScale φ a y • D (z - y)‖ₑ ^ p ≤ ENNReal.ofReal m * Λ := by
    refine hJ.trans ?_
    calc ∫⁻ y, ENNReal.ofReal (mollScale φ a y) * ‖D (z - y)‖ₑ ^ p
        ≤ ∫⁻ y, ENNReal.ofReal m * ‖D (z - y)‖ₑ ^ p :=
          lintegral_mono fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfle y)) _
      _ = ENNReal.ofReal m * ∫⁻ y, ‖D (z - y)‖ₑ ^ p :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal m * Λ := by
          rw [hΛ, lintegral_sub_left_eq_self (fun y => ‖D y‖ₑ ^ p) z]
  have h1 : ‖∫ y, mollScale φ a y • D (z - y)‖ₑ ≤ ENNReal.ofReal (m ^ (1 / p)) * Λ ^ (1 / p) := by
    have h2 := ENNReal.rpow_le_rpow hstep hp1
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.ofReal_rpow_of_nonneg hm0 hp1] at h2
    exact h2
  have hL : eLpNorm D (ENNReal.ofReal p) volume = Λ ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hD,
      ENNReal.toReal_ofReal hp0.le]
  have hmp : m ^ (1 / p) ≤ Cφ * a ^ (-3 / p) := by
    have ha3 : (a ^ 3)⁻¹ = a ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg ha.le]; congr 1; exact_mod_cast (Real.rpow_natCast a 3).symm
    rw [hm, Real.mul_rpow (by positivity) (by linarith), ha3, ← Real.rpow_mul ha.le,
      mul_comm Cφ, show -(3 : ℝ) * (1 / p) = -3 / p by ring]
    gcongr
    calc Cφ ^ (1 / p) ≤ Cφ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hC1 ((div_le_one hp0).2 hp)
      _ = Cφ := Real.rpow_one _
  rw [ofReal_norm, hL]
  refine h1.trans ?_
  gcongr

section Field

variable {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}

/-- **Deterministic sup-norm bound** (the corresponding source passage--the corresponding source passage), source data as in `cube_signed_estimate_det`:
`‖(K*ψ_a)*μ^x - E‖ ≤ C_φ a^{-3/p} ‖D_s‖_p + C a²`, with `C_φ` depending on `φ` only and `C` from
`pres_far_field`, both chosen before `a, s, N, x, p, z`. -/
theorem cube_signed_sup_det (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2))
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ Cφ C : ℝ, 1 ≤ Cφ ∧ 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ s ∈ Icc 0 T, ∀ (N : ℕ)
      (x : Existence.Cfg N) (p : ℝ), 1 ≤ p → ∀ z : Space,
      ENNReal.ofReal ‖empSmoothField (selfConv φ) a N x z - coulombField f s z‖ ≤
        ENNReal.ofReal (Cφ * a ^ (-3 / p)) *
          eLpNorm (cubeSignedD φ a N x (spatialDensity f s)) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (C * a ^ 2) := by
  have hψ : IsRadialMollifier (selfConv φ) :=
    isRadialMollifier_selfConv hφ.smooth hφ.radial hφ.nonneg hφ.integral_eq_one hφs
  obtain ⟨C, hC0, hC⟩ := Comparison.pres_far_field hψ hf hfs T
  have hφc : Continuous φ := hφ.smooth.continuous
  have hcs : HasCompactSupport φ :=
    (isCompact_closedBall (0 : Space) 1).of_isClosed_subset (isClosed_tsupport _)
      hφ.tsupport_subset
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hcs
  refine ⟨max 1 M, C, le_max_left _ _, hC0, fun a ha s hs N x p hp z => ?_⟩
  obtain ⟨M', hM'⟩ := exists_bound_spatialDensity_of_vp hf hfs hs
  set D := cubeSignedD φ a N x (spatialDensity f s) with hD
  have hDc : Continuous D := continuous_cubeSignedD hφ ha N x
    (integrable_spatialDensity_of_vp hf hfs hs)
  have hid := cube_signed_identity_field hφ (selfConv_apply φ) ha N x f s
    (integrable_spatialDensity_of_vp hf hfs hs) (Eventually.of_forall hM') z
  have hG := norm_phiConv_le hφ (le_max_left 1 M)
    (fun y => (le_abs_self _).trans ((by simpa using hM y : ‖φ y‖ ≤ M).trans (le_max_right _ _)))
    ha hDc.aestronglyMeasurable hp z
  have hfar := hC a ha s hs z
  rw [hid]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add hG (ENNReal.ofReal_le_ofReal hfar)

end Field

section Limit

variable {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} {ν : ℕ → ℝ} {𝓕 : Filter ℕ}

/-- **Division by `b`** (the corresponding source passage--the corresponding source passage).  Source data as in `cube_signed_sup_det`, parameters of
`cube_parameters` along `𝓕 ≤ atTop` (`L ≤ J^{3/4}` eventually), constants `C_d, C_v ≥ 0`, and
`cube:condition` with the source's threshold form `16 (8 + C_v) < c`.  There are constants
`C₁, C₂ ≥ 0` (depending on `φ, f, T, C_d` only) such that eventually along `𝓕`, for all
`s ∈ [0,T]`, all configurations `x` and all `z`, if `‖D_s‖_p ≤ C_d r exp(6J/p + C_v √p)` then
`‖(K*ψ_a)*μ^x(z) - E(z)‖ / b ≤ C₁ (q exp(-L/16 + (7 + C_v) J^{1/3})) + C₂ (a²/b)`;
and the bound `C₁ A_N + C₂ B_N` tends to `0` along `𝓕`. -/
theorem cube_arg_over_b (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2))
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T : ℝ)
    (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) {Cd Cv : ℝ} (hCd : 0 ≤ Cd) (hCv : 0 ≤ Cv)
    (hcond : ∃ c, 16 * (8 + Cv) < c ∧
      ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ᶠ N : ℕ in 𝓕, ∀ s ∈ Icc 0 T, ∀ x : Existence.Cfg N,
        eLpNorm (cubeSignedD φ (aC N (ν N)) N x (spatialDensity f s))
            (ENNReal.ofReal (pC N)) volume ≤
          ENNReal.ofReal (Cd * rC N (ν N) * Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N))) →
        ∀ z : Space,
          ‖empSmoothField (selfConv φ) (aC N (ν N)) N x z - coulombField f s z‖ / bC N (ν N) ≤
            C₁ * ((qC N : ℝ) * Real.exp (-(Lc N (ν N) / 16) + (7 + Cv) * Jc N ^ (1 / 3 : ℝ))) +
              C₂ * (aC N (ν N) ^ 2 / bC N (ν N))) ∧
      Tendsto (fun N : ℕ => C₁ * ((qC N : ℝ) *
          Real.exp (-(Lc N (ν N) / 16) + (7 + Cv) * Jc N ^ (1 / 3 : ℝ))) +
          C₂ * (aC N (ν N) ^ 2 / bC N (ν N))) 𝓕 (𝓝 0) := by
  obtain ⟨c, hc, hcL⟩ := hcond
  have hc0 : 0 < c := by nlinarith
  have hcond0 : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ) :=
    ⟨c, hc0, hcL⟩
  obtain ⟨Cφ, C, hCφ, hC0, hdet⟩ := cube_signed_sup_det hφ hφs hf hfs T
  have hlim := cube_parameters_limits hpos h𝓕 hL hcond0
  have hamp := cube_amplification_small (ν := ν) h𝓕 hCv ⟨c, hc, hcL⟩
  refine ⟨Cφ * Cd, C, by positivity, hC0, ?_, ?_⟩
  · have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
    have hJ2 : ∀ᶠ N in 𝓕, (2 : ℝ) ^ (3 / 2 : ℝ) ≤ Jc N := hJ.eventually_ge_atTop _
    filter_upwards [cube_parameters_eventually hpos h𝓕 hL hcond0,
      aC_rpow_le_exp hpos h𝓕 hL hcond0, hJ2,
      Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N h haJ hJN hN
    intro s hs x hD z
    obtain ⟨-, -, ha, -, -, -, hq4, -⟩ := h
    have hp1 : (1 : ℝ) ≤ pC N := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
    have hb : 0 < bC N (ν N) := by
      unfold bC
      exact div_pos (Real.sqrt_pos.2 (hpos N hN)) (by linarith)
    have hd := hdet (aC N (ν N)) ha s hs N x (pC N) hp1 z
    have hexp : 0 ≤ Cd * rC N (ν N) * Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N)) :=
      by have := rC_pos (ν := ν N) hN; positivity
    have hmul : ENNReal.ofReal (Cφ * aC N (ν N) ^ (-3 / pC N)) *
        eLpNorm (cubeSignedD φ (aC N (ν N)) N x (spatialDensity f s)) (ENNReal.ofReal (pC N))
          volume ≤ ENNReal.ofReal (Cφ * aC N (ν N) ^ (-3 / pC N)) *
        ENNReal.ofReal (Cd * rC N (ν N) * Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N))) := by
      gcongr
    have hd2 := hd.trans (add_le_add hmul le_rfl)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hd2
    have h7 : 7 * Jc N / pC N + Cv * Real.sqrt (pC N) = (7 + Cv) * Jc N ^ (1 / 3 : ℝ) :=
      seven_J_div_p_add hJN
    have hrb := rC_div_bC (ν := ν N) hN (hpos N hN)
    have hmain : Cφ * aC N (ν N) ^ (-3 / pC N) *
        (Cd * rC N (ν N) * Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N))) ≤
        Cφ * Cd * rC N (ν N) * Real.exp ((7 + Cv) * Jc N ^ (1 / 3 : ℝ)) := by
      have e1 : Real.exp ((7 + Cv) * Jc N ^ (1 / 3 : ℝ)) =
          Real.exp (Jc N / pC N) * Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N)) := by
        rw [← Real.exp_add, ← h7]; congr 1; ring
      rw [e1]
      have hr := rC_pos (ν := ν N) hN
      calc Cφ * aC N (ν N) ^ (-3 / pC N) *
            (Cd * rC N (ν N) * Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N)))
          ≤ Cφ * Real.exp (Jc N / pC N) *
            (Cd * rC N (ν N) * Real.exp (6 * Jc N / pC N + Cv * Real.sqrt (pC N))) := by
            gcongr
        _ = _ := by ring
    have hdiv : ‖empSmoothField (selfConv φ) (aC N (ν N)) N x z - coulombField f s z‖ /
        bC N (ν N) ≤ (Cφ * Cd * rC N (ν N) * Real.exp ((7 + Cv) * Jc N ^ (1 / 3 : ℝ)) +
          C * aC N (ν N) ^ 2) / bC N (ν N) :=
      div_le_div_of_nonneg_right (hd2.trans (add_le_add hmain le_rfl)) hb.le
    refine hdiv.trans (le_of_eq ?_)
    have e2 : Cφ * Cd * rC N (ν N) * Real.exp ((7 + Cv) * Jc N ^ (1 / 3 : ℝ)) / bC N (ν N) =
        Cφ * Cd * ((qC N : ℝ) * Real.exp (-(Lc N (ν N) / 16) + (7 + Cv) * Jc N ^ (1 / 3 : ℝ))) := by
      rw [Real.exp_add]
      calc _ = Cφ * Cd * (rC N (ν N) / bC N (ν N)) *
            Real.exp ((7 + Cv) * Jc N ^ (1 / 3 : ℝ)) := by ring
        _ = _ := by rw [hrb]; ring
    rw [add_div, e2, mul_div_assoc]
  · have h2 := hlim.2.2.2.2.2.2.2.2.2.2.2.2.2
    have := (hamp.const_mul (Cφ * Cd)).add (h2.const_mul C)
    simpa using this

end Limit

end TerminalFieldCoulomb.Cube
