import Mathlib
import TerminalFieldCoulomb.Cube.Parameters

/-!
# The cube cost coefficients along `𝓕` (5c item ii4; the corresponding source passage)

Substitution of the cube scales (`cube:scales`, the corresponding source passage) into the coefficients of the absorbed
cube `L^q` data (`CubeAbsorbedData`, the corresponding source passage), for `d = ± ϑ/N` and `τ = t − s ∈ [0,T]`:

* retained flux `(q/ν) κ² ≤ e⁴ · J e^{-L/2}`;
* retained–outside local scalar `ε₁ = κ |d| τ a⁻³ ≤ T e² · e^{-7L/8}`;
* retained clip compensator `ε₂ = |d| b τ a⁻³ ≤ T · q⁻¹ e^{-5L/8}`;
* two-outside local `N κ |d| τ J ≤ T e² · J e^{-L/8}`;
* one-outside diffusion `N ν d² τ² a^{-3-3/q} J ≤ T² e² · J e^{-L/2}`;
* the ordinary diagonal premise `q b² / ν ≤ 1`.

The rates are exactly the source's `J e^{-L/2}, e^{-7L/8}, q⁻¹ e^{-5L/8}, J e^{-L/8}, J e^{-L/2}`;
every bound is uniform in `d ∈ {±ϑ/N}` and `τ ∈ [0,T]`, and involves no retained rank `k`.

* `cube_coeff_rates`: the explicit bounds, eventually along `𝓕`.
* `cube_coeff_eventually`: for every constant `K ≥ 0` and every `ε > 0`, eventually along `𝓕`
  each of the five coefficients times `K` is at most `ε` (uniformly in `d, τ`; no `k`).
* `cube_coeff_contact_eventually`: the contact form used by the geometric comparison: for
  constants `C, B₀ ≥ 0`, eventually
  `C ((q/ν)κ² B₀² + ε₁ B₀ + ε₂) ≤ 1` and `N C κ|d|τJ B₀² + N C ν d² τ² a^{-3-3/q} J B₀ ≤ 1`.

Hypotheses are those of `cube_parameters_eventually` / `cube_parameters_limits`.
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology
open TerminalFieldCoulomb.Prep

variable {ν : ℕ → ℝ} {𝓕 : Filter ℕ}

theorem abs_eq_dC_of_pm {N : ℕ} {ν₀ d : ℝ} (hN : 1 ≤ N) (hd : d = dC N ν₀ ∨ d = -dC N ν₀) :
    |d| = dC N ν₀ := by
  rcases hd with h | h <;> rw [h]
  · exact abs_of_pos (dC_pos hN)
  · rw [abs_neg]; exact abs_of_pos (dC_pos hN)

theorem sq_eq_dC_sq_of_pm {N : ℕ} {ν₀ d : ℝ} (hd : d = dC N ν₀ ∨ d = -dC N ν₀) :
    d ^ 2 = dC N ν₀ ^ 2 := by
  rcases hd with h | h <;> rw [h]; ring

/-- **ii4, explicit rates** (the corresponding source passage): eventually along `𝓕`, uniformly in `d = ±ϑ/N` and
`τ ∈ [0,T]`. -/
theorem cube_coeff_rates (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ N in 𝓕, (qC N : ℝ) * bC N (ν N) ^ 2 / ν N ≤ 1 ∧
      (qC N : ℝ) / ν N * kappaC N (ν N) ^ 2 ≤
        Real.exp 4 * (Jc N * Real.exp (-(1 / 2 * Lc N (ν N)))) ∧
      ∀ d : ℝ, (d = dC N (ν N) ∨ d = -dC N (ν N)) → ∀ τ ∈ Set.Icc 0 T,
        kappaC N (ν N) * |d| * τ / aC N (ν N) ^ 3 ≤
          T * Real.exp 2 * Real.exp (-(7 * Lc N (ν N) / 8)) ∧
        |d| * bC N (ν N) * τ / aC N (ν N) ^ 3 ≤
          T * ((qC N : ℝ)⁻¹ * Real.exp (-(5 * Lc N (ν N) / 8))) ∧
        (N : ℝ) * kappaC N (ν N) * |d| * τ * Jc N ≤
          T * Real.exp 2 * (Jc N * Real.exp (-(1 / 8 * Lc N (ν N)))) ∧
        (N : ℝ) * ν N * d ^ 2 * τ ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N ≤
          T ^ 2 * Real.exp 2 * (Jc N * Real.exp (-(1 / 2 * Lc N (ν N)))) := by
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  filter_upwards [cube_parameters_eventually hpos h𝓕 hL hcond, hJ.eventually_ge_atTop 0,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N h hJ0 hN1
  obtain ⟨-, -, ha, -, -, -, hq4, -, -, -, -, -, hqb, -, -, -, -, -, hc1, hkd, hNkd, hNnd⟩ := h
  have hν := hpos N hN1
  have hκ0 : 0 ≤ kappaC N (ν N) := Real.rpow_nonneg ha.le _
  have hd0 := dC_pos (ν := ν N) hN1
  have hb0 : 0 ≤ bC N (ν N) := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hqb, hc1, fun d hd τ hτ => ?_⟩
  rw [abs_eq_dC_of_pm hN1 hd, sq_eq_dC_sq_of_pm hd]
  have hτ0 := hτ.1
  have hτT := hτ.2
  have ha3 : 0 < aC N (ν N) ^ 3 := pow_pos ha 3
  have hE2 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : kappaC N (ν N) * dC N (ν N) * τ / aC N (ν N) ^ 3 =
        τ * (kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3) := by ring
    rw [e, mul_assoc T]
    have h0 : 0 ≤ kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3 := by positivity
    calc τ * (kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3)
        ≤ T * (kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3) := by gcongr
      _ ≤ T * (Real.exp 2 * Real.exp (-(7 * Lc N (ν N) / 8))) := by gcongr
  · have e : dC N (ν N) * bC N (ν N) * τ / aC N (ν N) ^ 3 =
        τ * (dC N (ν N) * bC N (ν N) / aC N (ν N) ^ 3) := by ring
    rw [e, dC_mul_bC_div_aC_cube hN1 hν hq4]
    gcongr
  · have e : (N : ℝ) * kappaC N (ν N) * dC N (ν N) * τ * Jc N =
        τ * ((N : ℝ) * kappaC N (ν N) * dC N (ν N)) * Jc N := by ring
    have e2 : Real.exp (-(1 / 8 * Lc N (ν N))) = Real.exp (-(Lc N (ν N) / 8)) := by
      congr 1; ring
    rw [e, e2]
    have h0 : 0 ≤ (N : ℝ) * kappaC N (ν N) * dC N (ν N) := by positivity
    calc τ * ((N : ℝ) * kappaC N (ν N) * dC N (ν N)) * Jc N
        ≤ T * (Real.exp 2 * Real.exp (-(Lc N (ν N) / 8))) * Jc N := by gcongr
      _ = _ := by ring
  · have e : (N : ℝ) * ν N * dC N (ν N) ^ 2 * τ ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N =
        τ ^ 2 * ((N : ℝ) * ν N * dC N (ν N) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ))) * Jc N := by
      ring
    have e2 : Real.exp (-(1 / 2 * Lc N (ν N))) = Real.exp (-(Lc N (ν N) / 2)) := by
      congr 1; ring
    rw [e, e2]
    have h0 : 0 ≤ (N : ℝ) * ν N * dC N (ν N) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) := by
      have := Real.rpow_nonneg ha.le (-3 - 3 / (qC N : ℝ))
      have := hν.le
      positivity
    calc τ ^ 2 * ((N : ℝ) * ν N * dC N (ν N) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ))) * Jc N
        ≤ T ^ 2 * (Real.exp 2 * Real.exp (-(Lc N (ν N) / 2))) * Jc N := by gcongr
      _ = _ := by ring

/-- **ii4, `o(1)` form** (the corresponding source passage): for every constant `K ≥ 0` (absorbing the fixed constants and
the powers of `B(T)`) and every `ε > 0`, eventually along `𝓕` each of the five cost coefficients
times `K` is at most `ε`, uniformly in `d = ±ϑ/N` and `τ ∈ [0,T]` (no retained rank enters). -/
theorem cube_coeff_eventually (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {T : ℝ} (hT : 0 ≤ T) {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in 𝓕, (qC N : ℝ) * bC N (ν N) ^ 2 / ν N ≤ 1 ∧
      K * ((qC N : ℝ) / ν N * kappaC N (ν N) ^ 2) ≤ ε ∧
      ∀ d : ℝ, (d = dC N (ν N) ∨ d = -dC N (ν N)) → ∀ τ ∈ Set.Icc 0 T,
        K * (kappaC N (ν N) * |d| * τ / aC N (ν N) ^ 3) ≤ ε ∧
        K * (|d| * bC N (ν N) * τ / aC N (ν N) ^ 3) ≤ ε ∧
        K * ((N : ℝ) * kappaC N (ν N) * |d| * τ * Jc N) ≤ ε ∧
        K * ((N : ℝ) * ν N * d ^ 2 * τ ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N) ≤ ε := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3, h4, -⟩ := cube_parameters_limits hpos h𝓕 hL hcond
  have small : ∀ {f : ℕ → ℝ} (c : ℝ), Tendsto f 𝓕 (𝓝 0) → ∀ᶠ N in 𝓕, c * f N ≤ ε := by
    intro f c hf
    have := hf.const_mul c
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  filter_upwards [cube_coeff_rates hpos h𝓕 hL hcond hT,
    small (K * Real.exp 4) h1, small (K * (T * Real.exp 2)) h2, small (K * T) h3,
    small (K * (T * Real.exp 2)) h4, small (K * (T ^ 2 * Real.exp 2)) h1] with
    N hr e1 e2 e3 e4 e5
  obtain ⟨hqb, hc1, hrest⟩ := hr
  refine ⟨hqb, ?_, fun d hd τ hτ => ?_⟩
  · calc K * ((qC N : ℝ) / ν N * kappaC N (ν N) ^ 2)
        ≤ K * (Real.exp 4 * (Jc N * Real.exp (-(1 / 2 * Lc N (ν N))))) := by gcongr
      _ = _ := by ring
      _ ≤ ε := e1
  obtain ⟨r1, r2, r3, r4⟩ := hrest d hd τ hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc _ ≤ K * (T * Real.exp 2 * Real.exp (-(7 * Lc N (ν N) / 8))) := by gcongr
      _ = _ := by ring
      _ ≤ ε := e2
  · calc _ ≤ K * (T * ((qC N : ℝ)⁻¹ * Real.exp (-(5 * Lc N (ν N) / 8)))) := by gcongr
      _ = _ := by ring
      _ ≤ ε := e3
  · calc _ ≤ K * (T * Real.exp 2 * (Jc N * Real.exp (-(1 / 8 * Lc N (ν N))))) := by gcongr
      _ = _ := by ring
      _ ≤ ε := e4
  · calc _ ≤ K * (T ^ 2 * Real.exp 2 * (Jc N * Real.exp (-(1 / 2 * Lc N (ν N))))) := by gcongr
      _ = _ := by ring
      _ ≤ ε := e5

/-- **ii4, contact form** (the corresponding source passage): for constants `C, B₀ ≥ 0` (`B₀` bounding `B(s)` on
`[0,T]`), eventually along `𝓕`, uniformly in `d = ±ϑ/N` and `τ ∈ [0,T]`:
`C ((q/ν) κ² B₀² + κ|d|τa⁻³ B₀ + |d|bτa⁻³) ≤ 1` and
`N (C κ|d|τ J) B₀² + N (C ν d² τ² a^{-3-3/q} J) B₀ ≤ 1`; and `q b²/ν ≤ 1`. -/
theorem cube_coeff_contact_eventually (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {T : ℝ} (hT : 0 ≤ T) {C B₀ : ℝ} (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ N in 𝓕, (qC N : ℝ) * bC N (ν N) ^ 2 / ν N ≤ 1 ∧
      ∀ d : ℝ, (d = dC N (ν N) ∨ d = -dC N (ν N)) → ∀ τ ∈ Set.Icc 0 T,
        C * ((qC N : ℝ) / ν N * kappaC N (ν N) ^ 2 * B₀ ^ 2 +
          kappaC N (ν N) * |d| * τ / aC N (ν N) ^ 3 * B₀ +
          |d| * bC N (ν N) * τ / aC N (ν N) ^ 3) ≤ 1 ∧
        (N : ℝ) * (C * (kappaC N (ν N) * |d| * τ * Jc N)) * B₀ ^ 2 +
          (N : ℝ) * (C * (ν N * d ^ 2 * τ ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N)) * B₀
          ≤ 1 := by
  have e1 := cube_coeff_eventually hpos h𝓕 hL hcond hT (K := C * B₀ ^ 2) (by positivity)
    (ε := 1 / 3) (by norm_num)
  have e2 := cube_coeff_eventually hpos h𝓕 hL hcond hT (K := C * B₀) (by positivity)
    (ε := 1 / 3) (by norm_num)
  have e3 := cube_coeff_eventually hpos h𝓕 hL hcond hT (K := C) hC (ε := 1 / 3) (by norm_num)
  filter_upwards [e1, e2, e3] with N h1 h2 h3
  refine ⟨h1.1, fun d hd τ hτ => ⟨?_, ?_⟩⟩
  · have a1 := h1.2.1
    have a2 := (h2.2.2 d hd τ hτ).1
    have a3 := (h3.2.2 d hd τ hτ).2.1
    calc _ = C * B₀ ^ 2 * ((qC N : ℝ) / ν N * kappaC N (ν N) ^ 2) +
          C * B₀ * (kappaC N (ν N) * |d| * τ / aC N (ν N) ^ 3) +
          C * (|d| * bC N (ν N) * τ / aC N (ν N) ^ 3) := by ring
      _ ≤ 1 / 3 + 1 / 3 + 1 / 3 := by gcongr
      _ = 1 := by norm_num
  · have a1 := (h1.2.2 d hd τ hτ).2.2.1
    have a2 := (h2.2.2 d hd τ hτ).2.2.2
    calc _ = C * B₀ ^ 2 * ((N : ℝ) * kappaC N (ν N) * |d| * τ * Jc N) +
          C * B₀ * ((N : ℝ) * ν N * d ^ 2 * τ ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N) := by
          ring
      _ ≤ 1 / 3 + 1 / 3 := by gcongr
      _ ≤ 1 := by norm_num

end TerminalFieldCoulomb.Cube
