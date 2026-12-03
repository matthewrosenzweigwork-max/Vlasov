import Mathlib
import TerminalFieldCoulomb.Cube.CubePresFlowBounds
import TerminalFieldCoulomb.Cube.Parameters

/-!
# The level-zero exponential mass at the cube initial time (A79 step 5b, the corresponding source passage)

`centered_exp_mean_bounds`: Taylor expansion of the centered bounded exponential,
`1 ≤ ∫ f₀ e^{d(u-m)} ≤ 1 + d² ∫ f₀ u²`.
`cube_initial_exp_mass_le`: with `u = u(0) = P_{0,t} h` and the prescribed-flow bounds
`‖u‖_∞ ≤ C_h a⁻²`, `∫ f₀ u² ≤ C/a`: `(∫ f₀ w(0))^N ≤ exp(C N d²/a)`.
`cube_initial_exp_mass_le_param`: with the scales `a = aC N ν`, `|d| = dC N ν`
(`N d²/a = e^{-L}`, `|d| a⁻² = e^{-7L/8}`): `(∫ f₀ w(0))^N ≤ exp(C e^{-L})`.
-/

namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory Filter
open scoped NNReal
open TerminalFieldCoulomb.Prep
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- Centered bounded exponential, Taylor step (the corresponding source passage): for an admissible launch density `f₀`
and a bounded continuous `u` with `‖u‖_∞ ≤ B`, `∫ f₀ u² ≤ S`, `m = ∫ f₀ u`, and `2 |d| B ≤ 1`:
`1 ≤ ∫ f₀ e^{d (u - m)} ≤ 1 + d² S`. -/
theorem centered_exp_mean_bounds {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {u : Phase → ℝ}
    (hu : Continuous u) {B : ℝ} (hB : ∀ z, |u z| ≤ B) {S : ℝ}
    (hS : ∫ z, |u z| ^ 2 * f₀ z ≤ S) {d : ℝ} (hd : 2 * |d| * B ≤ 1) :
    Integrable (fun z => f₀ z * Real.exp (d * (u z - ∫ y, f₀ y * u y))) ∧
    1 ≤ ∫ z, f₀ z * Real.exp (d * (u z - ∫ y, f₀ y * u y)) ∧
    ∫ z, f₀ z * Real.exp (d * (u z - ∫ y, f₀ y * u y)) ≤ 1 + d ^ 2 * S := by
  obtain ⟨h0, h1, hc, hint⟩ := hf₀
  have hfc : Continuous f₀ := h1.continuous
  have hfi : Integrable f₀ := hfc.integrable_of_hasCompactSupport hc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set m := ∫ y, f₀ y * u y with hm
  have hbd : ∀ {g : Phase → ℝ}, Continuous g → (∀ z, |g z| ≤ B ^ 2 + 1 + B + Real.exp 1) →
      Integrable (fun z => f₀ z * g z) := fun {g} hg hgb => by
    refine Integrable.mono' (hfi.norm.const_mul (B ^ 2 + 1 + B + Real.exp 1))
      (hfc.mul hg).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    nlinarith [mul_le_mul_of_nonneg_left (hgb z) (h0 z)]
  have hui : Integrable (fun z => f₀ z * u z) :=
    hbd hu (fun z => by have := hB z; have := Real.exp_pos 1; nlinarith [sq_nonneg B])
  have hmB : |m| ≤ B := by
    have : |∫ y, f₀ y * u y| ≤ ∫ y, |f₀ y * u y| := abs_integral_le_integral_abs
    refine this.trans ?_
    calc ∫ y, |f₀ y * u y| ≤ ∫ y, f₀ y * B := by
          refine integral_mono hui.abs (hfi.mul_const B) fun z => ?_
          rw [abs_mul, abs_of_nonneg (h0 z)]
          exact mul_le_mul_of_nonneg_left (hB z) (h0 z)
      _ = B := by rw [integral_mul_const, hint, one_mul]
  have hx : ∀ z, |d * (u z - m)| ≤ 1 := fun z => by
    rw [abs_mul]
    have : |u z - m| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB z])
    calc |d| * |u z - m| ≤ |d| * (2 * B) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ 1 := by linarith
  set x : Phase → ℝ := fun z => d * (u z - m) with hxdef
  have hxc : Continuous x := continuous_const.mul (hu.sub continuous_const)
  have hxb : ∀ z, |x z| ≤ 1 := hx
  have hxi : Integrable (fun z => f₀ z * x z) :=
    hbd hxc (fun z => by have := hxb z; have := Real.exp_pos 1; nlinarith [sq_nonneg B, abs_nonneg B])
  have hx2i : Integrable (fun z => f₀ z * x z ^ 2) :=
    hbd (hxc.pow 2) (fun z => by
      have h1 := hxb z
      have : |x z ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1
      have := Real.exp_pos 1; nlinarith [sq_nonneg B, abs_nonneg B])
  have hei : Integrable (fun z => f₀ z * Real.exp (x z)) :=
    hbd (Real.continuous_exp.comp hxc) (fun z => by
      have h1 := hxb z
      have : |Real.exp (x z)| ≤ Real.exp 1 := by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (le_of_abs_le h1)
      nlinarith [sq_nonneg B, abs_nonneg B])
  have hxint : ∫ z, f₀ z * x z = 0 := by
    have : (fun z => f₀ z * x z) = fun z => d * (f₀ z * u z) - d * m * f₀ z := by
      funext z; simp only [hxdef]; ring
    rw [this, integral_sub (hui.const_mul d) (hfi.const_mul _), integral_const_mul,
      integral_const_mul, hint, ← hm]; ring
  have hA : Integrable (fun z => f₀ z + f₀ z * x z) := hfi.add hxi
  have hA2 : Integrable (fun z => f₀ z + f₀ z * x z + f₀ z * x z ^ 2) := hA.add hx2i
  refine ⟨hei, ?_, ?_⟩
  · have : ∫ z, f₀ z * (1 + x z) ≤ ∫ z, f₀ z * Real.exp (x z) := by
      refine integral_mono (by simpa [mul_add] using hA) hei fun z => ?_
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x z)]) (h0 z)
    have e : ∫ z, f₀ z * (1 + x z) = 1 := by
      have : (fun z => f₀ z * (1 + x z)) = fun z => f₀ z + f₀ z * x z := by funext z; ring
      rw [this, integral_add (f := f₀) (g := fun z => f₀ z * x z) hfi hxi, hint, hxint]; ring
    linarith
  · have hle : ∫ z, f₀ z * Real.exp (x z) ≤ ∫ z, (f₀ z + f₀ z * x z + f₀ z * x z ^ 2) := by
      refine integral_mono hei hA2 fun z => ?_
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hxb z))).2
      nlinarith [h0 z, mul_le_mul_of_nonneg_left this (h0 z)]
    refine hle.trans ?_
    rw [integral_add (f := fun z => f₀ z + f₀ z * x z) (g := fun z => f₀ z * x z ^ 2) hA hx2i,
      integral_add (f := f₀) (g := fun z => f₀ z * x z) hfi hxi, hint, hxint]
    have hsq : ∫ z, f₀ z * x z ^ 2 ≤ d ^ 2 * S := by
      have e : (fun z => f₀ z * x z ^ 2) =
          fun z => d ^ 2 * (|u z| ^ 2 * f₀ z) - 2 * d ^ 2 * m * (f₀ z * u z) + d ^ 2 * m ^ 2 * f₀ z := by
        funext z; simp only [hxdef, sq_abs]; ring
      have hu2 : Integrable (fun z => |u z| ^ 2 * f₀ z) := by
        have := hbd (g := fun z => |u z| ^ 2) (by fun_prop) (fun z => by
          have h1 := hB z
          have : |(|u z| ^ 2)| ≤ B ^ 2 := by
            rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have := Real.exp_pos 1; nlinarith [sq_nonneg B, abs_nonneg B])
        exact this.congr (Eventually.of_forall fun z => by ring)
      rw [e, integral_add (f := fun z => d ^ 2 * (|u z| ^ 2 * f₀ z) - 2 * d ^ 2 * m * (f₀ z * u z))
          (g := fun z => d ^ 2 * m ^ 2 * f₀ z) ((hu2.const_mul _).sub (hui.const_mul _))
          (hfi.const_mul _),
        integral_sub (f := fun z => d ^ 2 * (|u z| ^ 2 * f₀ z))
          (g := fun z => 2 * d ^ 2 * m * (f₀ z * u z)) (hu2.const_mul _) (hui.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hint, ← hm]
      have : d ^ 2 * m ^ 2 * 1 - 2 * d ^ 2 * m * m ≤ 0 := by nlinarith [sq_nonneg (d * m)]
      nlinarith [sq_nonneg d]
    linarith

/-- **Level-zero exponential mass at `s = 0`** (the corresponding source passage): `(∫ f₀ w(0))^N ≤ exp(C N d²/a)` and
`∫ f₀ w(0) ≥ 1`, `w(0) = e^{d(u(0) - m)}`, `m = ∫ f₀ u(0)`, `u(0) = P_{0,t} h`,
`h = K_a^ℓ(x - ·)`, whenever `2 |d| C_h a⁻² ≤ 1` (the source's "`w` bounded above and below").
`C, C_h` depend only on `T`, `f₀`, `χ`, `M`, `B`. -/
theorem cube_initial_exp_mass_le {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ) (N : ℕ),
        Continuous (presTransition P Bm ν E 0 t (testH χ a x ℓ)) ∧
        (∀ z, |presTransition P Bm ν E 0 t (testH χ a x ℓ) z| ≤ Ch * (a ^ 2)⁻¹) ∧
        ∫ z, |presTransition P Bm ν E 0 t (testH χ a x ℓ) z| ^ 2 * f₀ z ≤ C / a ∧
        (2 * |d| * (Ch * (a ^ 2)⁻¹) ≤ 1 →
        1 ≤ ∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH χ a x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH χ a x ℓ) y)) ∧
        (∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH χ a x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH χ a x ℓ) y))) ^ N ≤
          Real.exp (C * ((N : ℝ) * d ^ 2 / a))) := by
  obtain ⟨C, hC0, hC⟩ := cube_prescribed_flow_bounds.{u} (T := T) hf₀ hχ M B hB
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hχ
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro Ω _ P _ Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ d N
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  have hEL := hE.toIsLipSpaceField
  have hu0c : Continuous (presTransition P Bm ν E 0 t (testH χ a x ℓ)) :=
    continuous_presTransition_initial hBm ν hEL hCh2.continuous hb0 0 t
  have hu0b : ∀ z, |presTransition P Bm ν E 0 t (testH χ a x ℓ) z| ≤ Ch * (a ^ 2)⁻¹ := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => testH χ a x ℓ (presFlow E (noisePath Bm ν ω) 0 z t))
      (C := Ch * (a ^ 2)⁻¹)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb0 _)
    simpa [presTransition] using this
  have hS := (hC P Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ).2.2
  refine ⟨hu0c, hu0b, hS, fun hd => ?_⟩
  obtain ⟨-, h1, h2⟩ := centered_exp_mean_bounds hf₀ hu0c hu0b hS hd
  refine ⟨h1, ?_⟩
  set Z := ∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH χ a x ℓ) z -
    ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH χ a x ℓ) y)) with hZ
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
theorem cube_initial_exp_mass_le_param {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm →
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ (N : ℕ) (ν : ℝ), 1 ≤ N → 0 < ν → ν ≤ 1 → aC N ν < 1 →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), (d = dC N ν ∨ d = -dC N ν) →
        Continuous (presTransition P Bm ν E 0 t (testH χ (aC N ν) x ℓ)) ∧
        (∀ z, |presTransition P Bm ν E 0 t (testH χ (aC N ν) x ℓ) z| ≤ Ch * ((aC N ν) ^ 2)⁻¹) ∧
        ∫ z, |presTransition P Bm ν E 0 t (testH χ (aC N ν) x ℓ) z| ^ 2 * f₀ z ≤ C / aC N ν ∧
        (2 * Ch * Real.exp (-(7 * Lc N ν / 8)) ≤ 1 →
        1 ≤ ∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH χ (aC N ν) x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH χ (aC N ν) x ℓ) y)) ∧
        (∫ z, f₀ z * Real.exp (d * (presTransition P Bm ν E 0 t (testH χ (aC N ν) x ℓ) z -
          ∫ y, f₀ y * presTransition P Bm ν E 0 t (testH χ (aC N ν) x ℓ) y))) ^ N ≤
          Real.exp (C * Real.exp (-Lc N ν))) := by
  obtain ⟨C, Ch, hC0, hCh0, H⟩ := cube_initial_exp_mass_le.{u} (T := T) hf₀ hχ M B hB
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro Ω _ P _ Bm hBm E DE hE hM hDE N ν hN hν hν1 ha1 t ht x ℓ d hd
  obtain ⟨hc, hb, hS, H'⟩ := H P Bm hBm ν ⟨hν.le, hν1⟩ E DE hE hM hDE (aC N ν) (aC_pos hN) ha1 t ht x ℓ d N
  refine ⟨hc, hb, hS, fun hsmall => ?_⟩
  have hdd := abs_d_mul_inv_sq (N := N) (ν := ν) hN hd
  have hd2 : d ^ 2 = dC N ν ^ 2 := by rcases hd with h | h <;> rw [h]; ring
  have hsm : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) ≤ 1 := by
    have : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) = 2 * Ch * (|d| * (aC N ν ^ 2)⁻¹) := by ring
    rw [this, hdd]; exact hsmall
  obtain ⟨h1, h2⟩ := H' hsm
  refine ⟨h1, h2.trans (Real.exp_le_exp.2 (le_of_eq ?_))⟩
  rw [hd2, N_dC_sq_div_aC hN]

/-- The smallness `2 C_h e^{-7L/8} ≤ 1` of `cube_initial_exp_mass_le_param` holds eventually along
every `𝓕` allowed by `cube_parameters` ("`w` bounded above and below uniformly", the corresponding source passage). -/
theorem eventually_two_mul_exp_neg_seven_le {ν : ℕ → ℝ} {𝓕 : Filter ℕ}
    (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) (Ch : ℝ) :
    ∀ᶠ N in 𝓕, 2 * Ch * Real.exp (-(7 * Lc N (ν N) / 8)) ≤ 1 := by
  have h := (cube_parameters_limits hpos h𝓕 hL hcond).2.2.2.2.2.2.2.2.2.2.1
  have h2 := h.const_mul (2 * Ch)
  rw [mul_zero] at h2
  exact h2.eventually (Iic_mem_nhds one_pos)

end TerminalFieldCoulomb.Cube
