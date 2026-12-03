import Mathlib
import TerminalFieldCoulomb.Prescribed.PresPrescribed
import TerminalFieldCoulomb.Cube.CubePresFlowBounds

/-!
# Weighted `L^{q'}(σ)` bounds for `∇_v u` at the cube test (A79 step 5a; the corresponding source passage)

With `q' = q/(q-1)` (`q > 1`) and `σ = presWeight = (1 + |z|²)⁻⁸`:
`‖∇_v u(s)‖_{L^{q'}(σ)} ≤ C τ a^{-3/q} log(2/a)` and
`‖|∇_v u(s)|²‖_{L^{q'}(σ)} ≤ C τ² a^{-3-3/q} log(2/a)`, `τ = t - s`, with `C` the same
constant for every `q > 1` (it is chosen before `q`, `a`, `t`, `s`, `x`, `ℓ`).  The `L^p(σ)`
norm is `(∫⁻ ofReal(|F|^p σ))^{1/p}` as in `prop_prescribed`.  The interpolation is
`lp_of_sup_of_l1` applied to the sup and `L¹(σ)` bounds of `cube_prescribed_flow_bounds`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

theorem rpow_le_two_mul_of_half_le {L θ : ℝ} (hL : 1 / 2 ≤ L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    L ^ θ ≤ 2 * L := by
  have hL0 : 0 < L := by linarith
  rcases le_total L 1 with h | h
  · have := Real.rpow_le_one hL0.le h h0
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h h1
    rw [Real.rpow_one] at this
    linarith

/-- The explicit value of the interpolated bound for `|∇_v u|²`. -/
theorem interp_value_sq {c q u L p : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hp : 1 ≤ p) :
    ((((c * q * u) ^ 2) ^ (p - 1)) * ((c * q * u) * (c * q * L))) ^ (1 / p) =
      (c * q) ^ 2 * u ^ (2 - 1 / p) * L ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hX : 0 ≤ c * q := mul_nonneg hc hq
  set X := c * q with hXdef
  have hS : 0 ≤ X * u := mul_nonneg hX hu
  have e1 : ((X * u) ^ 2) ^ (p - 1) = (X * u) ^ (2 * (p - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have e2 : (X * u) ^ (2 * (p - 1)) * (X * u) = (X * u) ^ (2 * p - 1) := by
    rw [← Real.rpow_add_one' hS (by linarith)]; ring_nf
  have e3 : ((X * u) ^ 2) ^ (p - 1) * ((X * u) * (X * L)) = (X * u) ^ (2 * p - 1) * (X * L) := by
    rw [e1, ← e2]; ring
  rw [e3, Real.mul_rpow (Real.rpow_nonneg hS _) (mul_nonneg hX hL), ← Real.rpow_mul hS,
    Real.mul_rpow hX hL, Real.mul_rpow hX hu]
  have e4 : (2 * p - 1) * (1 / p) = 2 - 1 / p := by field_simp
  rw [e4]
  have e5 : X ^ (2 - 1 / p) * X ^ (1 / p) = X ^ 2 := by
    have h2 : (2 - 1 / p) + 1 / p ≠ 0 := by
      have : (2 - 1 / p) + 1 / p = 2 := by ring
      rw [this]; norm_num
    rw [← Real.rpow_add' hX h2]
    have : (2 - 1 / p) + 1 / p = 2 := by ring
    rw [this, Real.rpow_two]
  calc X ^ (2 - 1 / p) * u ^ (2 - 1 / p) * (X ^ (1 / p) * L ^ (1 / p))
      = (X ^ (2 - 1 / p) * X ^ (1 / p)) * u ^ (2 - 1 / p) * L ^ (1 / p) := by ring
    _ = _ := by rw [e5]

set_option maxHeartbeats 1600000 in
/-- **Weighted `L^{q'}(σ)` bounds for the cube test** (the corresponding source passage). -/
theorem cube_prescribed_flow_lq_bounds {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3), ∀ s ∈ Icc 0 t,
        ∀ q : ℝ, 1 < q →
          (∫⁻ z, ENNReal.ofReal (velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z ^
              (q / (q - 1)) * presWeight z)) ^ (1 / (q / (q - 1))) ≤
            ENNReal.ofReal (C * (t - s) * a ^ (-3 / q) * Real.log (2 / a)) ∧
          (∫⁻ z, ENNReal.ofReal ((velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z ^ 2) ^
              (q / (q - 1)) * presWeight z)) ^ (1 / (q / (q - 1))) ≤
            ENNReal.ofReal (C * (t - s) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a)) := by
  obtain ⟨C0, hC00, hC0⟩ := cube_prescribed_flow_bounds.{u} (T := T) hf₀ hχ M B hB
  refine ⟨2 * C0 + 2 * C0 ^ 2, by positivity, ?_⟩
  intro Ω _ P _ Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ s hs q hq
  obtain ⟨hs', -⟩ := hC0 P Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ
  obtain ⟨hsup, hnn, hL1⟩ := hs' s hs
  set F := velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) with hF
  have hts : 0 ≤ t - s := by linarith [hs.2]
  have hlog : (1 : ℝ) / 2 ≤ Real.log (2 / a) := by
    have h2 : Real.log 2 ≤ Real.log (2 / a) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ha]; linarith)
    have := Real.log_two_gt_d9
    linarith
  have hlog0 : 0 ≤ Real.log (2 / a) := by linarith
  have hq0 : 0 < q - 1 := by linarith
  set p : ℝ := q / (q - 1) with hpdef
  have hp : 1 ≤ p := by rw [hpdef, one_le_div hq0]; linarith
  have hp0 : 0 < p := by linarith
  have hpinv : 1 / p = 1 - 1 / q := by rw [hpdef]; field_simp
  have hq : 0 ≤ t - s := hts
  have hu : 0 ≤ (a ^ 3)⁻¹ := by positivity
  have hθ0 : 0 ≤ 1 / p := by positivity
  have hθ1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hLθ := rpow_le_two_mul_of_half_le hlog hθ0 hθ1
  have hS0 : 0 ≤ C0 * (t - s) * (a ^ 3)⁻¹ := by positivity
  have hI0 : 0 ≤ C0 * (t - s) * Real.log (2 / a) := by positivity
  have hra : 0 ≤ a ^ (-3 * (1 - 1 / p)) := Real.rpow_nonneg ha.le _
  have hexp1 : -3 * (1 - 1 / p) = -3 / q := by rw [hpinv]; ring
  have hexp2 : -3 * (2 - 1 / p) = -3 - 3 / q := by rw [hpinv]; ring
  constructor
  · have h1 := lp_of_sup_of_l1 (F := F) (σ := presWeight) hnn (fun z => presWeight_nonneg z)
      (S := C0 * (t - s) * (a ^ 3)⁻¹) (I := C0 * (t - s) * Real.log (2 / a)) hsup hI0 hL1 hp
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e := interp_value (c := C0) (q := t - s) (u := (a ^ 3)⁻¹) (L := Real.log (2 / a))
      hC00 hq hu hlog0 hp
    rw [show C0 * (t - s) * (a ^ 3)⁻¹ = C0 * (t - s) * (a ^ 3)⁻¹ by ring, e,
      inv_pow_three_rpow ha, hexp1]
    have hcq : 0 ≤ C0 * (t - s) := mul_nonneg hC00 hq
    have hr : 0 ≤ C0 * (t - s) * a ^ (-3 / q) := by rw [← hexp1]; positivity
    calc C0 * (t - s) * a ^ (-3 / q) * Real.log (2 / a) ^ (1 / p)
        ≤ C0 * (t - s) * a ^ (-3 / q) * (2 * Real.log (2 / a)) :=
          mul_le_mul_of_nonneg_left hLθ hr
      _ = (2 * C0) * (t - s) * a ^ (-3 / q) * Real.log (2 / a) := by ring
      _ ≤ (2 * C0 + 2 * C0 ^ 2) * (t - s) * a ^ (-3 / q) * Real.log (2 / a) := by
          have : 0 ≤ (t - s) * a ^ (-3 / q) * Real.log (2 / a) := by
            rw [← hexp1]; positivity
          nlinarith [mul_nonneg (sq_nonneg C0) this]
  · -- `F² ≤ S²` and `∫ F² σ ≤ S ∫ F σ`
    set S := C0 * (t - s) * (a ^ 3)⁻¹ with hSdef
    set I := C0 * (t - s) * Real.log (2 / a) with hIdef
    have hF2nn : ∀ z, 0 ≤ F z ^ 2 := fun z => sq_nonneg _
    have hF2S : ∀ z, F z ^ 2 ≤ S ^ 2 := fun z =>
      pow_le_pow_left₀ (hnn z) (hsup z) 2
    have hI2 : ∫⁻ z, ENNReal.ofReal (F z ^ 2 * presWeight z) ≤ ENNReal.ofReal (S * I) := by
      rw [ENNReal.ofReal_mul hS0]
      calc ∫⁻ z, ENNReal.ofReal (F z ^ 2 * presWeight z)
          ≤ ∫⁻ z, ENNReal.ofReal S * ENNReal.ofReal (F z * presWeight z) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_mul hS0]
            refine ENNReal.ofReal_le_ofReal ?_
            have := presWeight_nonneg z
            calc F z ^ 2 * presWeight z = F z * (F z * presWeight z) := by ring
              _ ≤ S * (F z * presWeight z) :=
                mul_le_mul_of_nonneg_right (hsup z) (mul_nonneg (hnn z) this)
        _ = ENNReal.ofReal S * ∫⁻ z, ENNReal.ofReal (F z * presWeight z) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal S * ENNReal.ofReal I := mul_le_mul_right hL1 _
    have h1 := lp_of_sup_of_l1 (F := fun z => F z ^ 2) (σ := presWeight) hF2nn
      (fun z => presWeight_nonneg z) (S := S ^ 2) (I := S * I) hF2S (by positivity) hI2 hp
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e := interp_value_sq (c := C0) (q := t - s) (u := (a ^ 3)⁻¹) (L := Real.log (2 / a))
      hC00 hq hu hlog0 hp
    have e' : ((S ^ 2) ^ (p - 1) * (S * I)) ^ (1 / p) =
        (C0 * (t - s)) ^ 2 * (a ^ 3)⁻¹ ^ (2 - 1 / p) * Real.log (2 / a) ^ (1 / p) := by
      rw [← e]
    rw [e', inv_pow_three_rpow ha, hexp2]
    have hr : 0 ≤ a ^ (-3 - 3 / q) := Real.rpow_nonneg ha.le _
    have hr0 : 0 ≤ (t - s) ^ 2 * a ^ (-3 - 3 / q) := by positivity
    calc (C0 * (t - s)) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a) ^ (1 / p)
        = C0 ^ 2 * ((t - s) ^ 2 * a ^ (-3 - 3 / q)) * Real.log (2 / a) ^ (1 / p) := by ring
      _ ≤ C0 ^ 2 * ((t - s) ^ 2 * a ^ (-3 - 3 / q)) * (2 * Real.log (2 / a)) :=
          mul_le_mul_of_nonneg_left hLθ (by positivity)
      _ ≤ (2 * C0 + 2 * C0 ^ 2) * (t - s) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a) := by
          nlinarith [mul_nonneg (mul_nonneg hC00 hr0) hlog0, mul_nonneg (sq_nonneg C0) (mul_nonneg hr0 hlog0)]

end TerminalFieldCoulomb.Cube
