module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import KineticRiesz.Frozen.LaneC.Sec2.Ushift
public import KineticRiesz.Frozen.LaneC.Sec2.Eshift
public import KineticRiesz.Frozen.LaneC.Sec2.Ksharp
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaL
public import KineticRiesz.Frozen.LaneC.Sec2.DensAtN
public import KineticRiesz.Frozen.LaneC.Sec2.IsRadialCutoff
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.shearWeight
public import KineticRiesz.Frozen.Shared.vlasovTStar

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Internal definitions (B-owned; literal transcriptions of l.1876-1880 with the smooth
majorants the source prescribes: spatial radius `3L`, lower speed `δ_L/2`, upper speed `3δ_L`). -/

/-- Smooth step, `= 1` on `x ≤ a`, `= 0` on `x ≥ b` (for `a < b`). -/
@[expose] def stepDown (a b x : ℝ) : ℝ := Real.smoothTransition ((b - x) / (b - a))
/-- Smooth step, `= 0` on `x ≤ a`, `= 1` on `x ≥ b` (for `a < b`). -/
@[expose] def stepUp (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

/-- Majorant of `1{|y| ≤ 2L}`, supported in `|y| ≤ 3L`. -/
@[expose] def posMaj (L : ℝ) (y : Pos d) : ℝ := stepDown (4 * L ^ 2) (9 * L ^ 2) (‖y‖ ^ 2)
/-- Majorant of `1{|p| ≥ δ}`, vanishing on `|p| ≤ δ/2`. -/
@[expose] def fastMaj (δL : ℝ) (p : Pos d) : ℝ := stepUp (δL ^ 2 / 4) (δL ^ 2) (‖p‖ ^ 2)
/-- Majorant of `1{δ ≤ |p| ≤ 2δ}`, supported in `δ/2 ≤ |p| ≤ 3δ`. -/
@[expose] def bandMaj (δL : ℝ) (p : Pos d) : ℝ :=
  fastMaj δL p * stepDown (4 * δL ^ 2) (9 * δL ^ 2) (‖p‖ ^ 2)

/-- The majorant `g` of eq:g (l.1876-1880), constant `C = 1`, dyadic `M ≤ L ≤ r₀` as in `Ksharp`. -/
@[expose] def gMaj (N δ H α M r₀ : ℝ) (z z' : Phase d) : ℝ :=
  H + ∑' m : ℕ, if M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ then
    posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
      (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
          fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2) +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)) else 0

/-- Smooth majorant of the absolute kernel on the scales `H < L ≤ r₀` (l.1969-1974). -/
@[expose] def gFar (H α r₀ : ℝ) (z z' : Phase d) : ℝ :=
  ∑' m : ℕ, if H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ then
    ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) else 0

/-- `J^H(z,z') = ∫_{t₀}^t g(z(w), z'(w)) dw`, `t₀ = (t-H) ∨ 0`, `z(w) = Z_{w,t}(z)` (l.1881). -/
@[expose] def Jmaj (N δ H α M r₀ : ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) (z z' : Phase d) : ℝ :=
  ∫ w in (max (t - H) 0)..t, gMaj N δ H α M r₀ (flowAt Zf w t z) (flowAt Zf w t z')

/-- The far analogue of `J^H` (l.1969-1974). -/
@[expose] def Jfar (H α r₀ : ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) (z z' : Phase d) : ℝ :=
  ∫ w in (max (t - H) 0)..t, gFar H α r₀ (flowAt Zf w t z) (flowAt Zf w t z')

/-- The parameter regime (all explicit in `N, H, M, δ`), for fixed `κ > 0` and `K₀`. Every clause is
an inequality the exponent tables must supply (eq:commonpowers / eq:params rows, App. A):
`ρ > 1`, `ρ < α(d-1)` (l.1896), `0 < δ < 1`, `N^{-K₀} ≤ M ≤ H ≤ N^{-κ}` (`M < H ≤ h`, l.1846),
`M ≤ r₀`, `δ_M ≤ N^{-κ}` (`sup δ_L = o(1)`, l.1885), the fifth commonpowers inequality (l.1897-1898)
and `H² ≤ N^{-δ/3-κ}` ("decrease δ so that H² = o(N^{-δ/3})", l.1946). -/
@[expose] def ShiftRegime (d : ℕ) (e κ K₀ r₀ δ N H M : ℝ) : Prop :=
  2 ≤ N ∧ 1 < rho d e ∧ rho d e < alpha d e * ((d : ℝ) - 1) ∧ 0 < δ ∧ δ < 1 ∧
    N ^ (-K₀) ≤ M ∧ M ≤ H ∧ H ≤ N ^ (-κ) ∧ M ≤ r₀ ∧
    deltaL N δ H α M ≤ N ^ (-κ) ∧
    (N ^ (-1 + δ) * H) ^ (d - 1) * M ^ (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ H ∧
    H ^ 2 ≤ N ^ (-(δ / 3) - κ)
  where α := alpha d e

/-- The good event eq:good (l.1925-1931) for the sources `src`, uniform in the target `z`: threshold
`N^{-δ/4}` for `J^H`, and threshold one for the far scales (used for `|U| ≤ C`, l.1969-1974). -/
@[expose] def GoodEvent (a e r₀ δ H M : ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (Z : Config d N) : Prop :=
  (∀ z : Phase d, ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, Jmaj N δ H (alpha d e) M r₀ Zf t z (Z k) ≤
      a * (N : ℝ) ^ (-(δ / 4))) ∧
    ∀ z : Phase d, ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, Jfar H (alpha d e) r₀ Zf t z (Z k) ≤ a

/-- Partial derivative in the position of label `k`. -/
@[expose] def updX {N : ℕ} (Z : Config d N) (k : Fin N) (x : Pos d) : Config d N :=
  Function.update Z k (x, (Z k).2)
/-- Partial derivative in the velocity of label `k`. -/
@[expose] def updV {N : ℕ} (Z : Config d N) (k : Fin N) (v : Pos d) : Config d N :=
  Function.update Z k ((Z k).1, v)

/-- Pointwise (upper) Lipschitz bound of `F` at `Z` in the position of label `k`: the form in which
eq:UD / eq:ED are consumed (it bounds `‖∂_{x_k} F‖` wherever `F` is differentiable, e.g. via C's
`LemFieldderShiftDiff` for `k ≠ i` and Rademacher for `k = i`). -/
@[expose] def CalmX {N : ℕ} {V : Type*} [NormedAddCommGroup V] (F : Config d N → V) (Z : Config d N)
    (k : Fin N) (L : ℝ) : Prop :=
  ∀ᶠ x in nhds (Z k).1, ‖F (updX Z k x) - F Z‖ ≤ L * ‖x - (Z k).1‖
/-- Velocity analogue of `CalmX`. -/
@[expose] def CalmV {N : ℕ} {V : Type*} [NormedAddCommGroup V] (F : Config d N → V) (Z : Config d N)
    (k : Fin N) (L : ℝ) : Prop :=
  ∀ᶠ v in nhds (Z k).2, ‖F (updV Z k v) - F Z‖ ≤ L * ‖v - (Z k).2‖

/-! ### S1a: pointwise facts on the smooth steps and majorants -/

theorem stepDown_nonneg (a b x : ℝ) : 0 ≤ stepDown a b x := Real.smoothTransition.nonneg _
theorem stepDown_le_one (a b x : ℝ) : stepDown a b x ≤ 1 := Real.smoothTransition.le_one _
theorem stepUp_nonneg (a b x : ℝ) : 0 ≤ stepUp a b x := Real.smoothTransition.nonneg _
theorem stepUp_le_one (a b x : ℝ) : stepUp a b x ≤ 1 := Real.smoothTransition.le_one _

theorem stepDown_eq_one {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : stepDown a b x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
theorem stepDown_eq_zero {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : stepDown a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem stepUp_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : stepUp a b x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
theorem stepUp_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : stepUp a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem contDiff_stepDown {a b : ℝ} {n : ℕ∞} : ContDiff ℝ n (stepDown a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
theorem contDiff_stepUp {a b : ℝ} {n : ℕ∞} : ContDiff ℝ n (stepUp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem posMaj_nonneg (L : ℝ) (y : Pos d) : 0 ≤ posMaj L y := stepDown_nonneg _ _ _
theorem posMaj_le_one (L : ℝ) (y : Pos d) : posMaj L y ≤ 1 := stepDown_le_one _ _ _
/-- `1{|y| ≤ 2L} ≤ posMaj L y`. -/
theorem posMaj_eq_one {L : ℝ} (hL : 0 < L) {y : Pos d} (hy : ‖y‖ ≤ 2 * L) : posMaj L y = 1 :=
  stepDown_eq_one (by nlinarith) (by nlinarith [norm_nonneg y])
/-- `posMaj L` vanishes outside `|y| < 3L`. -/
theorem posMaj_eq_zero {L : ℝ} (hL : 0 < L) {y : Pos d} (hy : 3 * L ≤ ‖y‖) : posMaj L y = 0 :=
  stepDown_eq_zero (by nlinarith) (by nlinarith)

theorem fastMaj_nonneg (δL : ℝ) (p : Pos d) : 0 ≤ fastMaj δL p := stepUp_nonneg _ _ _
theorem fastMaj_le_one (δL : ℝ) (p : Pos d) : fastMaj δL p ≤ 1 := stepUp_le_one _ _ _
/-- `1{|p| ≥ δ} ≤ fastMaj δ p`. -/
theorem fastMaj_eq_one {δL : ℝ} (hδ : 0 < δL) {p : Pos d} (hp : δL ≤ ‖p‖) : fastMaj δL p = 1 :=
  stepUp_eq_one (by nlinarith) (by nlinarith)
/-- `fastMaj δ` vanishes on `|p| ≤ δ/2`. -/
theorem fastMaj_eq_zero {δL : ℝ} (hδ : 0 < δL) {p : Pos d} (hp : ‖p‖ ≤ δL / 2) : fastMaj δL p = 0 :=
  stepUp_eq_zero (by nlinarith) (by nlinarith [norm_nonneg p])

theorem bandMaj_nonneg (δL : ℝ) (p : Pos d) : 0 ≤ bandMaj δL p :=
  mul_nonneg (fastMaj_nonneg _ _) (stepDown_nonneg _ _ _)
theorem bandMaj_le_one (δL : ℝ) (p : Pos d) : bandMaj δL p ≤ 1 :=
  mul_le_one₀ (fastMaj_le_one _ _) (stepDown_nonneg _ _ _) (stepDown_le_one _ _ _)
/-- `1{δ ≤ |p| ≤ 2δ} ≤ bandMaj δ p`. -/
theorem bandMaj_eq_one {δL : ℝ} (hδ : 0 < δL) {p : Pos d} (h1 : δL ≤ ‖p‖) (h2 : ‖p‖ ≤ 2 * δL) :
    bandMaj δL p = 1 := by
  rw [bandMaj, fastMaj_eq_one hδ h1, stepDown_eq_one (by nlinarith) (by nlinarith [norm_nonneg p]),
    mul_one]
/-- `bandMaj δ` vanishes outside `δ/2 < |p| < 3δ`. -/
theorem bandMaj_eq_zero_of_le {δL : ℝ} (hδ : 0 < δL) {p : Pos d} (hp : ‖p‖ ≤ δL / 2) :
    bandMaj δL p = 0 := by rw [bandMaj, fastMaj_eq_zero hδ hp, zero_mul]
theorem bandMaj_eq_zero_of_ge {δL : ℝ} (hδ : 0 < δL) {p : Pos d} (hp : 3 * δL ≤ ‖p‖) :
    bandMaj δL p = 0 := by rw [bandMaj, stepDown_eq_zero (by nlinarith) (by nlinarith), mul_zero]

theorem contDiff_posMaj {L : ℝ} {n : ℕ∞} : ContDiff ℝ n (posMaj (d := d) L) :=
  contDiff_stepDown.comp (contDiff_norm_sq ℝ)
theorem contDiff_fastMaj {δL : ℝ} {n : ℕ∞} : ContDiff ℝ n (fastMaj (d := d) δL) :=
  contDiff_stepUp.comp (contDiff_norm_sq ℝ)
theorem contDiff_bandMaj {δL : ℝ} {n : ℕ∞} : ContDiff ℝ n (bandMaj (d := d) δL) :=
  contDiff_fastMaj.mul (contDiff_stepDown.comp (contDiff_norm_sq ℝ))

end KineticRiesz.Impl.LaneC.ShiftsAux
