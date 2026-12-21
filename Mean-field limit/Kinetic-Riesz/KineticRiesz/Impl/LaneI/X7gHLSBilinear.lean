module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneI.X7gHLSHedbergCore
public import KineticRiesz.Impl.LaneI.X7gHLSStrongLrFinal
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

set_option autoImplicit false

/-!
# X7g IC.6.0: HLS bilinear bound with kernel `|x-y|^{-3}` (assembly)

Source l.9033-9038 (J_0) and l.9062-9066 (IC.8): `hls_bilinear` (two functions, general admissible exponents)
and its corollary `hls_kernel_three` (f = g, p = r = 2d/(2d-3)). Statements are copied byte-for-byte from
Workers/I/IC6_STATEMENT_v2.txt (sec. 2, approved by A). Proof route (ENNReal, no edge-case split):
pointwise Hedberg (`hedberg_pointwise`), strong L^r bound for the maximal function (`maxFn_strong_lr`),
Hölder with conjugate exponent `q = p/(p-1)`, and the identities `(1-θ) q = r`, `θ = (d-3) r / d`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory
open scoped ENNReal

/-- Exponent identities: `θ = (d-3) r / d` satisfies `0 < 1-θ`, `(1-θ) q = r` for `q = p/(p-1)`,
and `d < 3 (r/(r-1))`. Uses only `1 < p`, `1 < r`, `1/p + 1/r + 3/d = 2`, `4 ≤ d`. -/
lemma hls_exponents_ok {d : ℕ} (hd : 4 ≤ d) {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hpr : 1 / p + 1 / r + 3 / (d : ℝ) = 2) :
    0 < 1 - ((d : ℝ) - 3) * r / (d : ℝ) ∧
      (1 - ((d : ℝ) - 3) * r / (d : ℝ)) * (p / (p - 1)) = r ∧
      (d : ℝ) < 3 * (r / (r - 1)) := by
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
  have hpne : p ≠ 0 := (show (0 : ℝ) < p by linarith).ne'
  have hrne : r ≠ 0 := (show (0 : ℝ) < r by linarith).ne'
  have hp1 : p - 1 ≠ 0 := (show (0 : ℝ) < p - 1 by linarith).ne'
  have hu : p * (1 / p) = 1 := mul_one_div_cancel hpne
  have hv : r * (1 / r) = 1 := mul_one_div_cancel hrne
  have hw : (d : ℝ) * (3 / (d : ℝ)) = 3 := by field_simp
  have hpr2 : (d : ℝ) * r + (d : ℝ) * p = p * r * (2 * (d : ℝ) - 3) := by
    linear_combination (p * r * (d : ℝ)) * hpr - (r * (d : ℝ)) * hu - (p * (d : ℝ)) * hv
      - (p * r) * hw
  have hkey : (1 - ((d : ℝ) - 3) * r / (d : ℝ)) * (p / (p - 1)) = r := by
    have e : 1 - ((d : ℝ) - 3) * r / (d : ℝ) = ((d : ℝ) - ((d : ℝ) - 3) * r) / (d : ℝ) := by
      rw [sub_div, div_self hdne]
    rw [e, div_mul_div_comm, div_eq_iff (mul_ne_zero hdne hp1)]
    linear_combination hpr2
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have h1pos : 0 < 1 - ((d : ℝ) - 3) * r / (d : ℝ) := by
    by_contra h
    push_neg at h
    nlinarith [hkey, hq, hr]
  have h2 : 0 < (d : ℝ) - ((d : ℝ) - 3) * r := by
    have e2 : (1 - ((d : ℝ) - 3) * r / (d : ℝ)) * (d : ℝ) = (d : ℝ) - ((d : ℝ) - 3) * r := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hdne]
    have h3 := mul_pos h1pos hdpos
    linarith [e2, h3]
  have hdr : (d : ℝ) < 3 * (r / (r - 1)) := by
    have hr1 : 0 < r - 1 := by linarith
    have e3 : 3 * (r / (r - 1)) = 3 * r / (r - 1) := by ring
    rw [e3, lt_div_iff₀ hr1]
    nlinarith [h2]
  exact ⟨h1pos, hkey, hdr⟩

/-- `eLpNorm` of a nonnegative real function as a lintegral of `ofReal ∘ f`. -/
lemma eLpNorm_eq_rpow_ofReal {d : ℕ} {f : KineticRiesz.Pos d → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ x, ENNReal.ofReal (f x) ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hfm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hf x)]

/-- Core ENNReal HLS bound (two functions, kernel `|x-y|^{-3}`, general admissible exponents). -/
lemma hls_enn_core {d : ℕ} (hd : 4 ≤ d) {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hpr : 1 / p + 1 / r + 3 / (d : ℝ) = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ F G : KineticRiesz.Pos d → ℝ≥0∞, Measurable F → Measurable G →
      ∫⁻ x, F x * ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
        ≤ ENNReal.ofReal C * (∫⁻ x, F x ^ p) ^ (1 / p) * (∫⁻ y, G y ^ r) ^ (1 / r) := by
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨h1pos, hkey0, hdr⟩ := hls_exponents_ok hd hp hr hpr
  obtain ⟨CH, hCH, hH⟩ := hedberg_pointwise hd hr hdr
  obtain ⟨CM, hCM, hM⟩ := maxFn_strong_lr (show 1 ≤ d by omega) hr
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hpq : Real.HolderConjugate p (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hθ0' : 0 ≤ ((d : ℝ) - 3) * r / (d : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  refine ⟨CH * CM ^ (1 / (p / (p - 1))), mul_pos hCH (Real.rpow_pos_of_pos hCM _), ?_⟩
  intro F G hF hG
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((d : ℝ) - 3) * r / (d : ℝ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ≥0∞, N = (∫⁻ y, G y ^ r) ^ (1 / r) := ⟨_, rfl⟩
  rw [← hθ] at h1pos hkey0 hθ0'
  rw [← hN]
  have hθ0 : 0 ≤ θ := hθ0'
  have h1θ : 0 < 1 - θ := h1pos
  have hkey : (1 - θ) * (p / (p - 1)) = r := hkey0
  have hNr : N ^ r = ∫⁻ y, G y ^ r := by
    rw [hN, ← ENNReal.rpow_mul, one_div_mul_cancel (show r ≠ 0 by linarith), ENNReal.rpow_one]
  have hrq : r * (1 / (p / (p - 1))) = 1 - θ := by
    rw [← hkey, mul_assoc, mul_one_div_cancel hq.ne', mul_one]
  have hJ : (∫⁻ y, G y ^ r) ^ (1 / (p / (p - 1))) = N ^ (1 - θ) := by
    rw [← hNr, ← ENNReal.rpow_mul, hrq]
  have hNθ : N ^ θ * N ^ (1 - θ) = N := by
    rw [← ENNReal.rpow_add_of_nonneg θ (1 - θ) hθ0 h1θ.le, add_sub_cancel, ENNReal.rpow_one]
  have hMθ : Measurable (fun x => (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)) :=
    (measurable_maxFn G).pow_const _
  have hFM : Measurable (fun x => F x * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)) :=
    hF.mul hMθ
  have hstep1 : ∀ x, F x * ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      ≤ F x * (ENNReal.ofReal CH * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ) * N ^ θ) := by
    intro x
    have h := hH x hG
    rw [← hθ, ← hN] at h
    gcongr
  have hstep2 : ∫⁻ x, F x * (ENNReal.ofReal CH * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)
        * N ^ θ)
      = (ENNReal.ofReal CH * N ^ θ) * ∫⁻ x, F x * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ) := by
    rw [← lintegral_const_mul _ hFM]
    refine lintegral_congr fun x => ?_
    ring
  have hholder : ∫⁻ x, F x * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)
      ≤ (∫⁻ x, F x ^ p) ^ (1 / p)
        * (∫⁻ x, ((KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)) ^ (p / (p - 1)))
            ^ (1 / (p / (p - 1))) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hF.aemeasurable hMθ.aemeasurable
  have hpow : ∀ x, ((KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)) ^ (p / (p - 1))
      = (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ r := by
    intro x
    rw [← ENNReal.rpow_mul, hkey]
  have hMr : ∫⁻ x, ((KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)) ^ (p / (p - 1))
      ≤ ENNReal.ofReal CM * ∫⁻ y, G y ^ r :=
    (lintegral_congr hpow).trans_le (hM G hG)
  have hMpart : (∫⁻ x, ((KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)) ^ (p / (p - 1)))
        ^ (1 / (p / (p - 1)))
      ≤ ENNReal.ofReal CM ^ (1 / (p / (p - 1))) * N ^ (1 - θ) := by
    calc (∫⁻ x, ((KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ)) ^ (p / (p - 1)))
          ^ (1 / (p / (p - 1)))
        ≤ (ENNReal.ofReal CM * ∫⁻ y, G y ^ r) ^ (1 / (p / (p - 1))) :=
          ENNReal.rpow_le_rpow hMr (one_div_nonneg.2 hq.le)
      _ = ENNReal.ofReal CM ^ (1 / (p / (p - 1))) * (∫⁻ y, G y ^ r) ^ (1 / (p / (p - 1))) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le)
      _ = ENNReal.ofReal CM ^ (1 / (p / (p - 1))) * N ^ (1 - θ) := by rw [hJ]
  calc ∫⁻ x, F x * ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      ≤ ∫⁻ x, F x * (ENNReal.ofReal CH * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ) * N ^ θ) :=
        lintegral_mono hstep1
    _ = (ENNReal.ofReal CH * N ^ θ) * ∫⁻ x, F x * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - θ) :=
        hstep2
    _ ≤ (ENNReal.ofReal CH * N ^ θ) * ((∫⁻ x, F x ^ p) ^ (1 / p)
          * (ENNReal.ofReal CM ^ (1 / (p / (p - 1))) * N ^ (1 - θ))) :=
        mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul_of_nonneg_left hMpart zero_le)) zero_le
    _ = (ENNReal.ofReal CH * ENNReal.ofReal CM ^ (1 / (p / (p - 1)))) * (∫⁻ x, F x ^ p) ^ (1 / p)
          * (N ^ θ * N ^ (1 - θ)) := by ring
    _ = ENNReal.ofReal (CH * CM ^ (1 / (p / (p - 1)))) * (∫⁻ x, F x ^ p) ^ (1 / p) * N := by
        rw [hNθ, ENNReal.ofReal_mul hCH.le,
          ENNReal.ofReal_rpow_of_nonneg hCM.le (one_div_nonneg.2 hq.le)]

/-- IC.6 (source l.9033-9038 and l.9062-9066, [Lie83]): HLS instance with kernel |x-y|^{-3} on R^d, two functions,
general admissible exponents. -/
theorem hls_bilinear {d : ℕ} (hd : 4 ≤ d) {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hpr : 1 / p + 1 / r + 3 / (d : ℝ) = 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f g : KineticRiesz.Pos d → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → Measurable f → Measurable g →
        ∫⁻ x : KineticRiesz.Pos d, ∫⁻ y : KineticRiesz.Pos d,
            ENNReal.ofReal (f x * g y * ‖x - y‖ ^ (-3 : ℝ))
          ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal r) volume
  := by
  obtain ⟨C, hC, hmain⟩ := hls_enn_core hd hp hr hpr
  refine ⟨C, hC.le, fun f g hf0 hg0 hfm hgm => ?_⟩
  have hF : Measurable (fun x => ENNReal.ofReal (f x)) := hfm.ennreal_ofReal
  have hG : Measurable (fun y => ENNReal.ofReal (g y)) := hgm.ennreal_ofReal
  have hmain' := hmain (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) hF hG
  have hL : ∀ x : KineticRiesz.Pos d, ∫⁻ y, ENNReal.ofReal (f x * g y * ‖x - y‖ ^ (-3 : ℝ))
      = ENNReal.ofReal (f x) * ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * ENNReal.ofReal (g y) := by
    intro x
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (hf0 x) (hg0 y)), ENNReal.ofReal_mul (hf0 x)]
    ring
  rw [eLpNorm_eq_rpow_ofReal hf0 hfm (by linarith), eLpNorm_eq_rpow_ofReal hg0 hgm (by linarith)]
  calc ∫⁻ x : KineticRiesz.Pos d, ∫⁻ y : KineticRiesz.Pos d,
          ENNReal.ofReal (f x * g y * ‖x - y‖ ^ (-3 : ℝ))
      = ∫⁻ x : KineticRiesz.Pos d, ENNReal.ofReal (f x)
          * ∫⁻ y : KineticRiesz.Pos d, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * ENNReal.ofReal (g y) :=
        lintegral_congr hL
    _ ≤ _ := hmain'

/-- Corollary used by IC.7 (l.9033-9038): f = g, p = r = 2d/(2d-3). Derived from hls_bilinear, not a separate claim. -/
theorem hls_kernel_three {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : KineticRiesz.Pos d → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
        ∫⁻ x : KineticRiesz.Pos d, ∫⁻ y : KineticRiesz.Pos d,
            ENNReal.ofReal (f x * f y * ‖x - y‖ ^ (-3 : ℝ))
          ≤ ENNReal.ofReal C *
            (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ) / (2 * (d : ℝ) - 3))) volume) ^ 2
  := by
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := (show (0 : ℝ) < d by linarith).ne'
  have hpos : (0 : ℝ) < 2 * (d : ℝ) - 3 := by linarith
  have hne3 : 2 * (d : ℝ) - 3 ≠ 0 := hpos.ne'
  have hP1 : 1 < 2 * (d : ℝ) / (2 * (d : ℝ) - 3) := (one_lt_div hpos).2 (by linarith)
  have hPpr : 1 / (2 * (d : ℝ) / (2 * (d : ℝ) - 3)) + 1 / (2 * (d : ℝ) / (2 * (d : ℝ) - 3))
      + 3 / (d : ℝ) = 2 := by
    field_simp
    ring
  obtain ⟨C, hC, h⟩ := hls_bilinear hd hP1 hP1 hPpr
  refine ⟨C, hC, fun f hf0 hfm => ?_⟩
  have h2 := h f f hf0 hf0 hfm hfm
  rw [sq, ← mul_assoc]
  exact h2

end KineticRiesz.Impl.LaneI.X7gHLS
