module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scattering angle of an isolated pair (sec:isolated, l.5852-5901), planar complex form

For `z : ℝ → ℂ` with `z'' = k(t) z` (a central force), we prove:
* the angular momentum `Im(z̄ z')` is conserved;
* `(‖z‖²)' = 2 Re(z̄ z')` and `(Re(z̄ z'))' = ‖z'‖² + k ‖z‖²`;
* for the Riesz case `k = κ ‖z‖^{-s-2}` (`s > 0`), the energy `‖z'‖² + (2κ/s) ‖z‖^{-s}` is conserved.

Later sections derive the velocity limit `z'(t) → p e^{iθ}` with `θ` given by eq:angle.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG.PairAngle

open Complex Filter Topology Set MeasureTheory

variable {z z' : ℝ → ℂ} {k : ℝ → ℝ}

theorem star_mul_self_eq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [← starRingEnd_apply, conj_mul']; push_cast; rfl

/-- Along `z'' = k z`, `z̄ z'` has the real derivative `‖z'‖² + k ‖z‖²`. -/
theorem hasDerivAt_conj_mul (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' ((k t : ℂ) * z t) t) (t : ℝ) :
    HasDerivAt (fun t => star (z t) * z' t) ((‖z' t‖ ^ 2 + k t * ‖z t‖ ^ 2 : ℝ) : ℂ) t := by
  have h := ((hz t).star).mul (hz' t)
  convert h using 1
  rw [show star (z t) * ((k t : ℂ) * z t) = (k t : ℂ) * (star (z t) * z t) by ring,
    star_mul_self_eq, star_mul_self_eq]
  push_cast; ring

/-- Conservation of angular momentum `Im(z̄ z')`. -/
theorem im_conj_mul_const (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' ((k t : ℂ) * z t) t) (t t₀ : ℝ) :
    (star (z t) * z' t).im = (star (z t₀) * z' t₀).im := by
  have hd : ∀ t, HasDerivAt (fun t => (star (z t) * z' t).im) 0 t := fun t => by
    have h2 : HasDerivAt (fun t => (star (z t) * z' t).im)
        (((‖z' t‖ ^ 2 + k t * ‖z t‖ ^ 2 : ℝ) : ℂ).im) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conj_mul hz hz' t)
    rwa [Complex.ofReal_im] at h2
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t t₀

/-- `(Re(z̄ z'))' = ‖z'‖² + k ‖z‖²`. -/
theorem hasDerivAt_re_conj_mul (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' ((k t : ℂ) * z t) t) (t : ℝ) :
    HasDerivAt (fun t => (star (z t) * z' t).re) (‖z' t‖ ^ 2 + k t * ‖z t‖ ^ 2) t := by
  have h2 : HasDerivAt (fun t => (star (z t) * z' t).re)
      (((‖z' t‖ ^ 2 + k t * ‖z t‖ ^ 2 : ℝ) : ℂ).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conj_mul hz hz' t)
  rwa [Complex.ofReal_re] at h2

theorem inner_eq_re_conj_mul (a b : ℂ) : inner ℝ a b = (star a * b).re := by
  rw [Complex.inner, mul_comm, ← starRingEnd_apply]

/-- `(‖z‖²)' = 2 Re(z̄ z')`. -/
theorem hasDerivAt_normSq (hz : ∀ t, HasDerivAt z (z' t) t) (t : ℝ) :
    HasDerivAt (fun t => ‖z t‖ ^ 2) (2 * (star (z t) * z' t).re) t := by
  have h := (hz t).norm_sq
  rwa [inner_eq_re_conj_mul] at h

theorem rpow_neg_s_eq {s x : ℝ} (hx : 0 ≤ x) : x ^ (-s) = (x ^ 2) ^ (-s / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; ring_nf

theorem inv_rpow_s_add_two_eq {s x : ℝ} (hx : 0 ≤ x) :
    (x ^ (s + 2))⁻¹ = (x ^ 2) ^ (-s / 2 - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_neg hx]; norm_num; ring_nf

/-- Energy conservation for `z'' = κ ‖z‖^{-s-2} z`, `s > 0`, `z ≠ 0`. -/
theorem energy_const {κ s : ℝ} (hs : 0 < s) (hne : ∀ t, z t ≠ 0) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' (((κ * (‖z t‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) * z t) t) (t t₀ : ℝ) :
    ‖z' t‖ ^ 2 + 2 * κ / s * ‖z t‖ ^ (-s) = ‖z' t₀‖ ^ 2 + 2 * κ / s * ‖z t₀‖ ^ (-s) := by
  have hd : ∀ t, HasDerivAt (fun t => ‖z' t‖ ^ 2 + 2 * κ / s * ‖z t‖ ^ (-s)) 0 t := fun t => by
    have hρ := hasDerivAt_normSq hz t
    have hpos : ‖z t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hne t))
    have h1 := (hz' t).norm_sq
    have h2 := (hρ.rpow_const (p := -s / 2) (Or.inl hpos)).const_mul (2 * κ / s)
    have h3 := h1.add h2
    have heq : (fun t => ‖z' t‖ ^ 2 + 2 * κ / s * ‖z t‖ ^ (-s)) =
        fun t => ‖z' t‖ ^ 2 + 2 * κ / s * (‖z t‖ ^ 2) ^ (-s / 2) := by
      funext t; rw [rpow_neg_s_eq (norm_nonneg _)]
    rw [heq]
    convert h3 using 1
    rw [inner_eq_re_conj_mul, show star (z' t) * (((κ * (‖z t‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) * z t) =
      ((κ * (‖z t‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) * star (star (z t) * z' t) by
        rw [star_mul, star_star]; ring]
    rw [Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re, inv_rpow_s_add_two_eq (norm_nonneg _)]
    have : (‖z t‖ ^ 2) ^ (-s / 2 - 1) = (‖z t‖ ^ 2) ^ (-s / 2 - 1) := rfl
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t t₀

/-! ## The forward problem for `s > 0` (closest approach at time `0`, l.5852-5855) -/

/-- Closest-approach radius `r₀ = (2κ/(s p² η))^{1/s}` (l.5853). -/
@[expose] def rZero (κ s p η : ℝ) : ℝ := (2 * κ / (s * p ^ 2 * η)) ^ (1 / s)

/-- The isolated-pair relative motion in the plane of `A, B`, written as `z = ⟪y,A⟫ + i ⟪y,B⟫`:
`z'' = κ |z|^{-s-2} z`, starting at closest approach `z(0) = r₀`, `z'(0) = i p √(1-η)`. -/
structure IsRieszPair (κ s p η : ℝ) (z z' : ℝ → ℂ) : Prop where
  hκ : 0 < κ
  hs : 0 < s
  hp : 0 < p
  hη0 : 0 < η
  hη1 : η < 1
  ne : ∀ t, z t ≠ 0
  dz : ∀ t, HasDerivAt z (z' t) t
  ddz : ∀ t, HasDerivAt z' (((κ * (‖z t‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) * z t) t
  init : z 0 = (rZero κ s p η : ℂ)
  initv : z' 0 = ((p * Real.sqrt (1 - η) : ℝ) : ℂ) * I

namespace IsRieszPair

variable {κ s p η : ℝ} (h : IsRieszPair κ s p η z z')
include h

theorem rZero_pos : 0 < rZero κ s p η := by
  have := h.hκ; have := h.hs; have := h.hp; have := h.hη0
  unfold rZero; positivity

theorem rZero_rpow_neg : rZero κ s p η ^ (-s) = s * p ^ 2 * η / (2 * κ) := by
  have := h.hκ; have := h.hs; have := h.hp; have := h.hη0
  unfold rZero
  rw [← Real.rpow_mul (by positivity), show 1 / s * -s = -1 by field_simp, Real.rpow_neg_one, inv_div]

/-- Energy: `‖z'‖² + (2κ/s) ‖z‖^{-s} = p²`. -/
theorem energy (t : ℝ) : ‖z' t‖ ^ 2 + 2 * κ / s * ‖z t‖ ^ (-s) = p ^ 2 := by
  rw [energy_const h.hs h.ne h.dz h.ddz t 0, h.init, h.initv]
  have := h.hκ; have := h.hs; have := h.hη0; have := h.hη1
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos h.rZero_pos, h.rZero_rpow_neg, sq_abs, mul_pow,
    Real.sq_sqrt (by linarith)]
  field_simp
  ring

/-- Angular momentum `Im(z̄ z') = L = r₀ p √(1-η)`. -/
theorem angmom (t : ℝ) : (star (z t) * z' t).im = rZero κ s p η * (p * Real.sqrt (1 - η)) := by
  rw [im_conj_mul_const h.dz h.ddz t 0, h.init, h.initv]
  simp [Complex.mul_im]

theorem re_zero : (star (z 0) * z' 0).re = 0 := by
  rw [h.init, h.initv]; simp [Complex.mul_re]

theorem coef_pos (t : ℝ) : 0 < κ * (‖z t‖ ^ (s + 2))⁻¹ := by
  have := h.hκ
  have : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  positivity

/-- `g = Re(z̄ z')` is strictly increasing with `g 0 = 0`. -/
theorem re_pos {t : ℝ} (ht : 0 < t) : 0 < (star (z t) * z' t).re := by
  have hmono : StrictMono fun t => (star (z t) * z' t).re := by
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(hasDerivAt_re_conj_mul h.dz h.ddz t).deriv]
    have := h.coef_pos t
    have : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
    positivity
  have h2 : (star (z 0) * z' 0).re < (star (z t) * z' t).re := hmono ht
  rwa [h.re_zero] at h2

omit h in
theorem mono_from_zero {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hpos : ∀ t, 0 < t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : f 0 ≤ f t := by
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(hf x).deriv]
    exact hpos x hx
  exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- `‖z t‖ ≥ r₀` for `t ≥ 0`. -/
theorem norm_ge {t : ℝ} (ht : 0 ≤ t) : rZero κ s p η ≤ ‖z t‖ := by
  have h1 := mono_from_zero (f := fun t => ‖z t‖ ^ 2) (hasDerivAt_normSq h.dz)
    (fun t ht => by have := h.re_pos ht; positivity) ht
  rw [h.init, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.rZero_pos] at h1
  by_contra hlt
  rw [not_le] at hlt
  have := h.rZero_pos
  nlinarith [norm_nonneg (z t)]

/-- `‖z'‖² ≥ p²(1-η)` for `t ≥ 0`. -/
theorem speed_sq_ge {t : ℝ} (ht : 0 ≤ t) : p ^ 2 * (1 - η) ≤ ‖z' t‖ ^ 2 := by
  have e := h.energy t
  have hr := h.norm_ge ht
  have hκ := h.hκ; have hs := h.hs
  have h1 : ‖z t‖ ^ (-s) ≤ rZero κ s p η ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos h.rZero_pos hr (by linarith)
  rw [h.rZero_rpow_neg] at h1
  have h2 : 2 * κ / s * ‖z t‖ ^ (-s) ≤ 2 * κ / s * (s * p ^ 2 * η / (2 * κ)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * κ / s * (s * p ^ 2 * η / (2 * κ)) = p ^ 2 * η := by field_simp
  nlinarith

/-- `Re(z̄ z') ≥ p²(1-η) t` for `t ≥ 0`. -/
theorem re_ge {t : ℝ} (ht : 0 ≤ t) : p ^ 2 * (1 - η) * t ≤ (star (z t) * z' t).re := by
  have hd : ∀ t, HasDerivAt (fun t => (star (z t) * z' t).re - p ^ 2 * (1 - η) * t)
      (‖z' t‖ ^ 2 + κ * (‖z t‖ ^ (s + 2))⁻¹ * ‖z t‖ ^ 2 - p ^ 2 * (1 - η)) t := fun t => by
    have := (hasDerivAt_re_conj_mul h.dz h.ddz t).sub ((hasDerivAt_id' t).const_mul (p ^ 2 * (1 - η)))
    convert this using 1; ring
  have := mono_from_zero hd (fun t ht => by
    have := h.speed_sq_ge ht.le
    have := h.coef_pos t
    nlinarith [sq_nonneg ‖z t‖]) ht
  simp only [mul_zero, sub_zero, h.re_zero] at this
  linarith

/-- `‖z‖² ≥ r₀² + p²(1-η) t²` for `t ≥ 0`. -/
theorem normSq_ge {t : ℝ} (ht : 0 ≤ t) :
    rZero κ s p η ^ 2 + p ^ 2 * (1 - η) * t ^ 2 ≤ ‖z t‖ ^ 2 := by
  have hd : ∀ t, HasDerivAt (fun t => ‖z t‖ ^ 2 - p ^ 2 * (1 - η) * t ^ 2)
      (2 * (star (z t) * z' t).re - p ^ 2 * (1 - η) * (2 * t)) t := fun t => by
    have := (hasDerivAt_normSq h.dz t).sub ((hasDerivAt_pow 2 t).const_mul (p ^ 2 * (1 - η)))
    convert this using 1; push_cast; ring
  have := mono_from_zero hd (fun t ht => by have := h.re_ge ht.le; linarith) ht
  rw [h.init, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at this
  linarith

/-! ### The direction `e = z/|z|` rotates with angular speed `L/|z|²` -/

theorem continuous_z : Continuous z := continuous_iff_continuousAt.2 fun t => (h.dz t).continuousAt

theorem continuous_angvel : Continuous fun t => rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖ ^ 2 :=
  continuous_const.div (h.continuous_z.norm.pow 2) fun t => pow_ne_zero _ (norm_ne_zero_iff.2 (h.ne t))

theorem hasDerivAt_norm (t : ℝ) :
    HasDerivAt (fun t => ‖z t‖) ((star (z t) * z' t).re / ‖z t‖) t := by
  have hρ := (hasDerivAt_normSq h.dz t).sqrt (pow_ne_zero _ (norm_ne_zero_iff.2 (h.ne t)))
  have heq : (fun t => Real.sqrt (‖z t‖ ^ 2)) = fun t => ‖z t‖ := by
    funext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _)] at hρ
  convert hρ using 1
  field_simp

theorem conj_mul_eq (t : ℝ) : star (z t) * z' t =
    (((star (z t) * z' t).re : ℝ) : ℂ) + ((rZero κ s p η * (p * Real.sqrt (1 - η)) : ℝ) : ℂ) * I := by
  rw [← h.angmom t]; exact (Complex.re_add_im _).symm

theorem deriv_eq (t : ℝ) : z' t = z t * (star (z t) * z' t) / ((‖z t‖ : ℂ) ^ 2) := by
  have hn : ((‖z t‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne t)
  rw [← mul_assoc, ← starRingEnd_apply, mul_conj']
  field_simp

/-- `e = z/|z|` satisfies `e' = i (L/|z|²) e`. -/
theorem hasDerivAt_dir (t : ℝ) :
    HasDerivAt (fun t => z t * ((‖z t‖ : ℂ))⁻¹)
      (I * ((rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖ ^ 2 : ℝ) : ℂ) *
        (z t * ((‖z t‖ : ℂ))⁻¹)) t := by
  have hn : ((‖z t‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne t)
  have hd := (h.dz t).mul ((h.hasDerivAt_norm t).ofReal_comp.inv hn)
  convert hd using 1
  have e1 := h.deriv_eq t
  rw [h.conj_mul_eq t] at e1
  simp only [Pi.inv_apply]
  generalize (star (z t) * z' t).re = R at e1 ⊢
  rw [e1]
  push_cast
  field_simp
  ring

/-- The angle `Φ(t) = ∫₀ᵗ L/|z|²`. -/
@[expose] def angle (κ s p η : ℝ) (z : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z τ‖ ^ 2

theorem hasDerivAt_angle (t : ℝ) :
    HasDerivAt (angle κ s p η z) (rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖ ^ 2) t :=
  (h.continuous_angvel.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `z/|z| = exp(i Φ)`. -/
theorem dir_eq (t : ℝ) : z t * ((‖z t‖ : ℂ))⁻¹ = Complex.exp (I * (angle κ s p η z t : ℂ)) := by
  set L := rZero κ s p η * (p * Real.sqrt (1 - η))
  have hF : ∀ t, HasDerivAt (fun t => z t * ((‖z t‖ : ℂ))⁻¹ *
      Complex.exp (-(I * (angle κ s p η z t : ℂ)))) 0 t := fun t => by
    have h1 := h.hasDerivAt_dir t
    have h2 := (((h.hasDerivAt_angle t).ofReal_comp).const_mul I).neg.cexp
    have h3 := h1.mul h2
    convert h3 using 1
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) t 0
  have h0 : z 0 * ((‖z 0‖ : ℂ))⁻¹ * Complex.exp (-(I * (angle κ s p η z 0 : ℂ))) = 1 := by
    have hr := h.rZero_pos
    rw [h.init, angle, intervalIntegral.integral_same, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    exact mul_inv_cancel₀ (by exact_mod_cast hr.ne')
  rw [h0] at hc
  have := congrArg (· * Complex.exp (I * (angle κ s p η z t : ℂ))) hc
  simp only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at this
  exact this

/-! ### Limits as `t → +∞` -/

theorem c0_pos : 0 < p ^ 2 * (1 - η) := by
  have := h.hp; have := h.hη1; have : 0 < 1 - η := by linarith
  positivity

theorem L_pos : 0 < rZero κ s p η * (p * Real.sqrt (1 - η)) := by
  have := h.rZero_pos; have := h.hp
  have : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.2 (by linarith [h.hη1])
  positivity

/-- The angular speed is integrable on `(0, ∞)`. -/
theorem integrableOn_angvel :
    IntegrableOn (fun t => rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖ ^ 2) (Ioi 0) := by
  set L := rZero κ s p η * (p * Real.sqrt (1 - η))
  set r₀ := rZero κ s p η
  set c₀ := p ^ 2 * (1 - η)
  have hr : 0 < r₀ := h.rZero_pos
  have hc : 0 < c₀ := h.c0_pos
  have hL : 0 < L := h.L_pos
  set b := Real.sqrt (c₀ / r₀ ^ 2)
  have hb : b ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hb2 : b ^ 2 = c₀ / r₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hg : Integrable fun t : ℝ => L / r₀ ^ 2 * (1 + (b * t) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hb).const_mul _
  refine (hg.integrableOn).mono' (h.continuous_angvel.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hge := h.normSq_ge (le_of_lt ht)
  have hpos : 0 < ‖z t‖ ^ 2 := pow_pos (norm_pos_iff.2 (h.ne t)) 2
  rw [Real.norm_of_nonneg (by positivity), mul_pow, hb2]
  rw [div_le_iff₀ hpos]
  have h1 : (1 + c₀ / r₀ ^ 2 * t ^ 2) = (r₀ ^ 2 + c₀ * t ^ 2) / r₀ ^ 2 := by field_simp
  rw [h1, inv_div]
  have h2 : L / r₀ ^ 2 * (r₀ ^ 2 / (r₀ ^ 2 + c₀ * t ^ 2)) = L / (r₀ ^ 2 + c₀ * t ^ 2) := by
    field_simp
  rw [h2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- `Φ∞ = ∫_{(0,∞)} L/|z|²`. -/
@[expose] def angleInf (κ s p η : ℝ) (z : ℝ → ℂ) : ℝ :=
  ∫ t in Ioi 0, rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖ ^ 2

theorem tendsto_angle : Tendsto (angle κ s p η z) atTop (𝓝 (angleInf κ s p η z)) :=
  intervalIntegral_tendsto_integral_Ioi 0 h.integrableOn_angvel tendsto_id

theorem tendsto_norm : Tendsto (fun t => ‖z t‖) atTop atTop := by
  have hc := h.c0_pos
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop (Real.sqrt_pos.2 hc)))
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hge := h.normSq_ge ht
  have hr := h.rZero_pos
  have : Real.sqrt (p ^ 2 * (1 - η) * t ^ 2) ≤ ‖z t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (z t))]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_mul hc.le, Real.sqrt_sq ht] at this

theorem tendsto_speed_sq : Tendsto (fun t => ‖z' t‖ ^ 2) atTop (𝓝 (p ^ 2)) := by
  have h1 := (tendsto_rpow_neg_atTop h.hs).comp h.tendsto_norm
  have h2 := (h1.const_mul (2 * κ / s)).const_sub (p ^ 2)
  simp only [mul_zero, sub_zero] at h2
  refine h2.congr fun t => ?_
  have := h.energy t
  simp only [Function.comp]
  linarith

/-- The velocity limit `z'(t) → p e^{iΦ∞}` as `t → +∞`. -/
theorem tendsto_vel :
    Tendsto z' atTop (𝓝 ((p : ℂ) * Complex.exp (I * (angleInf κ s p η z : ℂ)))) := by
  set L := rZero κ s p η * (p * Real.sqrt (1 - η))
  -- `w = z̄ z' / |z|`
  have hIm : Tendsto (fun t => L / ‖z t‖) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h.tendsto_norm).const_mul L
  have hsq : ∀ t, ((star (z t) * z' t).re / ‖z t‖) ^ 2 = ‖z' t‖ ^ 2 - (L / ‖z t‖) ^ 2 := by
    intro t
    have hn : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t)
    have hnorm : ‖star (z t) * z' t‖ = ‖z t‖ * ‖z' t‖ := by rw [norm_mul, norm_star]
    have hab := Complex.sq_norm (star (z t) * z' t)
    rw [Complex.normSq_apply, hnorm, h.angmom t] at hab
    field_simp
    nlinarith [hab]
  have hRe : Tendsto (fun t => (star (z t) * z' t).re / ‖z t‖) atTop (𝓝 p) := by
    have h1 : Tendsto (fun t => Real.sqrt (‖z' t‖ ^ 2 - (L / ‖z t‖) ^ 2)) atTop
        (𝓝 (Real.sqrt (p ^ 2 - 0 ^ 2))) :=
      (h.tendsto_speed_sq.sub (hIm.pow 2)).sqrt
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero, Real.sqrt_sq h.hp.le] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← hsq t, Real.sqrt_sq (div_nonneg (h.re_pos ht).le (norm_nonneg _))]
  have hw : Tendsto (fun t => (((star (z t) * z' t).re / ‖z t‖ : ℝ) : ℂ) + ((L / ‖z t‖ : ℝ) : ℂ) * I)
      atTop (𝓝 ((p : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
    ((Complex.continuous_ofReal.tendsto p).comp hRe).add
      (((Complex.continuous_ofReal.tendsto 0).comp hIm).mul_const I)
  rw [Complex.ofReal_zero, zero_mul, add_zero] at hw
  have hdir : Tendsto (fun t => Complex.exp (I * (angle κ s p η z t : ℂ))) atTop
      (𝓝 (Complex.exp (I * (angleInf κ s p η z : ℂ)))) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto _).comp
      h.tendsto_angle
  have := hdir.mul hw
  rw [mul_comm] at this
  refine this.congr fun t => ?_
  have hn : ((‖z t‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne t)
  have e1 := h.deriv_eq t
  rw [h.conj_mul_eq t] at e1
  rw [← h.dir_eq t]
  generalize (star (z t) * z' t).re = R at e1 ⊢
  rw [e1]
  simp only [L]
  push_cast
  field_simp

end IsRieszPair

/-! ### Identification of the limiting angle with eq:angle -/

/-- eq:angle (l.5858-5860), literally:
`θ = ∫₀¹ ((1 - η u^s)/(1 - η) - u²)^{-1/2} du`. -/
@[expose] def thetaPos (s η : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ))

theorem rpow_sq_neg_half {y : ℝ} (hy : 0 < y) : (y ^ 2) ^ (-(1 / 2 : ℝ)) = y⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num [Real.rpow_neg_one]

namespace IsRieszPair

variable {κ s p η : ℝ} (h : IsRieszPair κ s p η z z')
include h

theorem re_sq (t : ℝ) : ((star (z t) * z' t).re / ‖z t‖) ^ 2 =
    ‖z' t‖ ^ 2 - (rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖) ^ 2 := by
  have hn : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t)
  have hnorm : ‖star (z t) * z' t‖ = ‖z t‖ * ‖z' t‖ := by rw [norm_mul, norm_star]
  have hab := Complex.sq_norm (star (z t) * z' t)
  rw [Complex.normSq_apply, hnorm, h.angmom t] at hab
  field_simp
  nlinarith [hab]

/-- `(r')² = p²(1 - η(r₀/r)^s - (1-η)(r₀/r)²)` (l.5864-5866). -/
theorem radial_sq (t : ℝ) : ((star (z t) * z' t).re / ‖z t‖) ^ 2 =
    p ^ 2 * (1 - η * (rZero κ s p η / ‖z t‖) ^ s - (1 - η) * (rZero κ s p η / ‖z t‖) ^ 2) := by
  have hr := h.rZero_pos
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  have hE := h.energy t
  have hrs : rZero κ s p η ^ s = 2 * κ / (s * p ^ 2 * η) := by
    have := h.rZero_rpow_neg
    rw [Real.rpow_neg hr.le] at this
    rw [← inv_inv (rZero κ s p η ^ s), this, inv_div]
  rw [Real.rpow_neg hn.le] at hE
  have hsq1 : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt (by linarith [h.hη1])
  have e1 : ‖z' t‖ ^ 2 = p ^ 2 - 2 * κ / s * (‖z t‖ ^ s)⁻¹ := by linarith
  rw [h.re_sq t, e1, Real.div_rpow hr.le hn.le, hrs, div_pow, mul_pow, mul_pow, hsq1]
  have := h.hκ; have := h.hs; have := h.hp; have := h.hη0
  have hρs : 0 < ‖z t‖ ^ s := Real.rpow_pos_of_pos hn s
  field_simp

theorem hasDerivAt_u (t : ℝ) :
    HasDerivAt (fun t => rZero κ s p η / ‖z t‖)
      (-(rZero κ s p η * ((star (z t) * z' t).re / ‖z t‖)) / ‖z t‖ ^ 2) t := by
  have hn : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t)
  have := ((h.hasDerivAt_norm t).inv hn).const_mul (rZero κ s p η)
  convert this using 1
  · funext t; simp [div_eq_mul_inv]
  · ring

theorem strictMonoOn_norm : StrictMonoOn (fun t => ‖z t‖) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuous_z.norm.continuousOn fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(h.hasDerivAt_norm t).deriv]
  exact div_pos (h.re_pos ht) (norm_pos_iff.2 (h.ne t))

theorem norm_zero_eq : ‖z 0‖ = rZero κ s p η := by
  rw [h.init, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.rZero_pos]

theorem injOn_u : InjOn (fun t => rZero κ s p η / ‖z t‖) (Ioi 0) := fun a ha b hb hab => by
  have hr := h.rZero_pos
  have := congrArg (fun x => rZero κ s p η / x) hab
  simp only [div_div_cancel₀ hr.ne'] at this
  exact h.strictMonoOn_norm.injOn (le_of_lt ha) (le_of_lt hb) this

theorem image_u : (fun t => rZero κ s p η / ‖z t‖) '' Ioi 0 = Ioo 0 1 := by
  have hr := h.rZero_pos
  have hn : ∀ t, 0 < ‖z t‖ := fun t => norm_pos_iff.2 (h.ne t)
  ext v; constructor
  · rintro ⟨t, ht, rfl⟩
    have := h.strictMonoOn_norm (mem_Ici.2 le_rfl) (le_of_lt ht) ht
    simp only [h.norm_zero_eq] at this
    exact ⟨div_pos hr (hn t), (div_lt_one (hn t)).2 this⟩
  · rintro ⟨hv0, hv1⟩
    obtain ⟨T, hT1, hT2⟩ :=
      ((h.tendsto_norm.eventually_gt_atTop (rZero κ s p η / v)).and (eventually_ge_atTop 0)).exists
    have hcont : ContinuousOn (fun t => rZero κ s p η / ‖z t‖) (Icc 0 T) :=
      (continuous_const.div h.continuous_z.norm fun t => (hn t).ne').continuousOn
    have hmem : v ∈ Icc (rZero κ s p η / ‖z T‖) (rZero κ s p η / ‖z 0‖) := by
      rw [h.norm_zero_eq, div_self hr.ne']
      refine ⟨?_, hv1.le⟩
      have := (div_lt_iff₀ hv0).1 hT1
      rw [div_le_iff₀ (hn T)]; linarith
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' hT2 hcont hmem
    refine ⟨t, lt_of_le_of_ne ht.1 fun h0 => ?_, htv⟩
    subst h0
    simp only [h.norm_zero_eq, div_self hr.ne'] at htv
    linarith

theorem integrand_eq {t : ℝ} (ht : 0 < t) :
    |(-(rZero κ s p η * ((star (z t) * z' t).re / ‖z t‖)) / ‖z t‖ ^ 2)| *
      ((1 - η * (rZero κ s p η / ‖z t‖) ^ s) / (1 - η) - (rZero κ s p η / ‖z t‖) ^ 2) ^
        (-(1 / 2 : ℝ))
    = rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖ ^ 2 := by
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  have hRpos : 0 < (star (z t) * z' t).re / ‖z t‖ := div_pos (h.re_pos ht) hn
  have hr := h.rZero_pos
  have hp := h.hp
  have h1η : 0 < 1 - η := by linarith [h.hη1]
  have hsq := Real.sqrt_pos.2 h1η
  have hsq1 : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt h1η.le
  have hR2 := h.radial_sq t
  generalize (star (z t) * z' t).re / ‖z t‖ = R at hRpos hR2 ⊢
  generalize rZero κ s p η / ‖z t‖ = u at hR2 ⊢
  have hX : (1 - η * u ^ s) / (1 - η) - u ^ 2 = (R / (p * Real.sqrt (1 - η))) ^ 2 := by
    rw [div_pow, mul_pow, hsq1, hR2]
    field_simp
  have hneg : -(rZero κ s p η * R) / ‖z t‖ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hr hRpos)) (by positivity)
  rw [hX, rpow_sq_neg_half (by positivity), abs_of_neg hneg]
  field_simp

/-- The limiting angle is `θ` of eq:angle. -/
theorem angleInf_eq : angleInf κ s p η z = thetaPos s η := by
  have key := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun t _ => (h.hasDerivAt_u t).hasDerivWithinAt) h.injOn_u
    (fun u => ((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ)))
  rw [h.image_u] at key
  rw [thetaPos, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, key,
    angleInf]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul]
  exact (h.integrand_eq ht).symm

/-- Forward velocity limit with the eq:angle angle: `z'(t) → p e^{iθ}` as `t → +∞`. -/
theorem tendsto_vel_theta :
    Tendsto z' atTop (𝓝 ((p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ)))) := by
  rw [← h.angleInf_eq]; exact h.tendsto_vel

end IsRieszPair

/-! ### Time reversal and the backward limit -/

theorem hasDerivAt_reflect {w w' : ℝ → ℂ} (t : ℝ) (hw : HasDerivAt w (w' (-t)) (-t)) :
    HasDerivAt (fun t => star (w (-t))) (-star (w' (-t))) t := by
  have := (hw.scomp t (hasDerivAt_neg t)).star
  convert this using 1
  · rfl
  · rw [neg_one_smul, star_neg]

namespace IsRieszPair

variable {κ s p η : ℝ} (h : IsRieszPair κ s p η z z')
include h

/-- `t ↦ conj z(-t)` solves the same problem (as `r` is even and `α` odd, l.5876). -/
theorem reflect : IsRieszPair κ s p η (fun t => star (z (-t))) (fun t => -star (z' (-t))) := by
  refine ⟨h.hκ, h.hs, h.hp, h.hη0, h.hη1, fun t => star_ne_zero.2 (h.ne _),
    fun t => hasDerivAt_reflect t (h.dz _), fun t => ?_, ?_, ?_⟩
  · have := (hasDerivAt_reflect (w := z')
      (w' := fun τ => ((κ * (‖z τ‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) * z τ) t (h.ddz _)).neg
    convert this using 1
    simp [Complex.conj_ofReal]
  · simp [h.init, Complex.conj_ofReal]
  · simp [h.initv, Complex.conj_ofReal, Complex.conj_I]

/-- Backward velocity limit: `z'(t) → -p e^{-iθ}` as `t → -∞`. -/
theorem tendsto_vel_theta_atBot :
    Tendsto z' atBot (𝓝 (-(p : ℂ) * Complex.exp (-(I * (thetaPos s η : ℂ))))) := by
  have h3 : Tendsto (fun t => -star (-star (z' (- -t)))) atBot
      (𝓝 (-star ((p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))))) :=
    ((continuous_star.neg.tendsto _).comp
      (h.reflect.tendsto_vel_theta.comp tendsto_neg_atBot_atTop))
  have hv : -star ((p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))) =
      -(p : ℂ) * Complex.exp (-(I * (thetaPos s η : ℂ))) := by
    simp [← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [hv] at h3
  exact h3.congr fun t => by simp

end IsRieszPair

end KineticRiesz.LaneG.PairAngle
