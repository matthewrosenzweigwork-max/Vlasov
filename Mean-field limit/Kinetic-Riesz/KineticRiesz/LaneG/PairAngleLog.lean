module

public import KineticRiesz.LaneG.PairAngle

/-!
# Scattering direction of an isolated pair for `s = 0` (eq:logorbit, l.5888-5912), planar form

For `z'' = κ z/|z|²` with `z(0) = r₀ > 0`, `z'(0) = i v₀`, the speed `|z'|` tends to infinity
(`|z'|² = v₀² + 2κ log(|z|/r₀)`), so only the direction converges:
`z'/|z'| → e^{iθ}` with `θ = ∫₀¹ b/√(b²(1-u²) - 2 log u)`, `b = v₀/√κ` (the source's
"limiting directions of velocity", l.5911-5912).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG.PairAngle

open Complex Filter Topology Set MeasureTheory

variable {z z' : ℝ → ℂ}

/-- The `s = 0` angle (l.5896-5898), literally: `θ = ∫₀¹ b/√(b²(1-u²) - 2 log u)`. -/
@[expose] def thetaLog (b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u)

/-- The planar `s = 0` relative motion: `z'' = κ |z|^{-2} z`, `z(0) = r₀`, `z'(0) = i v₀`. -/
structure IsLogPair (κ r₀ v₀ : ℝ) (z z' : ℝ → ℂ) : Prop where
  hκ : 0 < κ
  hr : 0 < r₀
  hv : 0 < v₀
  ne : ∀ t, z t ≠ 0
  dz : ∀ t, HasDerivAt z (z' t) t
  ddz : ∀ t, HasDerivAt z' (((κ * (‖z t‖ ^ 2)⁻¹ : ℝ) : ℂ) * z t) t
  init : z 0 = (r₀ : ℂ)
  initv : z' 0 = (v₀ : ℂ) * I

namespace IsLogPair

variable {κ r₀ v₀ : ℝ} (h : IsLogPair κ r₀ v₀ z z')
include h

theorem angmom (t : ℝ) : (star (z t) * z' t).im = r₀ * v₀ := by
  rw [im_conj_mul_const h.dz h.ddz t 0, h.init, h.initv]
  simp [Complex.mul_im]

theorem coef_pos (t : ℝ) : 0 < κ * (‖z t‖ ^ 2)⁻¹ := by
  have := h.hκ
  have : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  positivity

/-- Energy: `‖z'‖² - κ log ‖z‖² = v₀² - κ log r₀²`. -/
theorem energy (t : ℝ) :
    ‖z' t‖ ^ 2 - κ * Real.log (‖z t‖ ^ 2) = v₀ ^ 2 - κ * Real.log (r₀ ^ 2) := by
  have hd : ∀ t, HasDerivAt (fun t => ‖z' t‖ ^ 2 - κ * Real.log (‖z t‖ ^ 2)) 0 t := fun t => by
    have hn : ‖z t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (h.ne t))
    have h1 := (h.ddz t).norm_sq
    have h2 := ((hasDerivAt_normSq h.dz t).log hn).const_mul κ
    have h3 := h1.sub h2
    convert h3 using 1
    rw [← Complex.real_smul, inner_smul_right, real_inner_comm, inner_eq_re_conj_mul]
    field_simp
    ring
  rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0,
    h.init, h.initv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h.hr, abs_of_pos h.hv]

theorem re_zero : (star (z 0) * z' 0).re = 0 := by
  rw [h.init, h.initv]; simp [Complex.mul_re]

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

/-- `‖z t‖ ≥ r₀` for `t ≥ 0`. -/
theorem norm_ge {t : ℝ} (ht : 0 ≤ t) : r₀ ≤ ‖z t‖ := by
  have h1 := IsRieszPair.mono_from_zero (f := fun t => ‖z t‖ ^ 2) (hasDerivAt_normSq h.dz)
    (fun t ht => by have := h.re_pos ht; positivity) ht
  rw [h.init, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.hr] at h1
  by_contra hlt
  rw [not_le] at hlt
  have := h.hr
  nlinarith [norm_nonneg (z t)]


/-- `‖z'‖² ≥ v₀²` for `t ≥ 0`. -/
theorem speed_sq_ge {t : ℝ} (ht : 0 ≤ t) : v₀ ^ 2 ≤ ‖z' t‖ ^ 2 := by
  have e := h.energy t
  have hr := h.norm_ge ht
  have := h.hκ
  have hl : Real.log (r₀ ^ 2) ≤ Real.log (‖z t‖ ^ 2) :=
    Real.log_le_log (pow_pos h.hr 2) (pow_le_pow_left₀ h.hr.le hr 2)
  nlinarith

theorem c0_pos : 0 < v₀ ^ 2 := pow_pos h.hv 2

theorem L_pos : 0 < r₀ * v₀ := mul_pos h.hr h.hv

/-- `Re(z̄ z') ≥ v₀² t` for `t ≥ 0`. -/
theorem re_ge {t : ℝ} (ht : 0 ≤ t) : v₀ ^ 2 * t ≤ (star (z t) * z' t).re := by
  have hd : ∀ t, HasDerivAt (fun t => (star (z t) * z' t).re - v₀ ^ 2 * t)
      (‖z' t‖ ^ 2 + κ * (‖z t‖ ^ 2)⁻¹ * ‖z t‖ ^ 2 - v₀ ^ 2) t := fun t => by
    have := (hasDerivAt_re_conj_mul h.dz h.ddz t).sub ((hasDerivAt_id' t).const_mul (v₀ ^ 2))
    convert this using 1; ring
  have := IsRieszPair.mono_from_zero hd (fun t ht => by
    have := h.speed_sq_ge ht.le
    have := h.coef_pos t
    nlinarith [sq_nonneg ‖z t‖]) ht
  simp only [mul_zero, sub_zero, h.re_zero] at this
  linarith

/-- `‖z‖² ≥ r₀² + v₀² t²` for `t ≥ 0`. -/
theorem normSq_ge {t : ℝ} (ht : 0 ≤ t) :
    r₀ ^ 2 + v₀ ^ 2 * t ^ 2 ≤ ‖z t‖ ^ 2 := by
  have hd : ∀ t, HasDerivAt (fun t => ‖z t‖ ^ 2 - v₀ ^ 2 * t ^ 2)
      (2 * (star (z t) * z' t).re - v₀ ^ 2 * (2 * t)) t := fun t => by
    have := (hasDerivAt_normSq h.dz t).sub ((hasDerivAt_pow 2 t).const_mul (v₀ ^ 2))
    convert this using 1; push_cast; ring
  have := IsRieszPair.mono_from_zero hd (fun t ht => by have := h.re_ge ht.le; linarith) ht
  rw [h.init, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at this
  linarith

theorem continuous_z : Continuous z := continuous_iff_continuousAt.2 fun t => (h.dz t).continuousAt

theorem continuous_angvel : Continuous fun t => r₀ * v₀ / ‖z t‖ ^ 2 :=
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
    (((star (z t) * z' t).re : ℝ) : ℂ) + ((r₀ * v₀ : ℝ) : ℂ) * I := by
  rw [← h.angmom t]; exact (Complex.re_add_im _).symm

theorem deriv_eq (t : ℝ) : z' t = z t * (star (z t) * z' t) / ((‖z t‖ : ℂ) ^ 2) := by
  have hn : ((‖z t‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne t)
  rw [← mul_assoc, ← starRingEnd_apply, mul_conj']
  field_simp

/-- `e = z/|z|` satisfies `e' = i (L/|z|²) e`. -/
theorem hasDerivAt_dir (t : ℝ) :
    HasDerivAt (fun t => z t * ((‖z t‖ : ℂ))⁻¹)
      (I * ((r₀ * v₀ / ‖z t‖ ^ 2 : ℝ) : ℂ) *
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
@[expose] def angle (r₀ v₀ : ℝ) (z : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, r₀ * v₀ / ‖z τ‖ ^ 2

theorem hasDerivAt_angle (t : ℝ) :
    HasDerivAt (angle r₀ v₀ z) (r₀ * v₀ / ‖z t‖ ^ 2) t :=
  (h.continuous_angvel.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `z/|z| = exp(i Φ)`. -/
theorem dir_eq (t : ℝ) : z t * ((‖z t‖ : ℂ))⁻¹ = Complex.exp (I * (angle r₀ v₀ z t : ℂ)) := by
  set L := r₀ * v₀
  have hF : ∀ t, HasDerivAt (fun t => z t * ((‖z t‖ : ℂ))⁻¹ *
      Complex.exp (-(I * (angle r₀ v₀ z t : ℂ)))) 0 t := fun t => by
    have h1 := h.hasDerivAt_dir t
    have h2 := (((h.hasDerivAt_angle t).ofReal_comp).const_mul I).neg.cexp
    have h3 := h1.mul h2
    convert h3 using 1
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) t 0
  have h0 : z 0 * ((‖z 0‖ : ℂ))⁻¹ * Complex.exp (-(I * (angle r₀ v₀ z 0 : ℂ))) = 1 := by
    have hr := h.hr
    rw [h.init, angle, intervalIntegral.integral_same, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    exact mul_inv_cancel₀ (by exact_mod_cast hr.ne')
  rw [h0] at hc
  have := congrArg (· * Complex.exp (I * (angle r₀ v₀ z t : ℂ))) hc
  simp only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at this
  exact this

/-- The angular speed is integrable on `(0, ∞)`. -/
theorem integrableOn_angvel :
    IntegrableOn (fun t => r₀ * v₀ / ‖z t‖ ^ 2) (Ioi 0) := by
  set L := r₀ * v₀
  set r₀ := r₀
  set c₀ := v₀ ^ 2
  have hr : 0 < r₀ := h.hr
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
@[expose] def angleInf (r₀ v₀ : ℝ) (z : ℝ → ℂ) : ℝ :=
  ∫ t in Ioi 0, r₀ * v₀ / ‖z t‖ ^ 2

theorem tendsto_angle : Tendsto (angle r₀ v₀ z) atTop (𝓝 (angleInf r₀ v₀ z)) :=
  intervalIntegral_tendsto_integral_Ioi 0 h.integrableOn_angvel tendsto_id

theorem tendsto_norm : Tendsto (fun t => ‖z t‖) atTop atTop := by
  have hc := h.c0_pos
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop (Real.sqrt_pos.2 hc)))
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hge := h.normSq_ge ht
  have hr := h.hr
  have : Real.sqrt (v₀ ^ 2 * t ^ 2) ≤ ‖z t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (z t))]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_mul hc.le, Real.sqrt_sq ht] at this

theorem re_sq (t : ℝ) : ((star (z t) * z' t).re / ‖z t‖) ^ 2 =
    ‖z' t‖ ^ 2 - (r₀ * v₀ / ‖z t‖) ^ 2 := by
  have hn : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t)
  have hnorm : ‖star (z t) * z' t‖ = ‖z t‖ * ‖z' t‖ := by rw [norm_mul, norm_star]
  have hab := Complex.sq_norm (star (z t) * z' t)
  rw [Complex.normSq_apply, hnorm, h.angmom t] at hab
  field_simp
  nlinarith [hab]

theorem hasDerivAt_u (t : ℝ) :
    HasDerivAt (fun t => r₀ / ‖z t‖)
      (-(r₀ * ((star (z t) * z' t).re / ‖z t‖)) / ‖z t‖ ^ 2) t := by
  have hn : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t)
  have := ((h.hasDerivAt_norm t).inv hn).const_mul (r₀)
  convert this using 1
  · funext t; simp [div_eq_mul_inv]
  · ring

theorem strictMonoOn_norm : StrictMonoOn (fun t => ‖z t‖) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuous_z.norm.continuousOn fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(h.hasDerivAt_norm t).deriv]
  exact div_pos (h.re_pos ht) (norm_pos_iff.2 (h.ne t))

theorem norm_zero_eq : ‖z 0‖ = r₀ := by
  rw [h.init, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.hr]

theorem injOn_u : InjOn (fun t => r₀ / ‖z t‖) (Ioi 0) := fun a ha b hb hab => by
  have hr := h.hr
  have := congrArg (fun x => r₀ / x) hab
  simp only [div_div_cancel₀ hr.ne'] at this
  exact h.strictMonoOn_norm.injOn (le_of_lt ha) (le_of_lt hb) this

theorem image_u : (fun t => r₀ / ‖z t‖) '' Ioi 0 = Ioo 0 1 := by
  have hr := h.hr
  have hn : ∀ t, 0 < ‖z t‖ := fun t => norm_pos_iff.2 (h.ne t)
  ext v; constructor
  · rintro ⟨t, ht, rfl⟩
    have := h.strictMonoOn_norm (mem_Ici.2 le_rfl) (le_of_lt ht) ht
    simp only [h.norm_zero_eq] at this
    exact ⟨div_pos hr (hn t), (div_lt_one (hn t)).2 this⟩
  · rintro ⟨hv0, hv1⟩
    obtain ⟨T, hT1, hT2⟩ :=
      ((h.tendsto_norm.eventually_gt_atTop (r₀ / v)).and (eventually_ge_atTop 0)).exists
    have hcont : ContinuousOn (fun t => r₀ / ‖z t‖) (Icc 0 T) :=
      (continuous_const.div h.continuous_z.norm fun t => (hn t).ne').continuousOn
    have hmem : v ∈ Icc (r₀ / ‖z T‖) (r₀ / ‖z 0‖) := by
      rw [h.norm_zero_eq, div_self hr.ne']
      refine ⟨?_, hv1.le⟩
      have := (div_lt_iff₀ hv0).1 hT1
      rw [div_le_iff₀ (hn T)]; linarith
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' hT2 hcont hmem
    refine ⟨t, lt_of_le_of_ne ht.1 fun h0 => ?_, htv⟩
    subst h0
    simp only [h.norm_zero_eq, div_self hr.ne'] at htv
    linarith

/-! ### Identification of the limiting angle and the direction limit -/

/-- `(r')² = v₀²(1 - u²) - 2κ log u` with `u = r₀/r` (l.5900-5901, in unscaled time). -/
theorem radial_sq (t : ℝ) : ((star (z t) * z' t).re / ‖z t‖) ^ 2 =
    v₀ ^ 2 * (1 - (r₀ / ‖z t‖) ^ 2) - 2 * κ * Real.log (r₀ / ‖z t‖) := by
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  have hE := h.energy t
  rw [Real.log_pow, Real.log_pow] at hE
  have e1 : ‖z' t‖ ^ 2 = v₀ ^ 2 + κ * (((2 : ℕ) : ℝ) * Real.log ‖z t‖) -
      κ * (((2 : ℕ) : ℝ) * Real.log r₀) := by linarith
  rw [h.re_sq t, e1, Real.log_div h.hr.ne' hn.ne', div_pow, mul_pow]
  push_cast
  ring

theorem speed_ge {t : ℝ} (ht : 0 ≤ t) : v₀ ≤ ‖z' t‖ :=
  (pow_le_pow_iff_left₀ h.hv.le (norm_nonneg _) two_ne_zero).1 (h.speed_sq_ge ht)

theorem integrand_eq {t : ℝ} (ht : 0 < t) :
    |(-(r₀ * ((star (z t) * z' t).re / ‖z t‖)) / ‖z t‖ ^ 2)| *
      (v₀ / Real.sqrt κ / Real.sqrt ((v₀ / Real.sqrt κ) ^ 2 * (1 - (r₀ / ‖z t‖) ^ 2) -
        2 * Real.log (r₀ / ‖z t‖)))
    = r₀ * v₀ / ‖z t‖ ^ 2 := by
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  have hRpos : 0 < (star (z t) * z' t).re / ‖z t‖ := div_pos (h.re_pos ht) hn
  have hr := h.hr
  have hv := h.hv
  have hκ := h.hκ
  have hsk := Real.sqrt_pos.2 hκ
  have hR2 := h.radial_sq t
  generalize (star (z t) * z' t).re / ‖z t‖ = R at hRpos hR2 ⊢
  generalize r₀ / ‖z t‖ = u at hR2 ⊢
  have hX : (v₀ / Real.sqrt κ) ^ 2 * (1 - u ^ 2) - 2 * Real.log u = (R / Real.sqrt κ) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hκ.le, hR2]
    field_simp
  have hneg : -(r₀ * R) / ‖z t‖ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hr hRpos)) (by positivity)
  rw [hX, Real.sqrt_sq (div_pos hRpos hsk).le, abs_of_neg hneg]
  field_simp

/-- The limiting angle is `θ` of l.5896-5898 with `b = v₀/√κ`. -/
theorem angleInf_eq : angleInf r₀ v₀ z = thetaLog (v₀ / Real.sqrt κ) := by
  have key := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun t _ => (h.hasDerivAt_u t).hasDerivWithinAt) h.injOn_u
    (fun u => v₀ / Real.sqrt κ /
      Real.sqrt ((v₀ / Real.sqrt κ) ^ 2 * (1 - u ^ 2) - 2 * Real.log u))
  rw [h.image_u] at key
  rw [thetaLog, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, key,
    angleInf]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul]
  exact (h.integrand_eq ht).symm

/-- Forward limiting direction: `z'/|z'| → e^{iθ}` as `t → +∞`. -/
theorem tendsto_dir : Tendsto (fun t => z' t / ((‖z' t‖ : ℝ) : ℂ)) atTop
    (𝓝 (Complex.exp (I * (thetaLog (v₀ / Real.sqrt κ) : ℂ)))) := by
  set L := r₀ * v₀ with hLdef
  have hL : 0 < L := h.L_pos
  have hv := h.hv
  have hIm : Tendsto (fun t => L / ‖z t‖) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h.tendsto_norm).const_mul L
  have ha : Tendsto (fun t => L / ‖z t‖ / ‖z' t‖) atTop (𝓝 0) := by
    have hb : Tendsto (fun t => L / ‖z t‖ / v₀) atTop (𝓝 0) := by
      simpa using hIm.div_const v₀
    refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ hb
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_le_div_of_nonneg_left (by positivity) hv (h.speed_ge ht)
  have hR : Tendsto (fun t => (star (z t) * z' t).re / ‖z t‖ / ‖z' t‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => Real.sqrt (1 - (L / ‖z t‖ / ‖z' t‖) ^ 2)) atTop
        (𝓝 (Real.sqrt (1 - 0 ^ 2))) := ((ha.pow 2).const_sub 1).sqrt
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero, Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hz'pos : 0 < ‖z' t‖ := lt_of_lt_of_le hv (h.speed_ge ht.le)
    have hRp : 0 ≤ (star (z t) * z' t).re / ‖z t‖ / ‖z' t‖ := by
      have := h.re_pos ht; positivity
    rw [← Real.sqrt_sq hRp, div_pow ((star (z t) * z' t).re / ‖z t‖), h.re_sq t]
    congr 1
    rw [hLdef]
    field_simp
  have hw : Tendsto (fun t => (((star (z t) * z' t).re / ‖z t‖ / ‖z' t‖ : ℝ) : ℂ) +
      ((L / ‖z t‖ / ‖z' t‖ : ℝ) : ℂ) * I) atTop (𝓝 (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
    ((Complex.continuous_ofReal.tendsto 1).comp hR).add
      (((Complex.continuous_ofReal.tendsto 0).comp ha).mul_const I)
  have hdir : Tendsto (fun t => Complex.exp (I * (angle r₀ v₀ z t : ℂ))) atTop
      (𝓝 (Complex.exp (I * (angleInf r₀ v₀ z : ℂ)))) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto _).comp
      h.tendsto_angle
  have := hdir.mul hw
  rw [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, mul_one, h.angleInf_eq] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hn : ((‖z t‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne t)
  have hz'n : ((‖z' t‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le hv (h.speed_ge ht)).ne'
  have e1 := h.deriv_eq t
  rw [h.conj_mul_eq t] at e1
  rw [← h.dir_eq t]
  generalize (star (z t) * z' t).re = R at e1 ⊢
  generalize ‖z' t‖ = S at hz'n ⊢
  rw [e1, hLdef]
  push_cast
  field_simp

/-- `t ↦ conj z(-t)` solves the same problem. -/
theorem reflect : IsLogPair κ r₀ v₀ (fun t => star (z (-t))) (fun t => -star (z' (-t))) := by
  refine ⟨h.hκ, h.hr, h.hv, fun t => star_ne_zero.2 (h.ne _),
    fun t => hasDerivAt_reflect t (h.dz _), fun t => ?_, ?_, ?_⟩
  · have := (hasDerivAt_reflect (w := z')
      (w' := fun τ => ((κ * (‖z τ‖ ^ 2)⁻¹ : ℝ) : ℂ) * z τ) t (h.ddz _)).neg
    convert this using 1
    simp [Complex.conj_ofReal]
  · simp [h.init, Complex.conj_ofReal]
  · simp [h.initv, Complex.conj_ofReal, Complex.conj_I]

/-- Backward limiting direction: `z'/|z'| → -e^{-iθ}` as `t → -∞`. -/
theorem tendsto_dir_atBot : Tendsto (fun t => z' t / ((‖z' t‖ : ℝ) : ℂ)) atBot
    (𝓝 (-Complex.exp (-(I * (thetaLog (v₀ / Real.sqrt κ) : ℂ))))) := by
  have h3 : Tendsto (fun t => -star (-star (z' (- -t)) / ((‖-star (z' (- -t))‖ : ℝ) : ℂ))) atBot
      (𝓝 (-star (Complex.exp (I * (thetaLog (v₀ / Real.sqrt κ) : ℂ))))) :=
    ((continuous_star.neg.tendsto _).comp (h.reflect.tendsto_dir.comp tendsto_neg_atBot_atTop))
  have hv : -star (Complex.exp (I * (thetaLog (v₀ / Real.sqrt κ) : ℂ))) =
      -Complex.exp (-(I * (thetaLog (v₀ / Real.sqrt κ) : ℂ))) := by
    simp [← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [hv] at h3
  refine h3.congr fun t => ?_
  simp only [neg_neg, norm_neg, star_div₀, star_neg, Complex.star_def,
    Complex.conj_ofReal, neg_div, Complex.conj_conj, Complex.norm_conj]

end IsLogPair

end KineticRiesz.LaneG.PairAngle
