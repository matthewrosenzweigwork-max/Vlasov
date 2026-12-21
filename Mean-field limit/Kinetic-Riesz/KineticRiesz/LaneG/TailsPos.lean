module

public import KineticRiesz.LaneG.PairOrbit

/-!
# sec:isolated#tails for `s > 0` (S5.pair.tails, l.5913-5923)

Quantitative forms of the planar scattering limits (rates in `X = r₀/(v₀ T)`, `v₀ = p√(1-η)`),
then the uniform `N → ∞` statements at `±h = ±N^{-H}` for the pair orbit.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG.PairAngle

open Complex Filter Topology Set

variable {z z' : ℝ → ℂ}

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ)) =
      Complex.exp (I * (b : ℂ)) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf
  rw [h, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

namespace IsRieszPair

variable {κ s p η : ℝ} (h : IsRieszPair κ s p η z z')
include h

theorem v0_pos : 0 < p * Real.sqrt (1 - η) :=
  mul_pos h.hp (Real.sqrt_pos.2 (by linarith [h.hη1]))

theorem v0_sq : (p * Real.sqrt (1 - η)) ^ 2 = p ^ 2 * (1 - η) := by
  rw [mul_pow, Real.sq_sqrt (by linarith [h.hη1])]

theorem v0_le : p * Real.sqrt (1 - η) ≤ p := by
  have : Real.sqrt (1 - η) ≤ 1 := Real.sqrt_le_one.2 (by linarith [h.hη0])
  nlinarith [h.hp]

/-- `|z'| ≤ p`. -/
theorem norm_deriv_le (t : ℝ) : ‖z' t‖ ≤ p := by
  have e := h.energy t
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  have : 0 ≤ 2 * κ / s * ‖z t‖ ^ (-s) := by
    have := h.hκ; have := h.hs; have := Real.rpow_pos_of_pos hn (-s); positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h.hp.le two_ne_zero).1 (by linarith)

/-- `|z(t)| ≤ r₀ + p|t|`. -/
theorem norm_le (t : ℝ) : ‖z t‖ ≤ rZero κ s p η + p * |t| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (h.dz x).hasDerivWithinAt) (fun x _ => h.norm_deriv_le x) (mem_univ 0) (mem_univ t)
  rw [sub_zero, Real.norm_eq_abs] at this
  have h0 : ‖z 0‖ = rZero κ s p η := h.norm_zero_eq
  have := norm_sub_norm_le (z t) (z 0)
  linarith

/-- `|z(t)|² ≥ r₀² + v₀² t²` for all `t`. -/
theorem normSq_ge_all (t : ℝ) : rZero κ s p η ^ 2 + p ^ 2 * (1 - η) * t ^ 2 ≤ ‖z t‖ ^ 2 := by
  rcases le_total 0 t with ht | ht
  · exact h.normSq_ge ht
  · have := h.reflect.normSq_ge (neg_nonneg.2 ht)
    simpa [neg_neg, norm_star, neg_sq] using this

/-- `v₀ t ≤ |z t|` for `t ≥ 0`. -/
theorem v0_mul_le_norm {t : ℝ} (ht : 0 ≤ t) : p * Real.sqrt (1 - η) * t ≤ ‖z t‖ := by
  have h1 := h.normSq_ge ht
  rw [← h.v0_sq] at h1
  have hr := h.rZero_pos
  have hv := h.v0_pos
  nlinarith [norm_nonneg (z t), sq_nonneg (p * Real.sqrt (1 - η) * t - ‖z t‖)]

/-- Angle tail: `0 ≤ Φ∞ - Φ(T) ≤ L/(v₀² T) = r₀/(v₀ T)`. -/
theorem angle_tail {T : ℝ} (hT : 0 < T) :
    |angleInf κ s p η z - angle κ s p η z T| ≤
      rZero κ s p η / (p * Real.sqrt (1 - η) * T) := by
  set L := rZero κ s p η * (p * Real.sqrt (1 - η)) with hLdef
  set v₀ := p * Real.sqrt (1 - η) with hv₀
  have hv := h.v0_pos
  have hL := h.L_pos
  have hr := h.rZero_pos
  -- `Φ` is monotone
  have hmono : Monotone (angle κ s p η z) := by
    refine monotone_of_deriv_nonneg (fun t => (h.hasDerivAt_angle t).differentiableAt) fun t => ?_
    rw [(h.hasDerivAt_angle t).deriv]
    have : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
    positivity
  -- `Φ(t) + L/(v₀² t)` is antitone on `(0, ∞)`
  have hanti : AntitoneOn (fun t => angle κ s p η z t + L / v₀ ^ 2 * t⁻¹) (Ioi 0) := by
    have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => angle κ s p η z t + L / v₀ ^ 2 * t⁻¹)
        (L / ‖z t‖ ^ 2 + L / v₀ ^ 2 * (-(t ^ 2)⁻¹)) t := fun t ht =>
      (h.hasDerivAt_angle t).add ((hasDerivAt_inv (ne_of_gt ht)).const_mul _)
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
    have ht' : (0 : ℝ) < t := ht
    have hge := h.v0_mul_le_norm ht'.le
    have hz : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
    have h1 : (v₀ * t) ^ 2 ≤ ‖z t‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    have h2 : L / ‖z t‖ ^ 2 ≤ L / (v₀ * t) ^ 2 :=
      div_le_div_of_nonneg_left hL.le (by positivity) h1
    have h3 : L / (v₀ * t) ^ 2 = L / v₀ ^ 2 * (t ^ 2)⁻¹ := by field_simp
    linarith
  have hup : angleInf κ s p η z - angle κ s p η z T ≤ L / v₀ ^ 2 * T⁻¹ := by
    have hev : ∀ᶠ t in atTop, angle κ s p η z t - angle κ s p η z T ≤ L / v₀ ^ 2 * T⁻¹ := by
      filter_upwards [eventually_ge_atTop T] with t ht
      have := hanti (mem_Ioi.2 hT) (mem_Ioi.2 (hT.trans_le ht)) ht
      have : 0 ≤ L / v₀ ^ 2 * t⁻¹ := by
        have : 0 < t := hT.trans_le ht
        positivity
      simp only at *
      linarith
    exact le_of_tendsto (h.tendsto_angle.sub_const _) hev
  have hlo : angle κ s p η z T ≤ angleInf κ s p η z :=
    ge_of_tendsto h.tendsto_angle (by
      filter_upwards [eventually_ge_atTop T] with t ht using hmono ht)
  rw [abs_of_nonneg (by linarith)]
  calc _ ≤ L / v₀ ^ 2 * T⁻¹ := hup
    _ = rZero κ s p η / (v₀ * T) := by rw [hLdef]; field_simp

/-- Polar form of the velocity: `z' = e^{iΦ} (R + i L/|z|)`, `R = Re(z̄ z')/|z|`. -/
theorem deriv_polar (t : ℝ) : z' t = Complex.exp (I * (angle κ s p η z t : ℂ)) *
    ((((star (z t) * z' t).re / ‖z t‖ : ℝ) : ℂ) +
      ((rZero κ s p η * (p * Real.sqrt (1 - η)) / ‖z t‖ : ℝ) : ℂ) * I) := by
  have hn : ((‖z t‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne t)
  have e1 := h.deriv_eq t
  rw [h.conj_mul_eq t] at e1
  rw [← h.dir_eq t]
  generalize (star (z t) * z' t).re = R at e1 ⊢
  rw [e1]
  push_cast
  field_simp

/-- Radial speed defect: for `t > 0`, `0 ≤ p - R ≤ p (q^s + q²)`, `q = r₀/|z|`. -/
theorem radial_defect {t : ℝ} (ht : 0 < t) :
    0 ≤ p - (star (z t) * z' t).re / ‖z t‖ ∧
      p - (star (z t) * z' t).re / ‖z t‖ ≤
        p * ((rZero κ s p η / ‖z t‖) ^ s + (rZero κ s p η / ‖z t‖) ^ 2) := by
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  have hR : 0 < (star (z t) * z' t).re / ‖z t‖ := div_pos (h.re_pos ht) hn
  have hR2 := h.radial_sq t
  have hp := h.hp
  have hη0 := h.hη0; have hη1 := h.hη1
  have hq : 0 ≤ rZero κ s p η / ‖z t‖ := div_nonneg h.rZero_pos.le hn.le
  have hqs : 0 ≤ (rZero κ s p η / ‖z t‖) ^ s := Real.rpow_nonneg hq s
  generalize (star (z t) * z' t).re / ‖z t‖ = R at hR hR2 ⊢
  generalize rZero κ s p η / ‖z t‖ = q at hq hqs hR2 ⊢
  have hdef : 0 ≤ η * q ^ s + (1 - η) * q ^ 2 := by
    have : 0 ≤ (1 - η) * q ^ 2 := mul_nonneg (by linarith) (sq_nonneg q)
    have : 0 ≤ η * q ^ s := mul_nonneg hη0.le hqs
    linarith
  have hRp : R ≤ p := by nlinarith
  refine ⟨by linarith, ?_⟩
  have h1 : (p - R) * (p + R) = p ^ 2 * (η * q ^ s + (1 - η) * q ^ 2) := by rw [← sub_eq_zero]; nlinarith
  have h2 : (p - R) * p ≤ p ^ 2 * (η * q ^ s + (1 - η) * q ^ 2) := by nlinarith
  have h3 : η * q ^ s + (1 - η) * q ^ 2 ≤ q ^ s + q ^ 2 := by nlinarith [sq_nonneg q]
  have h4 : p - R ≤ p * (η * q ^ s + (1 - η) * q ^ 2) := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

/-- `q = r₀/|z(t)| ≤ X = r₀/(v₀ t)` for `t > 0`. -/
theorem q_le {t : ℝ} (ht : 0 < t) :
    rZero κ s p η / ‖z t‖ ≤ rZero κ s p η / (p * Real.sqrt (1 - η) * t) :=
  div_le_div_of_nonneg_left h.rZero_pos.le (by have := h.v0_pos; positivity) (h.v0_mul_le_norm ht.le)

/-- Velocity error at `T > 0`: `|z'(T) - p e^{iθ}| ≤ p (2X + X^s + X²)`, `X = r₀/(v₀ T)`. -/
theorem vel_err {T : ℝ} (hT : 0 < T) :
    ‖z' T - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))‖ ≤
      p * (2 * (rZero κ s p η / (p * Real.sqrt (1 - η) * T)) +
        (rZero κ s p η / (p * Real.sqrt (1 - η) * T)) ^ s +
        (rZero κ s p η / (p * Real.sqrt (1 - η) * T)) ^ 2) := by
  set X := rZero κ s p η / (p * Real.sqrt (1 - η) * T) with hX
  set v₀ := p * Real.sqrt (1 - η) with hv₀
  set Φ := angle κ s p η z T with hΦ
  set R := (star (z T) * z' T).re / ‖z T‖ with hRdef
  have hp := h.hp
  have hv := h.v0_pos
  have hr := h.rZero_pos
  have hn : 0 < ‖z T‖ := norm_pos_iff.2 (h.ne T)
  have hX0 : 0 ≤ X := by positivity
  have htail := h.angle_tail hT
  rw [h.angleInf_eq] at htail
  obtain ⟨hd0, hd1⟩ := h.radial_defect hT
  have hq := h.q_le hT
  have hq0 : 0 ≤ rZero κ s p η / ‖z T‖ := by positivity
  have hqs : (rZero κ s p η / ‖z T‖) ^ s ≤ X ^ s := Real.rpow_le_rpow hq0 hq h.hs.le
  have hq2 : (rZero κ s p η / ‖z T‖) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hLρ : rZero κ s p η * v₀ / ‖z T‖ ≤ p * X := by
    have h1 : rZero κ s p η * v₀ / ‖z T‖ = v₀ * (rZero κ s p η / ‖z T‖) := by ring
    rw [h1]
    exact mul_le_mul (h.v0_le) hq (by positivity) hp.le
  have key : z' T - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ)) =
      Complex.exp (I * (Φ : ℂ)) * (((R - p : ℝ) : ℂ) + ((rZero κ s p η * v₀ / ‖z T‖ : ℝ) : ℂ) * I) +
        (p : ℂ) * (Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (thetaPos s η : ℂ))) := by
    rw [h.deriv_polar T, hRdef, hΦ, hv₀]; push_cast; ring
  rw [key]
  have hexp : ‖Complex.exp (I * (Φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hin : ‖((R - p : ℝ) : ℂ) + ((rZero κ s p η * v₀ / ‖z T‖ : ℝ) : ℂ) * I‖ ≤
      |R - p| + rZero κ s p η * v₀ / ‖z T‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ rZero κ s p η * v₀ / ‖z T‖)]
  have hdiff : ‖Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (thetaPos s η : ℂ))‖ ≤ X := by
    refine (norm_exp_sub_exp_le _ _).trans ?_
    rw [abs_sub_comm]; exact htail
  calc _ ≤ ‖Complex.exp (I * (Φ : ℂ)) * (((R - p : ℝ) : ℂ) +
          ((rZero κ s p η * v₀ / ‖z T‖ : ℝ) : ℂ) * I)‖ +
        ‖(p : ℂ) * (Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (thetaPos s η : ℂ)))‖ :=
        norm_add_le _ _
    _ ≤ (|R - p| + rZero κ s p η * v₀ / ‖z T‖) + p * X := by
        rw [norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
        exact add_le_add hin (mul_le_mul_of_nonneg_left hdiff hp.le)
    _ ≤ p * (X ^ s + X ^ 2) + p * X + p * X := by
        rw [abs_sub_comm, abs_of_nonneg hd0]
        have : p * ((rZero κ s p η / ‖z T‖) ^ s + (rZero κ s p η / ‖z T‖) ^ 2) ≤
            p * (X ^ s + X ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hp.le
        linarith
    _ = _ := by ring

/-- Radial growth: for `T > 0`, `0 < δ < 1`, `|z(T)| ≥ p (1 - g(X/δ)) (1 - δ) T` with
`g(x) = x^s + x²`, `X = r₀/(v₀ T)`. -/
theorem norm_ge_radial {T δ : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    p * (1 - ((rZero κ s p η / (p * Real.sqrt (1 - η) * T)) / δ) ^ s -
      ((rZero κ s p η / (p * Real.sqrt (1 - η) * T)) / δ) ^ 2) * (1 - δ) * T ≤ ‖z T‖ := by
  set X := rZero κ s p η / (p * Real.sqrt (1 - η) * T) with hX
  set m := p * (1 - (X / δ) ^ s - (X / δ) ^ 2) with hm
  have hp := h.hp
  have hv := h.v0_pos
  have hr := h.rZero_pos
  have hδT : 0 < δ * T := mul_pos hδ0 hT
  have hR : ∀ t, δ * T < t → m ≤ (star (z t) * z' t).re / ‖z t‖ := by
    intro t ht
    have ht0 : 0 < t := hδT.trans ht
    obtain ⟨-, hd1⟩ := h.radial_defect ht0
    have hq := h.q_le ht0
    have hq0 : 0 ≤ rZero κ s p η / ‖z t‖ := div_nonneg hr.le (norm_nonneg _)
    have hXt : rZero κ s p η / (p * Real.sqrt (1 - η) * t) ≤ X / δ := by
      rw [hX, div_div, div_le_div_iff_of_pos_left hr (by positivity) (by positivity)]
      nlinarith
    have hq' := hq.trans hXt
    have h1 : (rZero κ s p η / ‖z t‖) ^ s ≤ (X / δ) ^ s := Real.rpow_le_rpow hq0 hq' h.hs.le
    have h2 : (rZero κ s p η / ‖z t‖) ^ 2 ≤ (X / δ) ^ 2 := pow_le_pow_left₀ hq0 hq' 2
    have : p * ((rZero κ s p η / ‖z t‖) ^ s + (rZero κ s p η / ‖z t‖) ^ 2) ≤
        p * ((X / δ) ^ s + (X / δ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hp.le
    rw [hm]; linarith
  have hmono : MonotoneOn (fun t => ‖z t‖ - m * t) (Ici (δ * T)) := by
    have hd : ∀ t, HasDerivAt (fun t => ‖z t‖ - m * t)
        ((star (z t) * z' t).re / ‖z t‖ - m) t := fun t => by
      have := (h.hasDerivAt_norm t).sub ((hasDerivAt_id' t).const_mul m)
      convert this using 1; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    linarith [hR t ht]
  have hle : δ * T ≤ T := by nlinarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hle) hle
  simp only at this
  have h0 : 0 ≤ ‖z (δ * T)‖ := norm_nonneg _
  nlinarith

/-- Position error at `T > 0`: `|z(T)/T - p e^{iθ}| ≤ r₀/T + p(δ + g(X/δ)) + p X`. -/
theorem pos_err {T δ : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖((T⁻¹ : ℝ) : ℂ) * z T - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))‖ ≤
      rZero κ s p η / T + p * (δ + (((rZero κ s p η / (p * Real.sqrt (1 - η) * T)) / δ) ^ s +
        ((rZero κ s p η / (p * Real.sqrt (1 - η) * T)) / δ) ^ 2)) +
      p * (rZero κ s p η / (p * Real.sqrt (1 - η) * T)) := by
  set X := rZero κ s p η / (p * Real.sqrt (1 - η) * T) with hX
  set g := (X / δ) ^ s + (X / δ) ^ 2 with hg
  set Φ := angle κ s p η z T with hΦ
  have hp := h.hp
  have hv := h.v0_pos
  have hr := h.rZero_pos
  have hg0 : 0 ≤ g := by
    have : 0 ≤ X / δ := by positivity
    have := Real.rpow_nonneg this s
    positivity
  have hzpol : z T = Complex.exp (I * (Φ : ℂ)) * ((‖z T‖ : ℝ) : ℂ) := by
    have hn : ((‖z T‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne T)
    rw [hΦ, ← h.dir_eq T, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  have key : ((T⁻¹ : ℝ) : ℂ) * z T - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ)) =
      Complex.exp (I * (Φ : ℂ)) * ((‖z T‖ / T - p : ℝ) : ℂ) +
        (p : ℂ) * (Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (thetaPos s η : ℂ))) := by
    nth_rewrite 1 [hzpol]; push_cast; ring
  have hexp : ‖Complex.exp (I * (Φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have htail := h.angle_tail hT
  rw [h.angleInf_eq] at htail
  have hdiff : ‖Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (thetaPos s η : ℂ))‖ ≤ X := by
    refine (norm_exp_sub_exp_le _ _).trans ?_
    rw [abs_sub_comm]; exact htail
  have hup : ‖z T‖ / T - p ≤ rZero κ s p η / T := by
    have := h.norm_le T
    rw [abs_of_pos hT] at this
    rw [div_sub' hT.ne', div_le_div_iff_of_pos_right hT]
    linarith
  have hlo : p - ‖z T‖ / T ≤ p * (δ + g) := by
    have := h.norm_ge_radial hT hδ0 hδ1
    rw [← hX] at this
    have h1 : p * (1 - g) * (1 - δ) ≤ ‖z T‖ / T := by
      rw [le_div_iff₀ hT]; rw [hg]; linarith
    have e : p * (1 - g) * (1 - δ) = p - p * δ - p * g + p * g * δ := by ring
    have : 0 ≤ p * g * δ := by positivity
    nlinarith
  have habs : |‖z T‖ / T - p| ≤ rZero κ s p η / T + p * (δ + g) := by
    rw [abs_le]
    have : 0 ≤ rZero κ s p η / T := by positivity
    have : 0 ≤ p * (δ + g) := by positivity
    constructor <;> linarith
  rw [key]
  calc _ ≤ ‖Complex.exp (I * (Φ : ℂ)) * ((‖z T‖ / T - p : ℝ) : ℂ)‖ +
        ‖(p : ℂ) * (Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (thetaPos s η : ℂ)))‖ :=
        norm_add_le _ _
    _ ≤ (rZero κ s p η / T + p * (δ + g)) + p * X := by
        rw [norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
        exact add_le_add habs (mul_le_mul_of_nonneg_left hdiff hp.le)

/-- One side of eq:tails in the planar problem: with `T = h - τ`, `|τ| ≤ h/2`,
`Y = 2r₀/(v₀ h)`, the velocity and position errors at `T`. -/
theorem side_bounds {a τ δ : ℝ} (ha : 0 < a) (hτ : |τ| ≤ a / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖z' (a - τ) - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))‖ ≤
        p * (2 * (2 * rZero κ s p η / (p * Real.sqrt (1 - η) * a)) +
          (2 * rZero κ s p η / (p * Real.sqrt (1 - η) * a)) ^ s +
          (2 * rZero κ s p η / (p * Real.sqrt (1 - η) * a)) ^ 2) ∧
      ‖((a⁻¹ : ℝ) : ℂ) * z (a - τ) - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))‖ ≤
        rZero κ s p η / a + p * |τ| / a +
          3 / 2 * p * (δ + ((2 * rZero κ s p η / (p * Real.sqrt (1 - η) * a)) / δ) ^ s +
            ((2 * rZero κ s p η / (p * Real.sqrt (1 - η) * a)) / δ) ^ 2 +
            2 * rZero κ s p η / (p * Real.sqrt (1 - η) * a)) := by
  set Y := 2 * rZero κ s p η / (p * Real.sqrt (1 - η) * a) with hY
  set T := a - τ with hT
  set X := rZero κ s p η / (p * Real.sqrt (1 - η) * T) with hX
  have hp := h.hp
  have hv := h.v0_pos
  have hr := h.rZero_pos
  have hτ' := abs_le.1 hτ
  have hT2 : a / 2 ≤ T := by rw [hT]; linarith
  have hT3 : T ≤ 3 / 2 * a := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  have hX0 : 0 ≤ X := by positivity
  have hXY : X ≤ Y := by
    rw [hX, hY, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < rZero κ s p η * (p * Real.sqrt (1 - η)) := by positivity
    nlinarith
  have hXs : X ^ s ≤ Y ^ s := Real.rpow_le_rpow hX0 hXY h.hs.le
  have hX2 : X ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hX0 hXY 2
  have hXδ : X / δ ≤ Y / δ := div_le_div_of_nonneg_right hXY hδ0.le
  have hXδs : (X / δ) ^ s ≤ (Y / δ) ^ s := Real.rpow_le_rpow (by positivity) hXδ h.hs.le
  have hXδ2 : (X / δ) ^ 2 ≤ (Y / δ) ^ 2 := pow_le_pow_left₀ (by positivity) hXδ 2
  refine ⟨(h.vel_err hT0).trans ?_, ?_⟩
  · rw [← hX]
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  · have hpe : ‖(p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))‖ = p := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_comm I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hE := h.pos_err hT0 hδ0 hδ1
    rw [← hX] at hE
    have key : ((a⁻¹ : ℝ) : ℂ) * z T - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ)) =
        ((T / a : ℝ) : ℂ) * (((T⁻¹ : ℝ) : ℂ) * z T - (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))) +
          ((T / a - 1 : ℝ) : ℂ) * ((p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ))) := by
      have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
      have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast; field_simp; ring
    rw [key]
    have hTh : 0 ≤ T / a := by positivity
    have hTh1 : |T / a - 1| = |τ| / a := by
      rw [show T / a - 1 = -τ / a by rw [hT]; field_simp; ring, abs_div, abs_neg, abs_of_pos ha]
    calc _ ≤ ‖((T / a : ℝ) : ℂ) * (((T⁻¹ : ℝ) : ℂ) * z T -
            (p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ)))‖ +
          ‖((T / a - 1 : ℝ) : ℂ) * ((p : ℂ) * Complex.exp (I * (thetaPos s η : ℂ)))‖ :=
          norm_add_le _ _
      _ ≤ T / a * (rZero κ s p η / T + p * (δ + ((X / δ) ^ s + (X / δ) ^ 2)) + p * X) +
          |τ| / a * p := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hTh, hTh1, hpe]
          exact add_le_add (mul_le_mul_of_nonneg_left hE hTh) le_rfl
      _ ≤ _ := by
          have e1 : T / a * (rZero κ s p η / T) = rZero κ s p η / a := by field_simp
          have e2 : T / a ≤ 3 / 2 := by rw [div_le_iff₀ ha]; linarith
          have hb : 0 ≤ p * (δ + ((X / δ) ^ s + (X / δ) ^ 2)) + p * X := by
            have := Real.rpow_nonneg (show 0 ≤ X / δ by positivity) s
            positivity
          have hb2 : p * (δ + ((X / δ) ^ s + (X / δ) ^ 2)) + p * X ≤
              p * (δ + (Y / δ) ^ s + (Y / δ) ^ 2 + Y) := by nlinarith
          have : T / a * (p * (δ + ((X / δ) ^ s + (X / δ) ^ 2)) + p * X) ≤
              3 / 2 * (p * (δ + (Y / δ) ^ s + (Y / δ) ^ 2 + Y)) :=
            mul_le_mul e2 hb2 hb (by norm_num)
          have e3 : |τ| / a * p = p * |τ| / a := by ring
          nlinarith

end IsRieszPair

end KineticRiesz.LaneG.PairAngle

namespace KineticRiesz.LaneG

open Complex Filter Topology Set

/-- `pair_reduce` with the position representation as well (copy of the staged proof, extended): `z = ⟪y,A⟫ + i⟪y,B⟫` in time
measured from closest approach. -/
theorem pair_reduce_full {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (hA : ‖k.2.2.1‖ = 1) (hB : ‖k.2.2.2.1‖ = 1)
    (hAB : inner ℝ k.2.2.1 k.2.2.2.1 = 0) (hr : pairR0 s lam N k.1 k.2.1 ≠ 0)
    (hv0 : pairV0 s lam N k.1 k.2.1 ≠ 0) :
    ∃ z z' : ℝ → ℂ, (∀ t, z t ≠ 0) ∧ (∀ t, HasDerivAt z (z' t) t) ∧
      (∀ t, HasDerivAt z' (((pairKappa s lam N * (‖z t‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) * z t) t) ∧
      z 0 = (pairR0 s lam N k.1 k.2.1 : ℂ) ∧ z' 0 = (pairV0 s lam N k.1 k.2.1 : ℂ) * I ∧
      (∀ t, (w t 0).2 = (z' (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2)).re • k.2.2.1 +
        (z' (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2)).im • k.2.2.2.1) ∧
      (∀ t, (w t 0).1 = (z (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2)).re • k.2.2.1 +
        (z (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2)).im • k.2.2.2.1) := by
  have hAA : inner ℝ k.2.2.1 k.2.2.1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hA, one_pow]
  have hBB : inner ℝ k.2.2.2.1 k.2.2.2.1 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBA : inner ℝ k.2.2.2.1 k.2.2.1 = (0 : ℝ) := by rw [real_inner_comm, hAB]
  have hy : ∀ t, HasDerivAt (fun t => (w t 0).1) (w t 0).2 t := fun t =>
    (pair_hasDerivAt hw.1 0 1 (by decide) t).1
  have hv : ∀ t, HasDerivAt (fun t => (w t 0).2)
      ((pairKappa s lam N * (‖(w t 0).1‖ ^ (s + 2))⁻¹) • (w t 0).1) t := fun t => pair_y_ddot hw t
  have hτ := (pair_tau_eq hw).1
  have hpl := planar_of_central (y := fun t => (w t 0).1) (v := fun t => (w t 0).2) hy hv hA hB hAB
    hr hv0 (congrArg Prod.fst hτ) (congrArg Prod.snd hτ)
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2 with hτdef
  have hin : ∀ (f f' : ℝ → Pos d) (c : Pos d), (∀ t, HasDerivAt f (f' t) t) → ∀ t,
      HasDerivAt (fun t => inner ℝ (f (t + τ)) c) (inner ℝ (f' (t + τ)) c) t := by
    intro f f' c hf t
    have := HasDerivAt.inner ℝ (hf (t + τ)) (hasDerivAt_const (t + τ) c)
    simp only [inner_zero_right, zero_add] at this
    exact HasDerivAt.comp_add_const t τ this
  have hcx : ∀ (f f' : ℝ → Pos d), (∀ t, HasDerivAt f (f' t) t) → ∀ t,
      HasDerivAt (fun t => ((inner ℝ (f (t + τ)) k.2.2.1 : ℝ) : ℂ) +
          ((inner ℝ (f (t + τ)) k.2.2.2.1 : ℝ) : ℂ) * I)
        (((inner ℝ (f' (t + τ)) k.2.2.1 : ℝ) : ℂ) +
          ((inner ℝ (f' (t + τ)) k.2.2.2.1 : ℝ) : ℂ) * I) t := by
    intro f f' hf t
    exact ((hin f f' _ hf t).ofReal_comp).add ((hin f f' _ hf t).ofReal_comp.mul_const I)
  set z : ℝ → ℂ := fun t => ((inner ℝ ((w (t + τ) 0).1) k.2.2.1 : ℝ) : ℂ) +
    ((inner ℝ ((w (t + τ) 0).1) k.2.2.2.1 : ℝ) : ℂ) * I with hz
  set z' : ℝ → ℂ := fun t => ((inner ℝ ((w (t + τ) 0).2) k.2.2.1 : ℝ) : ℂ) +
    ((inner ℝ ((w (t + τ) 0).2) k.2.2.2.1 : ℝ) : ℂ) * I with hz'
  have hnorm : ∀ t, ‖z t‖ = ‖(w (t + τ) 0).1‖ := fun t => by
    have h1 : ‖z t‖ ^ 2 = ‖(w (t + τ) 0).1‖ ^ 2 := by
      rw [Complex.sq_norm, hz, Complex.normSq_add_mul_I]
      conv_rhs => rw [(hpl (t + τ)).1]
      rw [norm_sq_plane hA hB hAB]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  refine ⟨z, z', fun t h0 => pair_y_ne hw (t + τ) (norm_eq_zero.1 (by rw [← hnorm t, h0, norm_zero])),
    fun t => hcx _ _ hy t, fun t => ?_, ?_, ?_, fun t => ?_, fun t => ?_⟩
  · have := hcx _ _ hv t
    convert this using 1
    rw [real_inner_smul_left, real_inner_smul_left, hnorm t]
    push_cast
    ring
  · rw [hz]; simp only [zero_add]
    rw [congrArg Prod.fst hτ, real_inner_smul_left, real_inner_smul_left, hAA, hAB]
    simp
  · rw [hz']; simp only [zero_add]
    rw [congrArg Prod.snd hτ, real_inner_smul_left, real_inner_smul_left, hBA, hBB]
    simp
  · rw [hz']
    simp only [sub_add_cancel, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    exact (hpl t).2
  · rw [hz]
    simp only [sub_add_cancel, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    exact (hpl t).1

/-- The plane map `ζ ↦ Re ζ • A + Im ζ • B`. -/
@[expose] def planeMap {d : ℕ} (A B : Pos d) (ζ : ℂ) : Pos d := ζ.re • A + ζ.im • B

theorem planeMap_sub {d : ℕ} (A B : Pos d) (a b : ℂ) :
    planeMap A B (a - b) = planeMap A B a - planeMap A B b := by
  simp only [planeMap, Complex.sub_re, Complex.sub_im, sub_smul]; abel

theorem planeMap_ofReal_mul {d : ℕ} (A B : Pos d) (r : ℝ) (a : ℂ) :
    planeMap A B ((r : ℂ) * a) = r • planeMap A B a := by
  simp only [planeMap, Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_add, smul_smul]

theorem norm_planeMap {d : ℕ} {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAB : inner ℝ A B = 0) (a : ℂ) : ‖planeMap A B a‖ = ‖a‖ := by
  have h1 : ‖planeMap A B a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [planeMap, norm_sq_plane hA hB hAB, Complex.sq_norm, Complex.normSq_apply]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem planeMap_exp {d : ℕ} (A B : Pos d) (p θ : ℝ) :
    planeMap A B ((p : ℂ) * Complex.exp (I * (θ : ℂ))) =
      p • (Real.cos θ • A + Real.sin θ • B) := by
  rw [planeMap, Complex.re_ofReal_mul, Complex.im_ofReal_mul, (exp_I_mul_re_im θ).1,
    (exp_I_mul_re_im θ).2, smul_add, smul_smul, smul_smul]

theorem planeMap_neg_star_exp {d : ℕ} (A B : Pos d) (p θ : ℝ) :
    planeMap A B (-star ((p : ℂ) * Complex.exp (I * (θ : ℂ)))) =
      p • ((-Real.cos θ) • A + Real.sin θ • B) := by
  have hre : (-star ((p : ℂ) * Complex.exp (I * (θ : ℂ)))).re = p * -Real.cos θ := by
    rw [Complex.neg_re, Complex.star_def, Complex.conj_re, Complex.re_ofReal_mul,
      (exp_I_mul_re_im θ).1]; ring
  have him : (-star ((p : ℂ) * Complex.exp (I * (θ : ℂ)))).im = p * Real.sin θ := by
    rw [Complex.neg_im, Complex.star_def, Complex.conj_im, Complex.im_ofReal_mul,
      (exp_I_mul_re_im θ).2]; ring
  rw [planeMap, hre, him, smul_add, smul_smul, smul_smul]

theorem planeMap_star_exp {d : ℕ} (A B : Pos d) (p θ : ℝ) :
    planeMap A B (star ((p : ℂ) * Complex.exp (I * (θ : ℂ)))) =
      -(p • ((-Real.cos θ) • A + Real.sin θ • B)) := by
  rw [← planeMap_neg_star_exp, planeMap, planeMap, Complex.neg_re, Complex.neg_im, neg_smul,
    neg_smul, neg_add]
  simp only [neg_neg]

/-- Velocity bound of eq:tails in the planar normalisation. -/
@[expose] def tailVelErr (r₀ p η s a : ℝ) : ℝ :=
  p * (2 * (2 * r₀ / (p * Real.sqrt (1 - η) * a)) + (2 * r₀ / (p * Real.sqrt (1 - η) * a)) ^ s +
    (2 * r₀ / (p * Real.sqrt (1 - η) * a)) ^ 2)

/-- Position bound of eq:tails in the planar normalisation. -/
@[expose] def tailPosErr (r₀ p η s a δ τ : ℝ) : ℝ :=
  r₀ / a + p * |τ| / a +
    3 / 2 * p * (δ + ((2 * r₀ / (p * Real.sqrt (1 - η) * a)) / δ) ^ s +
      ((2 * r₀ / (p * Real.sqrt (1 - η) * a)) / δ) ^ 2 + 2 * r₀ / (p * Real.sqrt (1 - η) * a))

/-- eq:tails in a plane, both ends, for an orbit represented through the planar problem. -/
theorem tails_sides {d : ℕ} {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : inner ℝ A B = 0)
    {κ s p η : ℝ} {z z' : ℝ → ℂ} (hP : PairAngle.IsRieszPair κ s p η z z') {y v : ℝ → Pos d}
    {τ : ℝ} (hy : ∀ t, y t = planeMap A B (z (t - τ))) (hv : ∀ t, v t = planeMap A B (z' (t - τ)))
    {a δ : ℝ} (ha : 0 < a) (hτ : |τ| ≤ a / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖v a - planeMap A B ((p : ℂ) * Complex.exp (I * (PairAngle.thetaPos s η : ℂ)))‖ ≤
        tailVelErr (PairAngle.rZero κ s p η) p η s a ∧
      ‖v (-a) - planeMap A B (-star ((p : ℂ) * Complex.exp (I * (PairAngle.thetaPos s η : ℂ))))‖ ≤
        tailVelErr (PairAngle.rZero κ s p η) p η s a ∧
      ‖a⁻¹ • y a - planeMap A B ((p : ℂ) * Complex.exp (I * (PairAngle.thetaPos s η : ℂ)))‖ ≤
        tailPosErr (PairAngle.rZero κ s p η) p η s a δ τ ∧
      ‖a⁻¹ • y (-a) - planeMap A B (star ((p : ℂ) * Complex.exp (I * (PairAngle.thetaPos s η : ℂ))))‖ ≤
        tailPosErr (PairAngle.rZero κ s p η) p η s a δ τ := by
  set e := (p : ℂ) * Complex.exp (I * (PairAngle.thetaPos s η : ℂ))
  have hτ' : |-τ| ≤ a / 2 := by rwa [abs_neg]
  obtain ⟨f1, f2⟩ := hP.side_bounds ha hτ hδ0 hδ1
  obtain ⟨b1, b2⟩ := hP.reflect.side_bounds ha hτ' hδ0 hδ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv a, ← planeMap_sub, norm_planeMap hA hB hAB]; exact f1
  · rw [hv (-a), ← planeMap_sub, norm_planeMap hA hB hAB]
    have : z' (-a - τ) - -star e = -star (-star (z' (-(a - -τ))) - e) := by
      rw [show -(a - -τ) = -a - τ by ring, star_sub, star_neg, star_star]; ring
    rw [this, norm_neg, norm_star]
    exact b1
  · rw [hy a, ← planeMap_ofReal_mul, ← planeMap_sub, norm_planeMap hA hB hAB]; exact f2
  · rw [hy (-a), ← planeMap_ofReal_mul, ← planeMap_sub, norm_planeMap hA hB hAB]
    have : z (-a - τ) = star (star (z (-(a - -τ)))) := by
      rw [star_star]; congr 1; ring
    rw [this]
    have e2 : ((a⁻¹ : ℝ) : ℂ) * star (star (z (-(a - -τ)))) - star e =
        star (((a⁻¹ : ℝ) : ℂ) * star (z (-(a - -τ))) - e) := by
      simp [star_sub, star_mul', Complex.conj_ofReal]
    rw [e2, norm_star]
    have hb := b2
    rw [abs_neg] at hb
    exact hb

/-- Two-sided distance bounds through the planar problem. -/
theorem orbit_compare {d : ℕ} {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : inner ℝ A B = 0)
    {κ s p η : ℝ} {z z' : ℝ → ℂ} (hP : PairAngle.IsRieszPair κ s p η z z') {y : ℝ → Pos d}
    {τ : ℝ} (hy : ∀ t, y t = planeMap A B (z (t - τ))) (t : ℝ) :
    ‖y t‖ ≤ PairAngle.rZero κ s p η + p * |t| + p * |τ| ∧
      (PairAngle.rZero κ s p η + p * Real.sqrt (1 - η) * |t - τ|) / 2 ≤ ‖y t‖ := by
  rw [hy t, norm_planeMap hA hB hAB]
  have hp := hP.hp
  have hv := hP.v0_pos
  have hr := hP.rZero_pos
  refine ⟨(hP.norm_le _).trans ?_, ?_⟩
  · have := abs_sub (t) (τ)
    nlinarith [abs_nonneg t, abs_nonneg τ]
  · have h1 := hP.normSq_ge_all (t - τ)
    rw [← hP.v0_sq] at h1
    have hz := norm_nonneg (z (t - τ))
    have hab := abs_nonneg (t - τ)
    have hsq : (t - τ) ^ 2 = |t - τ| ^ 2 := (sq_abs _).symm
    rw [hsq] at h1
    nlinarith [sq_nonneg (PairAngle.rZero κ s p η - p * Real.sqrt (1 - η) * |t - τ|),
      sq_nonneg ((PairAngle.rZero κ s p η + p * Real.sqrt (1 - η) * |t - τ|) / 2 - ‖z (t - τ)‖)]

/-- The pair orbit through the planar problem (`s > 0`). -/
theorem orbit_planar_pos {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} (hk : IsPairParamDomain s k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) :
    ∃ z z' : ℝ → ℂ, PairAngle.IsRieszPair (pairKappa s lam N) s k.1 k.2.1 z z' ∧
      (∀ t, (w t 0).1 = planeMap k.2.2.1 k.2.2.2.1
        (z (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2))) ∧
      (∀ t, (w t 0).2 = planeMap k.2.2.1 k.2.2.2.1
        (z' (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2))) := by
  obtain ⟨hp, he, -, hA, hB, hAB⟩ := hk
  obtain ⟨he0, he1⟩ := he hs
  have hκ := pairKappa_pos (s := s) hlam hN
  have hR0 : pairR0 s lam N k.1 k.2.1 = PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 := by
    simp only [pairR0, hs.ne', ↓reduceIte, PairAngle.rZero]
  have hV0 : pairV0 s lam N k.1 k.2.1 = k.1 * Real.sqrt (1 - k.2.1) := by
    simp only [pairV0, hs.ne', ↓reduceIte]
  have hr : pairR0 s lam N k.1 k.2.1 ≠ 0 := (pairR0_pos hlam hN hp (fun _ => he0) hs.le).ne'
  have hv0 : pairV0 s lam N k.1 k.2.1 ≠ 0 := by
    rw [hV0]; exact (mul_pos hp (Real.sqrt_pos.2 (by linarith))).ne'
  obtain ⟨z, z', hne, hdz, hddz, h0, h0', hrepv, hrepy⟩ := pair_reduce_full hw hA hB hAB hr hv0
  exact ⟨z, z', ⟨hκ, hs, hp, he0, he1, hne, hdz, hddz, by rw [h0, hR0], by rw [h0', hV0]⟩,
    hrepy, hrepv⟩

theorem pairTau_abs_pos {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N)
    {p e u₀ : ℝ} (hp : 0 < p) (he : 0 < e) :
    |pairTau s lam N p e u₀| = PairAngle.rZero (pairKappa s lam N) s p e * |u₀| / p := by
  have hR0 : pairR0 s lam N p e = PairAngle.rZero (pairKappa s lam N) s p e := by
    simp only [pairR0, hs.ne', ↓reduceIte, PairAngle.rZero]
  have hr := pairR0_pos hlam hN hp (fun _ => he) hs.le
  simp only [pairTau, hs.ne', ↓reduceIte]
  rw [abs_neg, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hp, hR0]

theorem rZero_pairKappa {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N)
    {p η : ℝ} (hp : 0 < p) (hη : 0 < η) :
    PairAngle.rZero (pairKappa s lam N) s p η =
      (2 ^ (-s) * lam / (s * p ^ 2 * η)) ^ (1 / s) * (N : ℝ) ^ (-1 / s) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2s : (0 : ℝ) < 2 ^ (-s) := Real.rpow_pos_of_pos two_pos _
  have h2 : 2 * pairKappa s lam N / (s * p ^ 2 * η) = (2 ^ (-s) * lam / (s * p ^ 2 * η)) / N := by
    rw [pairKappa, show -s - 1 = -s + (-1) by ring, Real.rpow_add two_pos, Real.rpow_neg_one]
    field_simp
  rw [PairAngle.rZero, h2, Real.div_rpow (by positivity) hN'.le, neg_div,
    Real.rpow_neg hN'.le, div_eq_mul_inv]

theorem compact_pos_lower {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : Continuous f) (hpos : ∀ k ∈ K, 0 < f k) : ∃ m > 0, ∀ k ∈ K, m ≤ f k := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨k₀, hk₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f k₀, hpos k₀ hk₀, fun k hk => hmin hk⟩

theorem compact_upper {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : Continuous f) : ∃ M, ∀ k ∈ K, f k ≤ M := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
  exact ⟨M, fun k hk => hM ⟨k, hk, rfl⟩⟩

/-- eq:tails at `±a` for one pair orbit (`s > 0`), with explicit error terms. -/
theorem tails_pos_point {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} (hk : IsPairParamDomain s k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) {a δ P Yb : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hpP : k.1 ≤ P)
    (hYb : 2 * PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 /
      (k.1 * Real.sqrt (1 - k.2.1) * a) ≤ Yb)
    (hτa : PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 * |k.2.2.2.2| / k.1 ≤ a / 2) :
    ‖(w a 0).2 - k.1 • pairNPlus s k‖ ≤ P * (2 * Yb + Yb ^ s + Yb ^ 2) ∧
    ‖(w (-a) 0).2 - k.1 • pairNMinus s k‖ ≤ P * (2 * Yb + Yb ^ s + Yb ^ 2) ∧
    ‖a⁻¹ • (w a 0).1 - k.1 • pairNPlus s k‖ ≤
      PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 / a +
        PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 * |k.2.2.2.2| / a +
        3 / 2 * P * (δ + (Yb / δ) ^ s + (Yb / δ) ^ 2 + Yb) ∧
    ‖a⁻¹ • (w (-a) 0).1 + k.1 • pairNMinus s k‖ ≤
      PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 / a +
        PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 * |k.2.2.2.2| / a +
        3 / 2 * P * (δ + (Yb / δ) ^ s + (Yb / δ) ^ 2 + Yb) := by
  obtain ⟨z, z', hPr, hy, hv⟩ := orbit_planar_pos hs hlam hN hk hw
  obtain ⟨hp, he, -, hA, hB, hAB⟩ := hk
  obtain ⟨he0, he1⟩ := he hs
  have hτabs := pairTau_abs_pos hs hlam hN (u₀ := k.2.2.2.2) hp he0
  set r₀ := PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 with hr₀
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2 with hτ
  have hr₀pos : 0 < r₀ := hPr.rZero_pos
  have hτa' : |τ| ≤ a / 2 := by rw [hτabs]; exact hτa
  have hv₀pos : 0 < k.1 * Real.sqrt (1 - k.2.1) := hPr.v0_pos
  set Y := 2 * r₀ / (k.1 * Real.sqrt (1 - k.2.1) * a) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hYs : Y ^ s ≤ Yb ^ s := Real.rpow_le_rpow hY0 hYb hs.le
  have hY2 : Y ^ 2 ≤ Yb ^ 2 := pow_le_pow_left₀ hY0 hYb 2
  have hYδ : Y / δ ≤ Yb / δ := div_le_div_of_nonneg_right hYb hδ0.le
  have hYδs : (Y / δ) ^ s ≤ (Yb / δ) ^ s := Real.rpow_le_rpow (by positivity) hYδ hs.le
  have hYδ2 : (Y / δ) ^ 2 ≤ (Yb / δ) ^ 2 := pow_le_pow_left₀ (by positivity) hYδ 2
  have hθ : pairTheta s k.2.1 = PairAngle.thetaPos s k.2.1 := by
    simp only [pairTheta, hs.ne', ↓reduceIte]
  have hNP : k.1 • pairNPlus s k = planeMap k.2.2.1 k.2.2.2.1
      ((k.1 : ℂ) * Complex.exp (I * (PairAngle.thetaPos s k.2.1 : ℂ))) := by
    rw [planeMap_exp, pairNPlus, hθ]
  have hNM : k.1 • pairNMinus s k = planeMap k.2.2.1 k.2.2.2.1
      (-star ((k.1 : ℂ) * Complex.exp (I * (PairAngle.thetaPos s k.2.1 : ℂ)))) := by
    rw [planeMap_neg_star_exp, pairNMinus, hθ]
  have hNM' : k.1 • pairNMinus s k = -planeMap k.2.2.1 k.2.2.2.1
      (star ((k.1 : ℂ) * Complex.exp (I * (PairAngle.thetaPos s k.2.1 : ℂ)))) := by
    rw [planeMap_star_exp, neg_neg, pairNMinus, hθ]
  obtain ⟨b1, b2, b3, b4⟩ := tails_sides hA hB hAB hPr (y := fun t => (w t 0).1)
    (v := fun t => (w t 0).2) hy hv ha hτa' hδ0 hδ1
  have hVE : tailVelErr r₀ k.1 k.2.1 s a ≤ P * (2 * Yb + Yb ^ s + Yb ^ 2) := by
    show k.1 * (2 * Y + Y ^ s + Y ^ 2) ≤ _
    have : 0 ≤ Y ^ s := Real.rpow_nonneg hY0 s
    exact mul_le_mul hpP (by linarith) (by positivity) (hp.le.trans hpP)
  have hPE : tailPosErr r₀ k.1 k.2.1 s a δ τ ≤ r₀ / a + r₀ * |k.2.2.2.2| / a +
      3 / 2 * P * (δ + (Yb / δ) ^ s + (Yb / δ) ^ 2 + Yb) := by
    show r₀ / a + k.1 * |τ| / a + 3 / 2 * k.1 * (δ + (Y / δ) ^ s + (Y / δ) ^ 2 + Y) ≤ _
    have e1 : k.1 * |τ| / a = r₀ * |k.2.2.2.2| / a := by rw [hτabs]; field_simp
    have hb : 0 ≤ δ + (Y / δ) ^ s + (Y / δ) ^ 2 + Y := by
      have := Real.rpow_nonneg (show 0 ≤ Y / δ by positivity) s; positivity
    have h2 : 3 / 2 * k.1 * (δ + (Y / δ) ^ s + (Y / δ) ^ 2 + Y) ≤
        3 / 2 * P * (δ + (Yb / δ) ^ s + (Yb / δ) ^ 2 + Yb) :=
      mul_le_mul (by linarith) (by linarith) hb (by linarith)
    rw [e1]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hNP]; exact b1.trans hVE
  · rw [hNM]; exact b2.trans hVE
  · rw [hNP]; exact b3.trans hPE
  · rw [hNM', ← sub_eq_add_neg]; exact b4.trans hPE

/-- Comparability `|y(t)| ≍ N^{-1/s} + |t|` for one pair orbit, with explicit constants. -/
theorem tails_pos_compare_point {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam)
    (hN : 0 < N) {k : PairParam d} (hk : IsPairParamDomain s k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) {p₁ P V ν m₀ M₀ : ℝ} (hp₁ : 0 < p₁) (hp1 : p₁ ≤ k.1)
    (hpP : k.1 ≤ P) (hV0 : 0 ≤ V) (hu : |k.2.2.2.2| ≤ V) (hνpos : 0 < ν)
    (hv₀ : ν ≤ k.1 * Real.sqrt (1 - k.2.1)) (hm₀pos : 0 < m₀)
    (hm : m₀ ≤ (2 ^ (-s) * lam / (s * k.1 ^ 2 * k.2.1)) ^ (1 / s))
    (hM : (2 ^ (-s) * lam / (s * k.1 ^ 2 * k.2.1)) ^ (1 / s) ≤ M₀) (t : ℝ) :
    min 1 ν * min m₀ 1 / (2 * (1 + V / p₁)) * ((N : ℝ) ^ (-1 / s) + |t|) ≤ ‖(w t 0).1‖ ∧
      ‖(w t 0).1‖ ≤ (M₀ * (1 + V) + P) * ((N : ℝ) ^ (-1 / s) + |t|) := by
  obtain ⟨z, z', hPr, hy, -⟩ := orbit_planar_pos hs hlam hN hk hw
  obtain ⟨hp, he, -, hA, hB, hAB⟩ := hk
  obtain ⟨he0, he1⟩ := he hs
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr₀f := rZero_pairKappa hs hlam hN hp he0
  have hτabs := pairTau_abs_pos hs hlam hN (u₀ := k.2.2.2.2) hp he0
  obtain ⟨hup, hlo⟩ := orbit_compare hA hB hAB hPr (y := fun t => (w t 0).1) hy t
  set ℓ := (N : ℝ) ^ (-1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hN' _
  set r₀ := PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 with hr₀
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2 with hτ
  have hr₀pos : 0 < r₀ := hPr.rZero_pos
  have hM₀ : 0 ≤ M₀ := (hm₀pos.le.trans hm).trans hM
  have hrM : r₀ ≤ M₀ * ℓ := by rw [hr₀f]; exact mul_le_mul_of_nonneg_right hM hℓ.le
  have hrm : m₀ * ℓ ≤ r₀ := by rw [hr₀f]; exact mul_le_mul_of_nonneg_right hm hℓ.le
  have hτle : |τ| ≤ r₀ * V / p₁ := by
    rw [hτabs]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu hr₀pos.le) hp₁ hp1
  have hpτ : k.1 * |τ| = r₀ * |k.2.2.2.2| := by rw [hτabs]; field_simp
  have hat := abs_nonneg t
  have hmin1 : 0 < min 1 ν := lt_min one_pos hνpos
  constructor
  · have hA1 : min 1 ν * (r₀ + |t - τ|) ≤ r₀ + k.1 * Real.sqrt (1 - k.2.1) * |t - τ| := by
      have := min_le_left 1 ν
      have := min_le_right 1 ν
      have := abs_nonneg (t - τ)
      nlinarith
    have hB1 : r₀ + |t| ≤ (1 + V / p₁) * (r₀ + |t - τ|) := by
      have h1 : |t| ≤ |t - τ| + |τ| := by
        have := abs_add_le (t - τ) τ; rwa [sub_add_cancel] at this
      have h2 : r₀ * V / p₁ = V / p₁ * r₀ := by ring
      have h3 : 0 ≤ V / p₁ * |t - τ| := by positivity
      nlinarith
    have hC1 : min m₀ 1 * (ℓ + |t|) ≤ r₀ + |t| := by
      have := min_le_left m₀ 1
      have := min_le_right m₀ 1
      nlinarith
    have hlo' : (r₀ + k.1 * Real.sqrt (1 - k.2.1) * |t - τ|) / 2 ≤ ‖(w t 0).1‖ := hlo
    have hd : 0 < 1 + V / p₁ := by positivity
    calc min 1 ν * min m₀ 1 / (2 * (1 + V / p₁)) * (ℓ + |t|) =
          min 1 ν * (min m₀ 1 * (ℓ + |t|)) / (2 * (1 + V / p₁)) := by ring
      _ ≤ min 1 ν * ((1 + V / p₁) * (r₀ + |t - τ|)) / (2 * (1 + V / p₁)) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hC1.trans hB1) hmin1.le) (by positivity)
      _ = min 1 ν * (r₀ + |t - τ|) / 2 := by field_simp
      _ ≤ (r₀ + k.1 * Real.sqrt (1 - k.2.1) * |t - τ|) / 2 := by gcongr
      _ ≤ ‖(w t 0).1‖ := hlo'
  · have hup' : ‖(w t 0).1‖ ≤ r₀ + k.1 * |t| + k.1 * |τ| := hup
    rw [hpτ] at hup'
    have h1 : r₀ * |k.2.2.2.2| ≤ M₀ * ℓ * V := mul_le_mul hrM hu (abs_nonneg _) (by positivity)
    have h2 : k.1 * |t| ≤ P * |t| := mul_le_mul_of_nonneg_right hpP hat
    have h3 : 0 ≤ M₀ * (1 + V) * |t| + P * ℓ := by
      have : 0 ≤ P := hp.le.trans hpP
      positivity
    have e : (M₀ * (1 + V) + P) * (ℓ + |t|) =
        M₀ * ℓ + M₀ * ℓ * V + P * |t| + (M₀ * (1 + V) * |t| + P * ℓ) := by ring
    rw [e]; linarith

/-- Choice of `δ` and of the smallness threshold for `r₀/a` in eq:tails. -/
theorem tails_err_small {s P V p₁ K₁ ε : ℝ} (hs : 0 < s) (hP : 0 < P) (hV : 0 ≤ V)
    (hp₁ : 0 < p₁) (hK₁ : 0 < K₁) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ x₀ > 0, ∀ x, 0 ≤ x → x < x₀ →
      P * (2 * (K₁ * x) + (K₁ * x) ^ s + (K₁ * x) ^ 2) ≤ ε ∧
      x + x * V + 3 / 2 * P * (δ + (K₁ * x / δ) ^ s + (K₁ * x / δ) ^ 2 + K₁ * x) ≤ ε ∧
      x * V / p₁ ≤ 1 / 2 := by
  set δ := min (1 / 2 : ℝ) (ε / (6 * P + 6)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδε : 3 / 2 * P * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (6 * P + 6) := min_le_right _ _
    have h2 : 3 / 2 * P * (ε / (6 * P + 6)) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc 3 / 2 * P * δ ≤ 3 / 2 * P * (ε / (6 * P + 6)) := by gcongr
      _ ≤ ε / 4 := h2
  refine ⟨δ, hδ0, hδ1, ?_⟩
  let G : ℝ → ℝ := fun x => x * (1 + V) +
    3 / 2 * P * ((K₁ * x / δ) ^ s + (K₁ * x / δ) ^ 2 + K₁ * x) +
    P * (2 * (K₁ * x) + (K₁ * x) ^ s + (K₁ * x) ^ 2) + x * V / p₁
  have hrp : Continuous fun x : ℝ => x ^ s := Real.continuous_rpow_const hs.le
  have c1 : Continuous fun x : ℝ => K₁ * x / δ := (continuous_const.mul continuous_id).div_const _
  have c2 : Continuous fun x : ℝ => K₁ * x := continuous_const.mul continuous_id
  have hGc : Continuous G :=
    (((continuous_id.mul continuous_const).add (continuous_const.mul
      (((hrp.comp c1).add (c1.pow 2)).add c2))).add
      (continuous_const.mul (((continuous_const.mul c2).add (hrp.comp c2)).add (c2.pow 2)))).add
      ((continuous_id.mul continuous_const).div_const _)
  have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow hs.ne']
  obtain ⟨x₀, hx₀, hx₀G⟩ := Metric.continuous_iff.1 hGc 0 (min (ε / 2) (1 / 2)) (by positivity)
  refine ⟨x₀, hx₀, fun x hx0 hx => ?_⟩
  have hGx : G x < min (ε / 2) (1 / 2) := by
    have := hx₀G x (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact hx)
    rw [hG0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hGε : G x < ε / 2 := hGx.trans_le (min_le_left _ _)
  have hGh : G x < 1 / 2 := hGx.trans_le (min_le_right _ _)
  have hKx : 0 ≤ K₁ * x := by positivity
  have q1 : 0 ≤ (K₁ * x / δ) ^ s := Real.rpow_nonneg (by positivity) s
  have q2 : 0 ≤ (K₁ * x) ^ s := Real.rpow_nonneg hKx s
  have hāV : 0 ≤ x * V / p₁ := by positivity
  have hāV' : 0 ≤ x * (1 + V) := by positivity
  have hX1 : 0 ≤ 3 / 2 * P * ((K₁ * x / δ) ^ s + (K₁ * x / δ) ^ 2 + K₁ * x) := by positivity
  have hX2 : 0 ≤ P * (2 * (K₁ * x) + (K₁ * x) ^ s + (K₁ * x) ^ 2) := by positivity
  have hGe : G x = x * (1 + V) +
    3 / 2 * P * ((K₁ * x / δ) ^ s + (K₁ * x / δ) ^ 2 + K₁ * x) +
    P * (2 * (K₁ * x) + (K₁ * x) ^ s + (K₁ * x) ^ 2) + x * V / p₁ := rfl
  refine ⟨by linarith, ?_, by linarith⟩
  have e : x + x * V + 3 / 2 * P * (δ + (K₁ * x / δ) ^ s + (K₁ * x / δ) ^ 2 + K₁ * x) =
      x * (1 + V) + 3 / 2 * P * ((K₁ * x / δ) ^ s + (K₁ * x / δ) ^ 2 + K₁ * x) +
        3 / 2 * P * δ := by ring
  rw [e]; linarith

/-- sec:isolated#tails, `s > 0` (eq:tails, l.5913-5923): uniformly over a compact set of
parameters, with `h = N^{-H}`, `0 < H < 1/s`: the speed is bounded on `[-h,h]`,
`y'(±h) → p n±`, `h⁻¹ y(±h) → ±p n±`, and `|y(t)| ≍ N^{-1/s} + |t|`. -/
theorem pairOrbit_tails_pos {d : ℕ} {s lam H : ℝ} (hs : 0 < s) (hlam : 0 < lam) (hH : 0 < H)
    (hHs : H < 1 / s) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit s lam N k w →
        ∀ t, |t| ≤ (N : ℝ) ^ (-H) → ‖(w t 0).2‖ ≤ C) ∧
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit s lam N k w →
        ‖(w ((N : ℝ) ^ (-H)) 0).2 - k.1 • pairNPlus s k‖ ≤ ε ∧
        ‖(w (-(N : ℝ) ^ (-H)) 0).2 - k.1 • pairNMinus s k‖ ≤ ε ∧
        ‖((N : ℝ) ^ (-H))⁻¹ • (w ((N : ℝ) ^ (-H)) 0).1 - k.1 • pairNPlus s k‖ ≤ ε ∧
        ‖((N : ℝ) ^ (-H))⁻¹ • (w (-(N : ℝ) ^ (-H)) 0).1 + k.1 • pairNMinus s k‖ ≤ ε) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2,
        IsPairOrbit s lam N k w → ∀ t,
          c * ((N : ℝ) ^ (-1 / s) + |t|) ≤ ‖(w t 0).1‖ ∧
          ‖(w t 0).1‖ ≤ C * ((N : ℝ) ^ (-1 / s) + |t|)) := by
  obtain ⟨p₁, hp₁, hp₁K⟩ := compact_pos_lower hK (f := fun k : PairParam d => k.1) continuous_fst
    (fun k hk => (hKdom k hk).1)
  obtain ⟨p₂, hp₂K⟩ := compact_upper hK (f := fun k : PairParam d => k.1) continuous_fst
  obtain ⟨η₁, hη₁, hη₁K⟩ := compact_pos_lower hK (f := fun k : PairParam d => k.2.1)
    continuous_snd.fst (fun k hk => ((hKdom k hk).2.1 hs).1)
  obtain ⟨μ, hμ, hμK⟩ := compact_pos_lower hK (f := fun k : PairParam d => 1 - k.2.1)
    (continuous_const.sub continuous_snd.fst)
    (fun k hk => by have := ((hKdom k hk).2.1 hs).2; show 0 < 1 - k.2.1; linarith)
  obtain ⟨U, hUK⟩ := compact_upper hK (f := fun k : PairParam d => |k.2.2.2.2|)
    continuous_snd.snd.snd.snd.abs
  obtain ⟨P, hPpos, hpK⟩ : ∃ P > 0, ∀ k ∈ K, p₁ ≤ k.1 ∧ k.1 ≤ P :=
    ⟨max p₂ p₁, lt_of_lt_of_le hp₁ (le_max_right _ _),
      fun k hk => ⟨hp₁K k hk, (hp₂K k hk).trans (le_max_left _ _)⟩⟩
  obtain ⟨V, hV0, huK⟩ : ∃ V, 0 ≤ V ∧ ∀ k ∈ K, |k.2.2.2.2| ≤ V :=
    ⟨max U 0, le_max_right _ _, fun k hk => (hUK k hk).trans (le_max_left _ _)⟩
  obtain ⟨ν, hνpos, hvK⟩ : ∃ ν > 0, ∀ k ∈ K, ν ≤ k.1 * Real.sqrt (1 - k.2.1) :=
    ⟨p₁ * Real.sqrt μ, mul_pos hp₁ (Real.sqrt_pos.2 hμ), fun k hk =>
      mul_le_mul (hpK k hk).1 (Real.sqrt_le_sqrt (hμK k hk : μ ≤ 1 - k.2.1)) (Real.sqrt_nonneg _)
        (hp₁.le.trans (hpK k hk).1)⟩
  have h2s : (0 : ℝ) < 2 ^ (-s) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨m₀, M₀, hm₀pos, hcK⟩ : ∃ m₀ M₀ : ℝ, 0 < m₀ ∧ ∀ k ∈ K,
      m₀ ≤ (2 ^ (-s) * lam / (s * k.1 ^ 2 * k.2.1)) ^ (1 / s) ∧
      (2 ^ (-s) * lam / (s * k.1 ^ 2 * k.2.1)) ^ (1 / s) ≤ M₀ := by
    refine ⟨(2 ^ (-s) * lam / (s * P ^ 2)) ^ (1 / s),
      (2 ^ (-s) * lam / (s * p₁ ^ 2 * η₁)) ^ (1 / s), Real.rpow_pos_of_pos (by positivity) _,
      fun k hk => ?_⟩
    obtain ⟨hpl, hpu⟩ := hpK k hk
    have hk1 : 0 < k.1 := hp₁.trans_le hpl
    have hη0 : 0 < k.2.1 := ((hKdom k hk).2.1 hs).1
    have hη1 : k.2.1 < 1 := ((hKdom k hk).2.1 hs).2
    have hηl : η₁ ≤ k.2.1 := hη₁K k hk
    have hs1 : 0 ≤ 1 / s := by positivity
    constructor
    · refine Real.rpow_le_rpow (by positivity) ?_ hs1
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h1 : k.1 ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hk1.le hpu 2
      have h2 : k.1 ^ 2 * k.2.1 ≤ k.1 ^ 2 := by nlinarith [sq_nonneg k.1]
      nlinarith
    · refine Real.rpow_le_rpow (by positivity) ?_ hs1
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h1 : p₁ ^ 2 ≤ k.1 ^ 2 := pow_le_pow_left₀ hp₁.le hpl 2
      have h2 := mul_le_mul h1 hηl hη₁.le (sq_nonneg _)
      nlinarith
  have hcpos : 0 < min 1 ν * min m₀ 1 / (2 * (1 + V / p₁)) := by
    have := lt_min one_pos hνpos
    have := lt_min hm₀pos one_pos
    positivity
  refine ⟨⟨P, ?_⟩, ?_, ⟨_, M₀ * (1 + V) + P, hcpos, ?_⟩⟩
  -- (a) speed bound
  · filter_upwards [eventually_gt_atTop 0] with N hN k hk w hw t _
    obtain ⟨z, z', hPr, -, hv⟩ := orbit_planar_pos hs hlam hN (hKdom k hk) hw
    obtain ⟨-, -, -, hA, hB, hAB⟩ := hKdom k hk
    rw [hv t, norm_planeMap hA hB hAB]
    exact (hPr.norm_deriv_le _).trans (hpK k hk).2
  -- (b) the limits at `±h`
  · intro ε hε
    obtain ⟨δ, hδ0, hδ1, x₀, hx₀, hsmall⟩ :=
      tails_err_small hs hPpos hV0 hp₁ (show 0 < 2 / ν by positivity) hε
    have htend : Tendsto (fun N : ℕ => M₀ * (N : ℝ) ^ (H - 1 / s)) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (y := 1 / s - H) (by linarith)).comp
        tendsto_natCast_atTop_atTop).const_mul M₀
      rw [mul_zero] at h1
      refine h1.congr fun N => ?_
      simp only [Function.comp, neg_sub]
    filter_upwards [eventually_gt_atTop 0, htend.eventually (gt_mem_nhds hx₀)]
      with N hN hNx k hk w hw
    have hk' := hKdom k hk
    have hp : 0 < k.1 := hk'.1
    have he0 : 0 < k.2.1 := (hk'.2.1 hs).1
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hapos : 0 < (N : ℝ) ^ (-H) := Real.rpow_pos_of_pos hN' _
    have hr₀f := rZero_pairKappa hs hlam hN hp he0
    obtain ⟨z, z', hPr, -, -⟩ := orbit_planar_pos hs hlam hN hk' hw
    have hr₀pos := hPr.rZero_pos
    have hv₀pos := hPr.v0_pos
    generalize hr₀ : PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 = r₀ at hr₀f hr₀pos ⊢
    generalize hadef : (N : ℝ) ^ (-H) = a at hapos ⊢
    have hā0 : 0 ≤ r₀ / a := by positivity
    have hāx : r₀ / a < x₀ := by
      refine lt_of_le_of_lt ?_ hNx
      rw [hr₀f, ← hadef, mul_div_assoc, ← Real.rpow_sub hN',
        show -1 / s - -H = H - 1 / s by ring]
      exact mul_le_mul_of_nonneg_right (hcK k hk).2 (Real.rpow_nonneg hN'.le _)
    obtain ⟨hs1, hs2, hs3⟩ := hsmall _ hā0 hāx
    have hYb : 2 * r₀ / (k.1 * Real.sqrt (1 - k.2.1) * a) ≤ 2 / ν * (r₀ / a) := by
      rw [show 2 * r₀ / (k.1 * Real.sqrt (1 - k.2.1) * a) =
        2 / (k.1 * Real.sqrt (1 - k.2.1)) * (r₀ / a) by field_simp]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hνpos (hvK k hk)) hā0
    have hτa : r₀ * |k.2.2.2.2| / k.1 ≤ a / 2 := by
      have h1 : r₀ * |k.2.2.2.2| / k.1 ≤ r₀ * V / p₁ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (huK k hk) hr₀pos.le) hp₁
          (hpK k hk).1
      have h2 : r₀ * V / p₁ = (r₀ / a * V / p₁) * a := by field_simp
      have h3 : r₀ / a * V / p₁ * a ≤ 1 / 2 * a := mul_le_mul_of_nonneg_right hs3 hapos.le
      linarith
    rw [← hr₀] at hYb hτa
    obtain ⟨b1, b2, b3, b4⟩ := tails_pos_point hs hlam hN hk' hw hapos hδ0 hδ1 (hpK k hk).2
      hYb hτa
    have hpos : r₀ / a + r₀ * |k.2.2.2.2| / a ≤ r₀ / a + r₀ / a * V := by
      have : r₀ * |k.2.2.2.2| / a ≤ r₀ / a * V := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (huK k hk) hr₀pos.le)
          hapos.le
      linarith
    rw [hr₀] at b1 b2 b3 b4
    refine ⟨b1.trans hs1, b2.trans hs1, b3.trans (by linarith), b4.trans (by linarith)⟩
  -- (c) comparability
  · filter_upwards [eventually_gt_atTop 0] with N hN k hk w hw t
    exact tails_pos_compare_point hs hlam hN (hKdom k hk) hw hp₁ (hpK k hk).1 (hpK k hk).2 hV0
      (huK k hk) hνpos (hvK k hk) hm₀pos (hcK k hk).1 (hcK k hk).2 t

end KineticRiesz.LaneG
