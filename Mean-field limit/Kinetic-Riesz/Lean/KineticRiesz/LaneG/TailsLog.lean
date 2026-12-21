module

public import KineticRiesz.LaneG.TailsPos

/-!
# sec:isolated#tails for `s = 0` (eq:tails, l.5913-5923)

Quantitative velocity and position errors for the planar logarithmic pair
`z'' = κ z/|z|²` (`IsLogPair κ r₀ v₀`) on the scale `h = N^{-H}`, and the uniform
statement `pairOrbit_tails_log` over a compact parameter set.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG.PairAngle

open Complex Filter Topology Set

theorem abs_log_le {x lo hi : ℝ} (hlo : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (hhi : 1 ≤ hi) :
    |Real.log x| ≤ |Real.log lo| + Real.log hi := by
  have a1 := Real.log_le_log hlo h1
  have a2 := Real.log_le_log (hlo.trans_le h1) h2
  have a3 := Real.log_nonneg hhi
  have a4 := neg_abs_le (Real.log lo)
  have a5 := abs_nonneg (Real.log lo)
  rw [abs_le]; constructor <;> linarith

/-- Error terms at `±a` for the logarithmic pair. -/
@[expose] def logVelErr (κ r₀ v₀ p A a δ : ℝ) : ℝ :=
  (2 * v₀ ^ 2 + 2 * κ * (|Real.log (v₀ * δ * a)| + Real.log (11 + 4 * A))) / p + v₀ +
    p * (r₀ / (v₀ * (δ * a)))

@[expose] def logPosErr (κ r₀ v₀ p A a δ τ : ℝ) : ℝ :=
  3 / 2 * logVelErr κ r₀ v₀ p A a δ + r₀ / a + δ * Real.sqrt (A + 2 * (11 + 4 * A)) +
    p * |τ| / a + p * δ


namespace IsLogPair

variable {z z' : ℝ → ℂ} {κ r₀ v₀ : ℝ} (h : IsLogPair κ r₀ v₀ z z')
include h

theorem v0_mul_le_norm {t : ℝ} (ht : 0 ≤ t) : v₀ * t ≤ ‖z t‖ := by
  have h1 := h.normSq_ge ht
  have hr := h.hr
  have hn := norm_nonneg (z t)
  have hv := h.hv
  nlinarith [sq_nonneg (v₀ * t - ‖z t‖), sq_nonneg (v₀ * t + ‖z t‖)]

theorem angle_tail {T : ℝ} (hT : 0 < T) :
    |angleInf r₀ v₀ z - angle r₀ v₀ z T| ≤ r₀ / (v₀ * T) := by
  set L := r₀ * v₀ with hLdef
  have hv := h.hv
  have hL := h.L_pos
  have hr := h.hr
  have hmono : Monotone (angle r₀ v₀ z) := by
    refine monotone_of_deriv_nonneg (fun t => (h.hasDerivAt_angle t).differentiableAt) fun t => ?_
    rw [(h.hasDerivAt_angle t).deriv]
    have : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
    positivity
  have hanti : AntitoneOn (fun t => angle r₀ v₀ z t + L / v₀ ^ 2 * t⁻¹) (Ioi 0) := by
    have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => angle r₀ v₀ z t + L / v₀ ^ 2 * t⁻¹)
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
  have hup : angleInf r₀ v₀ z - angle r₀ v₀ z T ≤ L / v₀ ^ 2 * T⁻¹ := by
    have hev : ∀ᶠ t in atTop, angle r₀ v₀ z t - angle r₀ v₀ z T ≤ L / v₀ ^ 2 * T⁻¹ := by
      filter_upwards [eventually_ge_atTop T] with t ht
      have := hanti (mem_Ioi.2 hT) (mem_Ioi.2 (hT.trans_le ht)) ht
      have : 0 ≤ L / v₀ ^ 2 * t⁻¹ := by
        have : 0 < t := hT.trans_le ht
        positivity
      simp only at *
      linarith
    exact le_of_tendsto (h.tendsto_angle.sub_const _) hev
  have hlo : angle r₀ v₀ z T ≤ angleInf r₀ v₀ z :=
    ge_of_tendsto h.tendsto_angle (by
      filter_upwards [eventually_ge_atTop T] with t ht using hmono ht)
  rw [abs_of_nonneg (by linarith)]
  calc _ ≤ L / v₀ ^ 2 * T⁻¹ := hup
    _ = r₀ / (v₀ * T) := by rw [hLdef]; field_simp

theorem deriv_polar (t : ℝ) : z' t = Complex.exp (I * (angle r₀ v₀ z t : ℂ)) *
    ((((star (z t) * z' t).re / ‖z t‖ : ℝ) : ℂ) + ((r₀ * v₀ / ‖z t‖ : ℝ) : ℂ) * I) := by
  have hn : ((‖z t‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne t)
  have e1 := h.deriv_eq t
  rw [h.conj_mul_eq t] at e1
  rw [← h.dir_eq t]
  generalize (star (z t) * z' t).re = R at e1 ⊢
  rw [e1]
  push_cast
  field_simp

theorem speed_sq' {p : ℝ} (hp2 : p ^ 2 = -(2 * κ * Real.log r₀)) (t : ℝ) :
    ‖z' t‖ ^ 2 = v₀ ^ 2 + p ^ 2 + 2 * κ * Real.log ‖z t‖ := by
  have e := h.energy t
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  rw [Real.log_pow, Real.log_pow] at e
  push_cast at e
  linarith

/-- Velocity error at `T > 0`. -/
theorem vel_err {p : ℝ} (hp : 0 < p) (hp2 : p ^ 2 = -(2 * κ * Real.log r₀)) {T : ℝ}
    (hT : 0 < T) :
    ‖z' T - (p : ℂ) * Complex.exp (I * (angleInf r₀ v₀ z : ℂ))‖ ≤
      (2 * v₀ ^ 2 + 2 * κ * |Real.log ‖z T‖|) / p + v₀ + p * (r₀ / (v₀ * T)) := by
  set Φ := angle r₀ v₀ z T with hΦ
  set R := (star (z T) * z' T).re / ‖z T‖ with hRdef
  have hv := h.hv
  have hr := h.hr
  have hκ := h.hκ
  have hn : 0 < ‖z T‖ := norm_pos_iff.2 (h.ne T)
  have hR : 0 < R := div_pos (h.re_pos hT) hn
  have hq : r₀ / ‖z T‖ ≤ 1 := by rw [div_le_one hn]; exact h.norm_ge hT.le
  have hq0 : 0 ≤ r₀ / ‖z T‖ := by positivity
  have htail := h.angle_tail hT
  have hR2 : R ^ 2 = v₀ ^ 2 + p ^ 2 + 2 * κ * Real.log ‖z T‖ - (r₀ * v₀ / ‖z T‖) ^ 2 := by
    rw [hRdef, h.re_sq T, h.speed_sq' hp2 T]
  have hLρ : r₀ * v₀ / ‖z T‖ ≤ v₀ := by
    rw [show r₀ * v₀ / ‖z T‖ = v₀ * (r₀ / ‖z T‖) by ring]
    exact mul_le_of_le_one_right hv.le hq
  have hLρ0 : 0 ≤ r₀ * v₀ / ‖z T‖ := by positivity
  have hRp : |R - p| ≤ (2 * v₀ ^ 2 + 2 * κ * |Real.log ‖z T‖|) / p := by
    rw [le_div_iff₀ hp]
    have h1 : |R - p| * p ≤ |R - p| * (R + p) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : |R - p| * (R + p) = |R ^ 2 - p ^ 2| := by
      rw [show R ^ 2 - p ^ 2 = (R - p) * (R + p) by ring, abs_mul, abs_of_pos (by linarith : 0 < R + p)]
    have h3 : |R ^ 2 - p ^ 2| ≤ 2 * v₀ ^ 2 + 2 * κ * |Real.log ‖z T‖| := by
      rw [hR2, abs_le]
      have := abs_nonneg (Real.log ‖z T‖)
      have := le_abs_self (Real.log ‖z T‖)
      have := neg_abs_le (Real.log ‖z T‖)
      have h4 : (r₀ * v₀ / ‖z T‖) ^ 2 ≤ v₀ ^ 2 := pow_le_pow_left₀ hLρ0 hLρ 2
      constructor <;> nlinarith
    linarith
  have key : z' T - (p : ℂ) * Complex.exp (I * (angleInf r₀ v₀ z : ℂ)) =
      Complex.exp (I * (Φ : ℂ)) * (((R - p : ℝ) : ℂ) + ((r₀ * v₀ / ‖z T‖ : ℝ) : ℂ) * I) +
        (p : ℂ) * (Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (angleInf r₀ v₀ z : ℂ))) := by
    rw [h.deriv_polar T, hRdef, hΦ]; push_cast; ring
  rw [key]
  have hexp : ‖Complex.exp (I * (Φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hin : ‖((R - p : ℝ) : ℂ) + ((r₀ * v₀ / ‖z T‖ : ℝ) : ℂ) * I‖ ≤
      |R - p| + r₀ * v₀ / ‖z T‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hLρ0]
  have hdiff : ‖Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (angleInf r₀ v₀ z : ℂ))‖ ≤
      r₀ / (v₀ * T) := by
    refine (norm_exp_sub_exp_le _ _).trans ?_
    rw [abs_sub_comm]; exact htail
  calc _ ≤ ‖Complex.exp (I * (Φ : ℂ)) * (((R - p : ℝ) : ℂ) + ((r₀ * v₀ / ‖z T‖ : ℝ) : ℂ) * I)‖ +
        ‖(p : ℂ) * (Complex.exp (I * (Φ : ℂ)) - Complex.exp (I * (angleInf r₀ v₀ z : ℂ)))‖ :=
        norm_add_le _ _
    _ ≤ (|R - p| + r₀ * v₀ / ‖z T‖) + p * (r₀ / (v₀ * T)) := by
        rw [norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
        exact add_le_add hin (mul_le_mul_of_nonneg_left hdiff hp.le)
    _ ≤ _ := by linarith

/-- A priori bound on `[0, 2]`: `|z| ≤ 11 + 4A` when `r₀ ≤ 1`, `κ ≤ 1`, `v₀² + p² ≤ A`. -/
theorem norm_le_M {p A : ℝ} (hp2 : p ^ 2 = -(2 * κ * Real.log r₀)) (hr1 : r₀ ≤ 1) (hκ1 : κ ≤ 1)
    (hA : v₀ ^ 2 + p ^ 2 ≤ A) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ‖z t‖ ≤ 11 + 4 * A := by
  set X := ‖z t‖ with hX
  have hκ := h.hκ
  have hX0 : 0 < X := norm_pos_iff.2 (h.ne t)
  have hlogle : ∀ x, 0 < x → x ≤ X → κ * Real.log x ≤ X := by
    intro x hx hxX
    rcases le_or_gt (Real.log x) 0 with hl | hl
    · nlinarith
    · have h1 : κ * Real.log x ≤ Real.log x := by nlinarith
      have h2 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
      linarith
  have hbound : ∀ x ∈ Icc (0 : ℝ) t, ‖z' x‖ ≤ Real.sqrt (A + 2 * X) := by
    intro x hx
    rw [← Real.sqrt_sq (norm_nonneg (z' x)), h.speed_sq' hp2 x]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ‖z x‖ ≤ X := h.strictMonoOn_norm.monotoneOn hx.1 ht0 hx.2
    have := hlogle _ (norm_pos_iff.2 (h.ne x)) h1
    linarith
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := z) (f' := z')
    (fun x _ => (h.dz x).hasDerivWithinAt) (fun x hx => hbound x (Ico_subset_Icc_self hx)) t
    (right_mem_Icc.2 ht0)
  rw [sub_zero] at hseg
  have h0 : ‖z 0‖ = r₀ := h.norm_zero_eq
  have := norm_sub_norm_le (z t) (z 0)
  have hXle : X ≤ 1 + 2 * Real.sqrt (A + 2 * X) := by
    have := Real.sqrt_nonneg (A + 2 * X)
    nlinarith
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  rcases le_or_gt X 1 with hX1 | hX1
  · linarith
  · have hs := Real.sq_sqrt (show 0 ≤ A + 2 * X by positivity)
    have hsq0 := Real.sqrt_nonneg (A + 2 * X)
    have h2 : (X - 1) ^ 2 ≤ 4 * (A + 2 * X) := by
      have h3 : 0 ≤ X - 1 := by linarith
      calc (X - 1) ^ 2 ≤ (2 * Real.sqrt (A + 2 * X)) ^ 2 := pow_le_pow_left₀ h3 (by linarith) 2
        _ = 4 * (A + 2 * X) := by rw [mul_pow, hs]; ring
    nlinarith

theorem speed_le_M {p A : ℝ} (hp2 : p ^ 2 = -(2 * κ * Real.log r₀)) (hr1 : r₀ ≤ 1) (hκ1 : κ ≤ 1)
    (hA : v₀ ^ 2 + p ^ 2 ≤ A) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    ‖z' t‖ ≤ Real.sqrt (A + 2 * (11 + 4 * A)) := by
  have hκ := h.hκ
  have hM := h.norm_le_M hp2 hr1 hκ1 hA ht0 ht2
  have hx := norm_pos_iff.2 (h.ne t)
  rw [← Real.sqrt_sq (norm_nonneg (z' t)), h.speed_sq' hp2 t]
  refine Real.sqrt_le_sqrt ?_
  have : κ * Real.log ‖z t‖ ≤ ‖z t‖ := by
    rcases le_or_gt (Real.log ‖z t‖) 0 with hl | hl
    · nlinarith
    · have h1 : κ * Real.log ‖z t‖ ≤ Real.log ‖z t‖ := by nlinarith
      have h2 : Real.log ‖z t‖ ≤ ‖z t‖ := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
      linarith
  linarith

theorem side_bounds {p A a τ δ : ℝ} (hp : 0 < p) (hp2 : p ^ 2 = -(2 * κ * Real.log r₀))
    (hr1 : r₀ ≤ 1) (hκ1 : κ ≤ 1) (hA : v₀ ^ 2 + p ^ 2 ≤ A) (ha : 0 < a) (ha1 : a ≤ 1)
    (hτ : |τ| ≤ a / 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖z' (a - τ) - (p : ℂ) * Complex.exp (I * (angleInf r₀ v₀ z : ℂ))‖ ≤
        logVelErr κ r₀ v₀ p A a δ ∧
      ‖(a⁻¹ : ℂ) * z (a - τ) - (p : ℂ) * Complex.exp (I * (angleInf r₀ v₀ z : ℂ))‖ ≤
        logPosErr κ r₀ v₀ p A a δ τ := by
  have hv := h.hv
  have hr := h.hr
  have hκ := h.hκ
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  set e : ℂ := (p : ℂ) * Complex.exp (I * (angleInf r₀ v₀ z : ℂ)) with he
  have hen : ‖e‖ = p := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  set T := a - τ with hT
  have hτ' := abs_le.1 hτ
  have hT1 : a / 2 ≤ T := by linarith
  have hT2 : T ≤ 2 := by linarith
  have hδa : δ * a ≤ T := by nlinarith
  have hδa0 : 0 < δ * a := by positivity
  set E := logVelErr κ r₀ v₀ p A a δ with hE
  have hM1 : (1 : ℝ) ≤ 11 + 4 * A := by linarith
  have hvelE : ∀ s ∈ Icc (δ * a) T, ‖z' s - e‖ ≤ E := by
    intro s hs
    have hs0 : 0 < s := hδa0.trans_le hs.1
    have h1 := h.vel_err hp hp2 hs0
    have hlog : |Real.log ‖z s‖| ≤ |Real.log (v₀ * δ * a)| + Real.log (11 + 4 * A) := by
      refine abs_log_le (by positivity) ?_ (h.norm_le_M hp2 hr1 hκ1 hA hs0.le (hs.2.trans hT2)) hM1
      have := h.v0_mul_le_norm hs0.le
      have : v₀ * (δ * a) ≤ v₀ * s := mul_le_mul_of_nonneg_left hs.1 hv.le
      linarith [mul_assoc v₀ δ a]
    have h2 : r₀ / (v₀ * s) ≤ r₀ / (v₀ * (δ * a)) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (mul_le_mul_of_nonneg_left hs.1 hv.le)
    refine h1.trans ?_
    rw [hE, logVelErr]
    have h3 : (2 * v₀ ^ 2 + 2 * κ * |Real.log ‖z s‖|) / p ≤
        (2 * v₀ ^ 2 + 2 * κ * (|Real.log (v₀ * δ * a)| + Real.log (11 + 4 * A))) / p :=
      div_le_div_of_nonneg_right (by nlinarith) hp.le
    nlinarith
  refine ⟨hvelE T ⟨hδa, le_rfl⟩, ?_⟩
  -- position
  set g : ℝ → ℂ := fun s => z s - (s : ℂ) * e with hg
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := fun s => z' s - e)
    (a := δ * a) (b := T) (C := E)
    (fun x _ => (((h.dz x).sub ((hasDerivAt_id (x : ℂ)).comp_ofReal.mul_const e)).congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun x hx => hvelE x (Ico_subset_Icc_self hx)) T (right_mem_Icc.2 hδa)
  have hVm : ‖z (δ * a)‖ ≤ r₀ + δ * a * Real.sqrt (A + 2 * (11 + 4 * A)) := by
    have hs := norm_image_sub_le_of_norm_deriv_le_segment' (f := z) (f' := z')
      (a := 0) (b := δ * a) (fun x _ => (h.dz x).hasDerivWithinAt)
      (fun x hx => h.speed_le_M hp2 hr1 hκ1 hA hx.1 (by nlinarith [hx.2]))
      (δ * a) (right_mem_Icc.2 hδa0.le)
    rw [sub_zero] at hs
    have h0 : ‖z 0‖ = r₀ := h.norm_zero_eq
    have := norm_sub_norm_le (z (δ * a)) (z 0)
    linarith
  have key : (a⁻¹ : ℂ) * z T - e = (a⁻¹ : ℂ) * (g T - g (δ * a)) + (a⁻¹ : ℂ) * z (δ * a) +
      ((((T - δ * a) / a - 1 : ℝ)) : ℂ) * e := by
    rw [hg]; push_cast; field_simp; ring
  rw [key]
  have hainv : ‖(a⁻¹ : ℂ)‖ = a⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
  have hc : |(T - δ * a) / a - 1| ≤ (|τ| + δ * a) / a := by
    rw [show (T - δ * a) / a - 1 = (-τ - δ * a) / a by field_simp; ring, abs_div,
      abs_of_pos ha]
    refine div_le_div_of_nonneg_right ?_ ha.le
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_pos hδa0]
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hvelE T ⟨hδa, le_rfl⟩)
  have t1 : ‖(a⁻¹ : ℂ) * (g T - g (δ * a))‖ ≤ 3 / 2 * E := by
    rw [norm_mul, hainv]
    have : a⁻¹ * (E * (T - δ * a)) ≤ 3 / 2 * E := by
      rw [show a⁻¹ * (E * (T - δ * a)) = E * ((T - δ * a) / a) by field_simp]
      have : (T - δ * a) / a ≤ 3 / 2 := by rw [div_le_iff₀ ha]; nlinarith
      nlinarith
    exact (mul_le_mul_of_nonneg_left hseg (inv_nonneg.2 ha.le)).trans this
  have t2 : ‖(a⁻¹ : ℂ) * z (δ * a)‖ ≤ r₀ / a + δ * Real.sqrt (A + 2 * (11 + 4 * A)) := by
    rw [norm_mul, hainv]
    refine (mul_le_mul_of_nonneg_left hVm (inv_nonneg.2 ha.le)).trans (le_of_eq ?_)
    field_simp
  have t3 : ‖((((T - δ * a) / a - 1 : ℝ)) : ℂ) * e‖ ≤ p * |τ| / a + p * δ := by
    rw [norm_mul, hen, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right hc hp.le).trans (le_of_eq ?_)
    field_simp
  calc _ ≤ ‖(a⁻¹ : ℂ) * (g T - g (δ * a))‖ + ‖(a⁻¹ : ℂ) * z (δ * a)‖ +
        ‖((((T - δ * a) / a - 1 : ℝ)) : ℂ) * e‖ := norm_add₃_le
    _ ≤ _ := by rw [logPosErr]; linarith

theorem speed_le_M_abs {p A : ℝ} (hp2 : p ^ 2 = -(2 * κ * Real.log r₀)) (hr1 : r₀ ≤ 1)
    (hκ1 : κ ≤ 1) (hA : v₀ ^ 2 + p ^ 2 ≤ A) {t : ℝ} (ht : |t| ≤ 2) :
    ‖z' t‖ ≤ Real.sqrt (A + 2 * (11 + 4 * A)) := by
  rcases le_or_gt 0 t with h0 | h0
  · exact h.speed_le_M hp2 hr1 hκ1 hA h0 (le_trans (le_abs_self t) ht)
  · have := h.reflect.speed_le_M hp2 hr1 hκ1 hA (t := -t) (by linarith)
      (by have := neg_abs_le t; linarith)
    simpa using this

end IsLogPair

end KineticRiesz.LaneG.PairAngle

namespace KineticRiesz.LaneG

open Complex Filter Topology Set

/-- eq:tails (`s = 0`) in a plane, both ends. -/
theorem tails_sides_log {d : ℕ} {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAB : inner ℝ A B = 0) {κ r₀ v₀ : ℝ} {z z' : ℝ → ℂ} (hL : PairAngle.IsLogPair κ r₀ v₀ z z')
    {y v : ℝ → Pos d} {τ : ℝ} (hy : ∀ t, y t = planeMap A B (z (t - τ)))
    (hv : ∀ t, v t = planeMap A B (z' (t - τ))) {p M a δ : ℝ} (hp : 0 < p)
    (hp2 : p ^ 2 = -(2 * κ * Real.log r₀)) (hr1 : r₀ ≤ 1) (hκ1 : κ ≤ 1) (hM : v₀ ^ 2 + p ^ 2 ≤ M)
    (ha : 0 < a) (ha1 : a ≤ 1) (hτ : |τ| ≤ a / 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖v a - planeMap A B ((p : ℂ) * Complex.exp (I *
        (PairAngle.thetaLog (v₀ / Real.sqrt κ) : ℂ)))‖ ≤ PairAngle.logVelErr κ r₀ v₀ p M a δ ∧
      ‖v (-a) - planeMap A B (-star ((p : ℂ) * Complex.exp (I *
        (PairAngle.thetaLog (v₀ / Real.sqrt κ) : ℂ))))‖ ≤ PairAngle.logVelErr κ r₀ v₀ p M a δ ∧
      ‖a⁻¹ • y a - planeMap A B ((p : ℂ) * Complex.exp (I *
        (PairAngle.thetaLog (v₀ / Real.sqrt κ) : ℂ)))‖ ≤ PairAngle.logPosErr κ r₀ v₀ p M a δ τ ∧
      ‖a⁻¹ • y (-a) - planeMap A B (star ((p : ℂ) * Complex.exp (I *
        (PairAngle.thetaLog (v₀ / Real.sqrt κ) : ℂ))))‖ ≤
        PairAngle.logPosErr κ r₀ v₀ p M a δ τ := by
  set e := (p : ℂ) * Complex.exp (I * (PairAngle.thetaLog (v₀ / Real.sqrt κ) : ℂ))
  have hτ' : |-τ| ≤ a / 2 := by rwa [abs_neg]
  obtain ⟨f1, f2⟩ := hL.side_bounds hp hp2 hr1 hκ1 hM ha ha1 hτ hδ0 hδ
  obtain ⟨b1, b2⟩ := hL.reflect.side_bounds hp hp2 hr1 hκ1 hM ha ha1 hτ' hδ0 hδ
  rw [hL.angleInf_eq] at f1 f2
  rw [hL.reflect.angleInf_eq] at b1 b2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv a, ← planeMap_sub, norm_planeMap hA hB hAB]; exact f1
  · rw [hv (-a), ← planeMap_sub, norm_planeMap hA hB hAB]
    have : z' (-a - τ) - -star e = -star (-star (z' (-(a - -τ))) - e) := by
      rw [show -(a - -τ) = -a - τ by ring, star_sub, star_neg, star_star]; ring
    rw [this, norm_neg, norm_star]
    exact b1
  · rw [hy a, ← planeMap_ofReal_mul, ← planeMap_sub, norm_planeMap hA hB hAB,
      Complex.ofReal_inv]; exact f2
  · rw [hy (-a), ← planeMap_ofReal_mul, ← planeMap_sub, norm_planeMap hA hB hAB]
    have : z (-a - τ) = star (star (z (-(a - -τ)))) := by
      rw [star_star]; congr 1; ring
    rw [this]
    have e2 : ((a⁻¹ : ℝ) : ℂ) * star (star (z (-(a - -τ)))) - star e =
        star (((a : ℂ))⁻¹ * star (z (-(a - -τ))) - e) := by
      simp [star_sub, star_mul', Complex.conj_ofReal]
    rw [e2, norm_star]
    have hτe : PairAngle.logPosErr κ r₀ v₀ p M a δ (-τ) = PairAngle.logPosErr κ r₀ v₀ p M a δ τ := by
      simp only [PairAngle.logPosErr, abs_neg]
    rw [← hτe]
    exact b2

/-- The pair orbit through the planar problem (`s = 0`). -/
theorem orbit_planar_log {d : ℕ} {lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} (hk : IsPairParamDomain 0 k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit 0 lam N k w) :
    ∃ z z' : ℝ → ℂ, PairAngle.IsLogPair (pairKappa 0 lam N)
        (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * k.2.1) z z' ∧
      (∀ t, (w t 0).1 = planeMap k.2.2.1 k.2.2.2.1
        (z (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2))) ∧
      (∀ t, (w t 0).2 = planeMap k.2.2.1 k.2.2.2.1
        (z' (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2))) := by
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hk
  have hb0 := hb rfl
  have hκ := pairKappa_pos (s := 0) hlam hN
  have hsk := Real.sqrt_pos.2 hκ
  have hR0 : pairR0 0 lam N k.1 k.2.1 = Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)) := by
    simp only [pairR0, ↓reduceIte]
  have hV0 : pairV0 0 lam N k.1 k.2.1 = Real.sqrt (pairKappa 0 lam N) * k.2.1 := by
    simp only [pairV0, ↓reduceIte]
  have hr : pairR0 0 lam N k.1 k.2.1 ≠ 0 := by rw [hR0]; exact (Real.exp_pos _).ne'
  have hv0 : pairV0 0 lam N k.1 k.2.1 ≠ 0 := by rw [hV0]; exact (mul_pos hsk hb0).ne'
  obtain ⟨z, z', hne, hdz, hddz, h0, h0', hrepv, hrepy⟩ := pair_reduce_full hw hA hB hAB hr hv0
  exact ⟨z, z', ⟨hκ, Real.exp_pos _, mul_pos hsk hb0, hne, hdz,
    fun t => by have := hddz t; rwa [zero_add, Real.rpow_two] at this, by rw [h0, hR0],
    by rw [h0', hV0]⟩, hrepy, hrepv⟩

theorem pairTau_log_abs {lam : ℝ} {N : ℕ} {p e u₀ : ℝ} :
    |pairTau 0 lam N p e u₀| =
      |u₀| * Real.exp (-(p ^ 2) / (2 * pairKappa 0 lam N)) / Real.sqrt (pairKappa 0 lam N) := by
  simp only [pairTau, pairR0, ↓reduceIte]
  rw [abs_neg, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- eq:tails at `±a` for one pair orbit (`s = 0`), with explicit error terms. -/
theorem tails_log_point {d : ℕ} {lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} (hk : IsPairParamDomain 0 k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit 0 lam N k w) {M a δ : ℝ} (hκ1 : pairKappa 0 lam N ≤ 1)
    (hM : (Real.sqrt (pairKappa 0 lam N) * k.2.1) ^ 2 + k.1 ^ 2 ≤ M)
    (ha : 0 < a) (ha1 : a ≤ 1) (hτ : |pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ a / 2)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖(w a 0).2 - k.1 • pairNPlus 0 k‖ ≤ PairAngle.logVelErr (pairKappa 0 lam N)
        (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * k.2.1) k.1 M a δ ∧
      ‖(w (-a) 0).2 - k.1 • pairNMinus 0 k‖ ≤ PairAngle.logVelErr (pairKappa 0 lam N)
        (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * k.2.1) k.1 M a δ ∧
      ‖a⁻¹ • (w a 0).1 - k.1 • pairNPlus 0 k‖ ≤ PairAngle.logPosErr (pairKappa 0 lam N)
        (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * k.2.1) k.1 M a δ (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) ∧
      ‖a⁻¹ • (w (-a) 0).1 + k.1 • pairNMinus 0 k‖ ≤ PairAngle.logPosErr (pairKappa 0 lam N)
        (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * k.2.1) k.1 M a δ
        (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) := by
  obtain ⟨z, z', hL, hy, hv⟩ := orbit_planar_log hlam hN hk hw
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hk
  have hκ := pairKappa_pos (s := 0) hlam hN
  have hsk := Real.sqrt_pos.2 hκ
  have hp2 : k.1 ^ 2 = -(2 * pairKappa 0 lam N *
      Real.log (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))) := by
    rw [Real.log_exp]; field_simp
  have hr1 : Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  have hθ : pairTheta 0 k.2.1 = PairAngle.thetaLog
      (Real.sqrt (pairKappa 0 lam N) * k.2.1 / Real.sqrt (pairKappa 0 lam N)) := by
    simp only [pairTheta, ↓reduceIte]
    rw [mul_div_cancel_left₀ _ hsk.ne']
  obtain ⟨b1, b2, b3, b4⟩ := tails_sides_log hA hB hAB hL (y := fun t => (w t 0).1)
    (v := fun t => (w t 0).2) hy hv hp hp2 hr1 hκ1 hM ha ha1 hτ hδ0 hδ
  rw [← hθ] at b1 b2 b3 b4
  have hNP : k.1 • pairNPlus 0 k = planeMap k.2.2.1 k.2.2.2.1
      ((k.1 : ℂ) * Complex.exp (I * (pairTheta 0 k.2.1 : ℂ))) := by
    rw [planeMap_exp, pairNPlus]
  have hNM : k.1 • pairNMinus 0 k = planeMap k.2.2.1 k.2.2.2.1
      (-star ((k.1 : ℂ) * Complex.exp (I * (pairTheta 0 k.2.1 : ℂ)))) := by
    rw [planeMap_neg_star_exp, pairNMinus]
  have hNM' : k.1 • pairNMinus 0 k = -planeMap k.2.2.1 k.2.2.2.1
      (star ((k.1 : ℂ) * Complex.exp (I * (pairTheta 0 k.2.1 : ℂ)))) := by
    rw [planeMap_star_exp, neg_neg, pairNMinus]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hNP]; exact b1
  · rw [hNM]; exact b2
  · rw [hNP]; exact b3
  · rw [hNM', ← sub_eq_add_neg]; exact b4

theorem pairKappa_zero_eq (lam : ℝ) (N : ℕ) : pairKappa 0 lam N = lam / (2 * N) := by
  rw [pairKappa, neg_zero, zero_sub, Real.rpow_neg_one]
  ring

theorem tendsto_kappa0 (lam : ℝ) : Tendsto (fun N : ℕ => pairKappa 0 lam N) atTop (𝓝 0) := by
  have := (tendsto_const_div_atTop_nhds_zero_nat (lam / 2))
  refine this.congr fun N => ?_
  rw [pairKappa_zero_eq]; ring

theorem tendsto_kappa0_mul_log (lam : ℝ) :
    Tendsto (fun N : ℕ => pairKappa 0 lam N * Real.log N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have := h1.const_mul (lam / 2)
  rw [mul_zero] at this
  refine this.congr fun N => ?_
  rw [pairKappa_zero_eq]; ring

theorem tendsto_kappa0_mul_abs_log (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => pairKappa 0 lam N * |Real.log (pairKappa 0 lam N)|) atTop (𝓝 0) := by
  have h1 := ((Real.continuous_mul_log.tendsto 0).comp (tendsto_kappa0 lam)).abs
  simp only [zero_mul, abs_zero, Function.comp] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [abs_mul, abs_of_pos (pairKappa_pos hlam hN)]

theorem tendsto_kappa0_exp {lam b H : ℝ} (hlam : 0 < lam) (hb : 0 < b) :
    Tendsto (fun N : ℕ => Real.exp (-b / (2 * pairKappa 0 lam N)) /
      (Real.sqrt (pairKappa 0 lam N) * (N : ℝ) ^ (-H))) atTop (𝓝 0) := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (H + 1 / 2) (b / lam)
    (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul (Real.sqrt (lam / 2))⁻¹
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp]
  rw [pairKappa_zero_eq, show lam / (2 * N) = (lam / 2) / N by ring,
    Real.sqrt_div' _ hN'.le, Real.sqrt_eq_rpow (N : ℝ), Real.rpow_add hN', Real.rpow_neg hN'.le,
    show -b / (2 * ((lam / 2) / (N : ℝ))) = -(b / lam) * N by field_simp]
  have : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (by positivity)
  have : 0 < (N : ℝ) ^ H := Real.rpow_pos_of_pos hN' H
  have : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN' _
  field_simp

theorem tendsto_kappa0_exp' {lam b H : ℝ} (hlam : 0 < lam) (hb : 0 < b) :
    Tendsto (fun N : ℕ => Real.exp (-b / (2 * pairKappa 0 lam N)) / (N : ℝ) ^ (-H)) atTop
      (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero H (b / lam)
    (by positivity)).comp tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp]
  rw [pairKappa_zero_eq, Real.rpow_neg hN'.le,
    show -b / (2 * (lam / (2 * (N : ℝ)))) = -(b / lam) * N by field_simp]
  have : 0 < (N : ℝ) ^ H := Real.rpow_pos_of_pos hN' H
  field_simp

/-- Uniform bound of the `s = 0` tail errors by quantities depending only on `N`. -/
theorem tails_log_err_le {lam H : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) (hH : 0 < H)
    {p₁ P e₁ E V δ p e u₀ : ℝ} (hp₁ : 0 < p₁) (he₁ : 0 < e₁) (hV : 0 ≤ V) (hδ0 : 0 < δ)
    (hp1 : p₁ ≤ p) (hpP : p ≤ P) (he1 : e₁ ≤ e) (heE : e ≤ E) (hu : |u₀| ≤ V) :
    PairAngle.logVelErr (pairKappa 0 lam N) (Real.exp (-(p ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * e) p (E ^ 2 + P ^ 2) ((N : ℝ) ^ (-H)) δ ≤
      (2 * pairKappa 0 lam N * E ^ 2 + pairKappa 0 lam N * |Real.log (pairKappa 0 lam N)| +
          2 * pairKappa 0 lam N * (|Real.log e₁| + |Real.log E| + |Real.log δ| +
            Real.log (11 + 4 * (E ^ 2 + P ^ 2))) +
          2 * H * (pairKappa 0 lam N * Real.log N)) / p₁ +
        Real.sqrt (pairKappa 0 lam N) * E +
        P / (e₁ * δ) * (Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
          (Real.sqrt (pairKappa 0 lam N) * (N : ℝ) ^ (-H))) ∧
    PairAngle.logPosErr (pairKappa 0 lam N) (Real.exp (-(p ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * e) p (E ^ 2 + P ^ 2) ((N : ℝ) ^ (-H)) δ
        (pairTau 0 lam N p e u₀) ≤
      3 / 2 * ((2 * pairKappa 0 lam N * E ^ 2 +
          pairKappa 0 lam N * |Real.log (pairKappa 0 lam N)| +
          2 * pairKappa 0 lam N * (|Real.log e₁| + |Real.log E| + |Real.log δ| +
            Real.log (11 + 4 * (E ^ 2 + P ^ 2))) +
          2 * H * (pairKappa 0 lam N * Real.log N)) / p₁ +
        Real.sqrt (pairKappa 0 lam N) * E +
        P / (e₁ * δ) * (Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
          (Real.sqrt (pairKappa 0 lam N) * (N : ℝ) ^ (-H)))) +
        Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) / (N : ℝ) ^ (-H) +
        δ * Real.sqrt ((E ^ 2 + P ^ 2) + 2 * (11 + 4 * (E ^ 2 + P ^ 2))) +
        P * V * (Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
          (Real.sqrt (pairKappa 0 lam N) * (N : ℝ) ^ (-H))) + P * δ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set κ := pairKappa 0 lam N with hκdef
  have hκ : 0 < κ := pairKappa_pos hlam hN
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hp : 0 < p := hp₁.trans_le hp1
  have he : 0 < e := he₁.trans_le he1
  set a := (N : ℝ) ^ (-H) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos hN' _
  set X := Real.exp (-(p₁ ^ 2) / (2 * κ)) / (Real.sqrt κ * a) with hX
  have hX0 : 0 ≤ X := by positivity
  set r₀ := Real.exp (-(p ^ 2) / (2 * κ)) with hr₀
  have hr₀le : r₀ ≤ Real.exp (-(p₁ ^ 2) / (2 * κ)) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    have := pow_le_pow_left₀ hp₁.le hp1 2; linarith
  have hr₀0 : 0 < r₀ := Real.exp_pos _
  set c := |Real.log e₁| + |Real.log E| + |Real.log δ| + Real.log (11 + 4 * (E ^ 2 + P ^ 2))
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  -- the velocity bound
  have hvel : PairAngle.logVelErr κ r₀ (Real.sqrt κ * e) p (E ^ 2 + P ^ 2) a δ ≤
      (2 * κ * E ^ 2 + κ * |Real.log κ| + 2 * κ * c + 2 * H * (κ * Real.log N)) / p₁ +
        Real.sqrt κ * E + P / (e₁ * δ) * X := by
    rw [PairAngle.logVelErr]
    have hsq : (Real.sqrt κ * e) ^ 2 = κ * e ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ.le]
    have he2 : e ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ he.le heE 2
    have hlog : |Real.log (Real.sqrt κ * e * δ * a)| ≤
        |Real.log κ| / 2 + (|Real.log e₁| + |Real.log E|) + |Real.log δ| + H * Real.log N := by
      rw [Real.log_mul (by positivity) hapos.ne', Real.log_mul (by positivity) hδ0.ne',
        Real.log_mul hsk.ne' he.ne', Real.log_sqrt hκ.le, ha, Real.log_rpow hN']
      have h1 : |Real.log e| ≤ |Real.log e₁| + |Real.log E| := by
        have a1 := Real.log_le_log he₁ he1
        have a2 := Real.log_le_log he heE
        rw [abs_le]
        constructor <;> cases abs_cases (Real.log e₁) <;> cases abs_cases (Real.log E) <;> linarith
      calc _ ≤ |Real.log κ / 2| + |Real.log e| + |Real.log δ| + |-H * Real.log N| := by
            refine (abs_add_le _ _).trans ?_
            have h1 := abs_add_le (Real.log κ / 2 + Real.log e) (Real.log δ)
            have h2 := abs_add_le (Real.log κ / 2) (Real.log e)
            linarith
        _ ≤ _ := by
          rw [abs_div, abs_two, abs_mul, abs_neg, abs_of_pos hH, abs_of_nonneg hlogN]
          linarith
    have hnum : 2 * (Real.sqrt κ * e) ^ 2 + 2 * κ * (|Real.log (Real.sqrt κ * e * δ * a)| +
        Real.log (11 + 4 * (E ^ 2 + P ^ 2))) ≤
        2 * κ * E ^ 2 + κ * |Real.log κ| + 2 * κ * c + 2 * H * (κ * Real.log N) := by
      rw [hsq]
      have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * κ by positivity)
      have := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 2 * κ by positivity)
      nlinarith
    have hnum0 : 0 ≤ 2 * (Real.sqrt κ * e) ^ 2 + 2 * κ * (|Real.log (Real.sqrt κ * e * δ * a)| +
        Real.log (11 + 4 * (E ^ 2 + P ^ 2))) := by
      have : 0 ≤ Real.log (11 + 4 * (E ^ 2 + P ^ 2)) := Real.log_nonneg (by nlinarith)
      positivity
    have t1 : (2 * (Real.sqrt κ * e) ^ 2 + 2 * κ * (|Real.log (Real.sqrt κ * e * δ * a)| +
        Real.log (11 + 4 * (E ^ 2 + P ^ 2)))) / p ≤
        (2 * κ * E ^ 2 + κ * |Real.log κ| + 2 * κ * c + 2 * H * (κ * Real.log N)) / p₁ :=
      (div_le_div_of_nonneg_left hnum0 hp₁ hp1).trans
        (div_le_div_of_nonneg_right hnum hp₁.le)
    have t2 : Real.sqrt κ * e ≤ Real.sqrt κ * E := mul_le_mul_of_nonneg_left heE hsk.le
    have t3 : p * (r₀ / (Real.sqrt κ * e * (δ * a))) ≤ P / (e₁ * δ) * X := by
      rw [hX]
      have : r₀ / (Real.sqrt κ * e * (δ * a)) ≤
          Real.exp (-(p₁ ^ 2) / (2 * κ)) / (Real.sqrt κ * e₁ * (δ * a)) :=
        div_le_div₀ (Real.exp_pos _).le hr₀le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 hsk.le) (by positivity))
      calc p * (r₀ / (Real.sqrt κ * e * (δ * a))) ≤
            P * (Real.exp (-(p₁ ^ 2) / (2 * κ)) / (Real.sqrt κ * e₁ * (δ * a))) :=
            mul_le_mul hpP this (by positivity) (hp.le.trans hpP)
        _ = _ := by field_simp
    linarith
  refine ⟨hvel, ?_⟩
  rw [PairAngle.logPosErr]
  have hτ : |pairTau 0 lam N p e u₀| = |u₀| * r₀ / Real.sqrt κ := pairTau_log_abs
  have t4 : r₀ / a ≤ Real.exp (-(p₁ ^ 2) / (2 * κ)) / a :=
    div_le_div_of_nonneg_right hr₀le hapos.le
  have t5 : p * |pairTau 0 lam N p e u₀| / a ≤ P * V * X := by
    rw [hτ, hX]
    have h1 : |u₀| * r₀ ≤ V * Real.exp (-(p₁ ^ 2) / (2 * κ)) :=
      mul_le_mul hu hr₀le hr₀0.le hV
    calc p * (|u₀| * r₀ / Real.sqrt κ) / a = p * (|u₀| * r₀) / (Real.sqrt κ * a) := by
          field_simp
      _ ≤ P * (V * Real.exp (-(p₁ ^ 2) / (2 * κ))) / (Real.sqrt κ * a) :=
          div_le_div_of_nonneg_right (mul_le_mul hpP h1 (by positivity) (hp.le.trans hpP))
            (by positivity)
      _ = _ := by ring
  have t6 : p * δ ≤ P * δ := mul_le_mul_of_nonneg_right hpP hδ0.le
  linarith

theorem pairTau_log_le {lam H : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) {p₁ V p e u₀ : ℝ}
    (hp₁ : 0 < p₁) (hV : 0 ≤ V) (hp1 : p₁ ≤ p) (hu : |u₀| ≤ V) :
    |pairTau 0 lam N p e u₀| ≤ V * (Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
      (Real.sqrt (pairKappa 0 lam N) * (N : ℝ) ^ (-H))) * (N : ℝ) ^ (-H) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN
  have hsk : 0 < Real.sqrt (pairKappa 0 lam N) := Real.sqrt_pos.2 hκ
  have hapos : 0 < (N : ℝ) ^ (-H) := Real.rpow_pos_of_pos hN' _
  have hr₀le : Real.exp (-(p ^ 2) / (2 * pairKappa 0 lam N)) ≤
      Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    have := pow_le_pow_left₀ hp₁.le hp1 2; linarith
  rw [pairTau_log_abs]
  have h1 := mul_le_mul hu hr₀le (Real.exp_pos _).le hV
  calc _ ≤ V * Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
        Real.sqrt (pairKappa 0 lam N) := div_le_div_of_nonneg_right h1 hsk.le
    _ = _ := by field_simp

/-- sec:isolated#tails, `s = 0` (eq:tails, l.5913-5923): uniformly over a compact set of
parameters, with `h = N^{-H}`: the speed is bounded on `[-h,h]`, `y'(±h) → p n±` and
`h⁻¹ y(±h) → ±p n±`. -/
theorem pairOrbit_tails_log {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H)
    {K : Set (PairParam d)} (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit 0 lam N k w →
        ∀ t, |t| ≤ (N : ℝ) ^ (-H) → ‖(w t 0).2‖ ≤ C) ∧
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit 0 lam N k w →
        ‖(w ((N : ℝ) ^ (-H)) 0).2 - k.1 • pairNPlus 0 k‖ ≤ ε ∧
        ‖(w (-(N : ℝ) ^ (-H)) 0).2 - k.1 • pairNMinus 0 k‖ ≤ ε ∧
        ‖((N : ℝ) ^ (-H))⁻¹ • (w ((N : ℝ) ^ (-H)) 0).1 - k.1 • pairNPlus 0 k‖ ≤ ε ∧
        ‖((N : ℝ) ^ (-H))⁻¹ • (w (-(N : ℝ) ^ (-H)) 0).1 + k.1 • pairNMinus 0 k‖ ≤ ε) := by
  obtain ⟨p₁, hp₁, hp₁K⟩ := compact_pos_lower hK (f := fun k : PairParam d => k.1) continuous_fst
    (fun k hk => (hKdom k hk).1)
  obtain ⟨p₂, hp₂K⟩ := compact_upper hK (f := fun k : PairParam d => k.1) continuous_fst
  obtain ⟨e₁, he₁, he₁K⟩ := compact_pos_lower hK (f := fun k : PairParam d => k.2.1)
    continuous_snd.fst (fun k hk => (hKdom k hk).2.2.1 rfl)
  obtain ⟨e₂, he₂K⟩ := compact_upper hK (f := fun k : PairParam d => k.2.1) continuous_snd.fst
  obtain ⟨U, hUK⟩ := compact_upper hK (f := fun k : PairParam d => |k.2.2.2.2|)
    continuous_snd.snd.snd.snd.abs
  obtain ⟨P, hPpos, hpK⟩ : ∃ P > 0, ∀ k ∈ K, p₁ ≤ k.1 ∧ k.1 ≤ P :=
    ⟨max p₂ p₁, lt_of_lt_of_le hp₁ (le_max_right _ _),
      fun k hk => ⟨hp₁K k hk, (hp₂K k hk).trans (le_max_left _ _)⟩⟩
  obtain ⟨E, heK⟩ : ∃ E : ℝ, ∀ k ∈ K, e₁ ≤ k.2.1 ∧ k.2.1 ≤ E :=
    ⟨e₂, fun k hk => ⟨he₁K k hk, he₂K k hk⟩⟩
  obtain ⟨V, hV0, huK⟩ : ∃ V, 0 ≤ V ∧ ∀ k ∈ K, |k.2.2.2.2| ≤ V :=
    ⟨max U 0, le_max_right _ _, fun k hk => (hUK k hk).trans (le_max_left _ _)⟩
  set M := E ^ 2 + P ^ 2 with hMdef
  set Vm := Real.sqrt (M + 2 * (11 + 4 * M)) with hVm
  have hVm0 : 0 ≤ Vm := Real.sqrt_nonneg _
  set X : ℕ → ℝ := fun N => Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
    (Real.sqrt (pairKappa 0 lam N) * (N : ℝ) ^ (-H)) with hXdef
  have hXt : Tendsto X atTop (𝓝 0) := tendsto_kappa0_exp (H := H) hlam (pow_pos hp₁ 2)
  have hYt : Tendsto (fun N : ℕ => Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
      (N : ℝ) ^ (-H)) atTop (𝓝 0) := tendsto_kappa0_exp' (H := H) hlam (pow_pos hp₁ 2)
  have hκ1 : ∀ᶠ N : ℕ in atTop, pairKappa 0 lam N ≤ 1 :=
    (tendsto_kappa0 lam).eventually (ge_mem_nhds one_pos)
  have hVX : ∀ᶠ N : ℕ in atTop, V * X N ≤ 1 / 2 := by
    have := hXt.const_mul V
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  -- common per-orbit facts
  have hcommon : ∀ N : ℕ, 0 < N → pairKappa 0 lam N ≤ 1 → V * X N ≤ 1 / 2 → ∀ k ∈ K,
      0 < (N : ℝ) ^ (-H) ∧ (N : ℝ) ^ (-H) ≤ 1 ∧
      (Real.sqrt (pairKappa 0 lam N) * k.2.1) ^ 2 + k.1 ^ 2 ≤ M ∧
      |pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ (N : ℝ) ^ (-H) / 2 := by
    intro N hN hk1 hvx k hk
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hκ := pairKappa_pos (s := 0) hlam hN
    have hapos : 0 < (N : ℝ) ^ (-H) := Real.rpow_pos_of_pos hN' _
    refine ⟨hapos, Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith), ?_, ?_⟩
    · have he0 : 0 < k.2.1 := (hKdom k hk).2.2.1 rfl
      rw [mul_pow, Real.sq_sqrt hκ.le]
      have h1 : k.2.1 ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ he0.le (heK k hk).2 2
      have h2 : k.1 ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (hp₁.trans_le (hpK k hk).1).le (hpK k hk).2 2
      have h3 : pairKappa 0 lam N * k.2.1 ^ 2 ≤ k.2.1 ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hk1
      linarith
    · refine (pairTau_log_le (H := H) hlam hN hp₁ hV0 (hpK k hk).1 (huK k hk)).trans ?_
      have := mul_le_mul_of_nonneg_right hvx hapos.le
      linarith
  refine ⟨⟨Vm, ?_⟩, ?_⟩
  -- (a) speed bound
  · filter_upwards [eventually_gt_atTop 0, hκ1, hVX] with N hN hk1 hvx k hk w hw t ht
    obtain ⟨ha0, ha1, hM, hτ⟩ := hcommon N hN hk1 hvx k hk
    obtain ⟨z, z', hL, -, hv⟩ := orbit_planar_log hlam hN (hKdom k hk) hw
    obtain ⟨hp, -, -, hA, hB, hAB⟩ := hKdom k hk
    have hκ := pairKappa_pos (s := 0) hlam hN
    have hp2 : k.1 ^ 2 = -(2 * pairKappa 0 lam N *
        Real.log (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))) := by
      rw [Real.log_exp]; field_simp
    have hr1 : Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    rw [hv t, norm_planeMap hA hB hAB]
    refine hL.speed_le_M_abs hp2 hr1 hk1 hM ?_
    have := abs_sub (t) (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)
    linarith
  -- (b) the limits at `±h`
  · intro ε hε
    set δ := min (1 / 2 : ℝ) (ε / (2 * (Vm + P + 1))) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδε : δ * Vm + P * δ ≤ ε / 2 := by
      have h1 : δ ≤ ε / (2 * (Vm + P + 1)) := min_le_right _ _
      have h2 : δ * (Vm + P + 1) ≤ ε / 2 := by
        calc δ * (Vm + P + 1) ≤ ε / (2 * (Vm + P + 1)) * (Vm + P + 1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ε / 2 := by field_simp
      nlinarith
    set c := |Real.log e₁| + |Real.log E| + |Real.log δ| + Real.log (11 + 4 * (E ^ 2 + P ^ 2))
    set G : ℕ → ℝ := fun N => (2 * pairKappa 0 lam N * E ^ 2 +
        pairKappa 0 lam N * |Real.log (pairKappa 0 lam N)| + 2 * pairKappa 0 lam N * c +
        2 * H * (pairKappa 0 lam N * Real.log N)) / p₁ +
        Real.sqrt (pairKappa 0 lam N) * E + P / (e₁ * δ) * X N with hGdef
    have hk := tendsto_kappa0 lam
    have hGt : Tendsto G atTop (𝓝 0) := by
      have h1 := (((((hk.const_mul 2).mul_const (E ^ 2)).add
        (tendsto_kappa0_mul_abs_log lam hlam)).add ((hk.const_mul 2).mul_const c)).add
        ((tendsto_kappa0_mul_log lam).const_mul (2 * H))).div_const p₁
      have h2 := (((Real.continuous_sqrt.tendsto 0).comp hk).mul_const E)
      have h3 := hXt.const_mul (P / (e₁ * δ))
      have h4 := (h1.add h2).add h3
      have e0 : (2 * 0 * E ^ 2 + 0 + 2 * 0 * c + 2 * H * 0) / p₁ + Real.sqrt 0 * E +
          P / (e₁ * δ) * 0 = 0 := by simp
      rw [e0] at h4
      exact h4
    have hPt : Tendsto (fun N => 3 / 2 * G N + Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
        (N : ℝ) ^ (-H) + P * V * X N) atTop (𝓝 0) := by
      have := ((hGt.const_mul (3 / 2)).add hYt).add (hXt.const_mul (P * V))
      simpa using this
    filter_upwards [eventually_gt_atTop 0, hκ1, hVX, hGt.eventually (ge_mem_nhds hε),
      hPt.eventually (ge_mem_nhds (half_pos hε))] with N hN hk1 hvx hGε hPε k hk w hw
    obtain ⟨ha0, ha1, hM, hτ⟩ := hcommon N hN hk1 hvx k hk
    obtain ⟨b1, b2, b3, b4⟩ := tails_log_point hlam hN (hKdom k hk) hw hk1 hM ha0 ha1 hτ hδ0 hδ1
    obtain ⟨hv, hp⟩ := tails_log_err_le (u₀ := k.2.2.2.2) hlam hN hH hp₁ he₁ hV0 hδ0
      (hpK k hk).1 (hpK k hk).2 (heK k hk).1 (heK k hk).2 (huK k hk)
    have hG : G N ≤ ε := hGε
    have hP : 3 / 2 * G N + Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
        (N : ℝ) ^ (-H) + P * V * X N ≤ ε / 2 := hPε
    have hv' := hv.trans hG
    have hp' : PairAngle.logPosErr (pairKappa 0 lam N)
        (Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)))
        (Real.sqrt (pairKappa 0 lam N) * k.2.1) k.1 (E ^ 2 + P ^ 2) ((N : ℝ) ^ (-H)) δ
        (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) ≤ ε := by
      refine hp.trans ?_
      have : 3 / 2 * G N + Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) / (N : ℝ) ^ (-H) +
          δ * Vm + P * V * X N + P * δ ≤ ε := by linarith
      exact this
    exact ⟨b1.trans hv', b2.trans hv', b3.trans hp', b4.trans hp'⟩

end KineticRiesz.LaneG
