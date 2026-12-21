module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftPos
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatPos

/-!
# lem:fieldder, node eq:repeat: the velocity cutoff term (l.2236-2250)

"Use coordinates `(x_k(w), v_k(w))`. At fixed velocity change position to `x_k(t)`: the image has
volume `O(L^d)`, the allowed velocities `O(δ_L^d)`. Alternatively at fixed position change velocity
to `x_k(t)/σ`, image of volume `O(δ_L^d)`. The two Jacobians are bounded away from zero as in
eq:diagvol. Integrating the singularity gives the smaller of `C L^ρ δ_L^d` and
`C L^d σ^{-α} δ_L^ρ`."

Lean route (same argument): the map `z ↦ z(w) = Z_{w,t}(z)` has the Lipschitz left inverse
`Z_{t,w}`, so it is antilipschitz and the `z`-integral is bounded by the integral in the
coordinates `(y,p) = z(w)` (with the bounded density `f_t ≤ C ω_t ≤ C`). There
`x_k(t) = X(y,p) = y + σp + R(y,p)` with `R` `Crσ²`-Lipschitz (`row_lip`), so `y ↦ X(y,p)` and
`p ↦ X(y,p)/σ` are 2-bi-Lipschitz for small `σ`, and each fiber integral of the singularity is
bounded by `fiber_ball_rpow`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- Fiber integral of the singularity through a 2-bi-Lipschitz map:
`∫ 1{p ∈ B̄(c,R)} |y' - φ(p)|^{-α} dp ≤ K R^d R^{-α}`. -/
theorem fiber_ball_rpow {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : Pos d → Pos d}, AntilipschitzWith 2 φ → Measurable φ →
      (∀ a b, ‖φ a - φ b‖ ≤ 2 * ‖a - b‖) → ∀ (c y' : Pos d) (R : ℝ), 0 < R →
      ∫⁻ p, (closedBall c R).indicator 1 p * ENNReal.ofReal (‖y' - φ p‖ ^ (-α)) ≤
        ENNReal.ofReal (K * R ^ d * R ^ (-α)) := by
  obtain ⟨A, hA⟩ := pos_lintegral_comp_le_of_antilipschitz d
  obtain ⟨Cb, hCb0, hCb⟩ := ball_rpow_bound (d := d) hα0 hαd
  refine ⟨((A * 2 : ℝ≥0) : ℝ) ^ d * Cb, by positivity, fun {φ} hφ hφm hφl c y' R hR => ?_⟩
  set G : Pos d → ℝ≥0∞ := (closedBall (φ c) (2 * R)).indicator
    (fun q => ENNReal.ofReal (‖q - y'‖ ^ (-α))) with hG
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp
    ((measurable_id.sub_const _).norm.pow_const _)).indicator measurableSet_closedBall
  have hpt : ∀ p, (closedBall c R).indicator 1 p * ENNReal.ofReal (‖y' - φ p‖ ^ (-α)) ≤
      G (φ p) := by
    intro p
    by_cases hp : p ∈ closedBall c R
    · have hq : φ p ∈ closedBall (φ c) (2 * R) := by
        rw [mem_closedBall, dist_eq_norm] at hp ⊢
        nlinarith [hφl p c]
      rw [indicator_of_mem hp, Pi.one_apply, one_mul, hG, indicator_of_mem hq, norm_sub_rev]
    · rw [indicator_of_notMem hp, zero_mul]; exact bot_le
  have hmono : (R + ‖φ c - y'‖) ^ (-α) ≤ R ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hR (le_add_of_nonneg_right (norm_nonneg _)) (by linarith)
  calc ∫⁻ p, (closedBall c R).indicator 1 p * ENNReal.ofReal (‖y' - φ p‖ ^ (-α))
      ≤ ∫⁻ p, G (φ p) := lintegral_mono hpt
    _ ≤ ((A * 2 : ℝ≥0) : ℝ≥0∞) ^ d * ∫⁻ q, G q := hA hφ hφm hGm
    _ = ENNReal.ofReal (((A * 2 : ℝ≥0) : ℝ) ^ d) *
          ∫⁻ q in closedBall (φ c) (2 * R), ENNReal.ofReal (‖q - y'‖ ^ (-α)) := by
        rw [hG, lintegral_indicator measurableSet_closedBall, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (((A * 2 : ℝ≥0) : ℝ) ^ d) *
          ENNReal.ofReal (Cb * R ^ d * (R + ‖φ c - y'‖) ^ (-α)) :=
        mul_le_mul' le_rfl (hCb (φ c) y' R hR)
    _ ≤ ENNReal.ofReal (((A * 2 : ℝ≥0) : ℝ) ^ d * Cb * R ^ d * R ^ (-α)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : 0 ≤ ((A * 2 : ℝ≥0) : ℝ) ^ d * (Cb * R ^ d) := by positivity
        calc ((A * 2 : ℝ≥0) : ℝ) ^ d * (Cb * R ^ d * (R + ‖φ c - y'‖) ^ (-α))
            = ((A * 2 : ℝ≥0) : ℝ) ^ d * (Cb * R ^ d) * (R + ‖φ c - y'‖) ^ (-α) := by ring
          _ ≤ ((A * 2 : ℝ≥0) : ℝ) ^ d * (Cb * R ^ d) * R ^ (-α) :=
            mul_le_mul_of_nonneg_left hmono h0
          _ = _ := by ring

/-- Position fiber: if `X(y,p) - y - σp` is `ℓ`-Lipschitz with `ℓ ≤ 1/4`, then `y ↦ X(y,p)` is
2-antilipschitz and 2-Lipschitz. -/
theorem xfiber_biLip {X : Phase d → Pos d} {σ ℓ : ℝ}
    (hR : ∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤ ℓ * ‖z - z'‖)
    (hℓ : ℓ ≤ 1 / 4) (p : Pos d) :
    AntilipschitzWith 2 (fun y => X (y, p)) ∧ ∀ a b, ‖X (a, p) - X (b, p)‖ ≤ 2 * ‖a - b‖ := by
  refine ⟨by simpa using fiber_x_anti (E := fun _ => 0) hR hℓ (by simp) p, fun a b => ?_⟩
  have h1 := hR (a, p) (b, p)
  have hn : ‖((a, p) : Phase d) - (b, p)‖ = ‖a - b‖ := by rw [Prod.norm_def]; simp
  rw [hn] at h1
  simp only at h1
  have e : X (a, p) - X (b, p) = (a - b) + ((X (a, p) - a - σ • p) - (X (b, p) - b - σ • p)) := by
    abel
  rw [e]
  calc ‖(a - b) + ((X (a, p) - a - σ • p) - (X (b, p) - b - σ • p))‖
      ≤ ‖a - b‖ + ℓ * ‖a - b‖ := (norm_add_le _ _).trans (by linarith)
    _ ≤ 2 * ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]

/-- Velocity fiber: if `X(y,p) - y - σp` is `ℓ`-Lipschitz with `ℓ ≤ σ/4`, `σ > 0`, then
`p ↦ σ⁻¹X(y,p)` is 2-antilipschitz and 2-Lipschitz. -/
theorem vfiber_biLip {X : Phase d → Pos d} {σ ℓ : ℝ} (hσ : 0 < σ)
    (hR : ∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤ ℓ * ‖z - z'‖)
    (hℓ : ℓ ≤ σ / 4) (y : Pos d) :
    AntilipschitzWith 2 (fun p => σ⁻¹ • X (y, p)) ∧
      ∀ a b, ‖σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b)‖ ≤ 2 * ‖a - b‖ := by
  have key : ∀ a b, ‖(σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b)) - (a - b)‖ ≤ 1 / 4 * ‖a - b‖ := by
    intro a b
    have h1 := hR (y, a) (y, b)
    have hn : ‖((y, a) : Phase d) - (y, b)‖ = ‖a - b‖ := by rw [Prod.norm_def]; simp
    rw [hn] at h1
    simp only at h1
    have e : (σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b)) - (a - b) =
        σ⁻¹ • ((X (y, a) - y - σ • a) - (X (y, b) - y - σ • b)) := by
      rw [show σ⁻¹ • ((X (y, a) - y - σ • a) - (X (y, b) - y - σ • b)) =
          σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b) - (σ⁻¹ * σ) • (a - b) by module,
        inv_mul_cancel₀ hσ.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le)]
    calc σ⁻¹ * ‖(X (y, a) - y - σ • a) - (X (y, b) - y - σ • b)‖ ≤ σ⁻¹ * (σ / 4 * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)))
            (inv_nonneg.2 hσ.le)
      _ = 1 / 4 * ‖a - b‖ := by field_simp
  refine ⟨AntilipschitzWith.of_le_mul_dist fun a b => ?_, fun a b => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    have h2 := norm_sub_norm_le (a - b) ((a - b) - (σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b)))
    rw [sub_sub_cancel, norm_sub_rev (a - b)] at h2
    nlinarith [key a b, norm_nonneg (a - b)]
  · calc ‖σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b)‖
        ≤ ‖a - b‖ + ‖(σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b)) - (a - b)‖ := by
          have := norm_add_le (a - b) ((σ⁻¹ • X (y, a) - σ⁻¹ • X (y, b)) - (a - b))
          rwa [add_sub_cancel] at this
      _ ≤ 2 * ‖a - b‖ := by nlinarith [key a b, norm_nonneg (a - b)]

/-- Volume of a closed ball in `Pos d`. -/
theorem vol_closedBall_pos (c : Pos d) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall c R) =
      ENNReal.ofReal (R ^ d * (volume (closedBall (0 : Pos d) 1)).toReal) := by
  rw [Measure.addHaar_closedBall' _ _ hR, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

theorem measurable_ind_fst (c : Pos d) (R : ℝ) :
    Measurable fun q : Phase d => (closedBall c R).indicator (1 : Pos d → ℝ≥0∞) q.1 :=
  (measurable_one.indicator measurableSet_closedBall).comp measurable_fst

theorem measurable_ind_snd (c : Pos d) (R : ℝ) :
    Measurable fun q : Phase d => (closedBall c R).indicator (1 : Pos d → ℝ≥0∞) q.2 :=
  (measurable_one.indicator measurableSet_closedBall).comp measurable_snd

theorem measurable_sing {X : Phase d → Pos d} (hX : Continuous X) (y' : Pos d) (α : ℝ) :
    Measurable fun q : Phase d => ENNReal.ofReal (‖y' - X q‖ ^ (-α)) :=
  ENNReal.measurable_ofReal.comp ((measurable_const.sub hX.measurable).norm.pow_const _)

/-- Bound 1 (position fiber): `∫ 1{y ∈ B̄(c₁,3L)} 1{p ∈ B̄(c₂,3δ)} |y' - X(y,p)|^{-α} ≤ K L^d L^{-α} δ^d`. -/
theorem band_B1 {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ {X : Phase d → Pos d} {σ ℓ : ℝ}, Continuous X → ℓ ≤ 1 / 4 →
      (∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤ ℓ * ‖z - z'‖) →
      ∀ (c₁ c₂ y' : Pos d) (L δL : ℝ), 0 < L → 0 < δL →
      ∫⁻ q : Phase d, (closedBall c₁ (3 * L)).indicator 1 q.1 *
          (closedBall c₂ (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (‖y' - X q‖ ^ (-α)) ≤
        ENNReal.ofReal (Kq * (L ^ d * L ^ (-α) * δL ^ d)) := by
  obtain ⟨Kf, hKf0, hKf⟩ := fiber_ball_rpow (d := d) hα0 hαd
  set vB := (volume (closedBall (0 : Pos d) 1)).toReal with hvB
  have hvB0 : 0 ≤ vB := ENNReal.toReal_nonneg
  refine ⟨9 ^ d * vB * Kf, by positivity, fun {X σ ℓ} hXc hℓ hR c₁ c₂ y' L δL hL hδ => ?_⟩
  have hm : Measurable fun q : Phase d => (closedBall c₁ (3 * L)).indicator 1 q.1 *
      (closedBall c₂ (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (‖y' - X q‖ ^ (-α)) :=
    ((measurable_ind_fst c₁ (3 * L)).mul (measurable_ind_snd c₂ (3 * δL))).mul
      (measurable_sing hXc y' α)
  have hin : ∀ p : Pos d, ∫⁻ y, (closedBall c₁ (3 * L)).indicator 1 y *
      (closedBall c₂ (3 * δL)).indicator 1 p * ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α)) ≤
      (closedBall c₂ (3 * δL)).indicator 1 p *
        ENNReal.ofReal (Kf * (3 * L) ^ d * (3 * L) ^ (-α)) := by
    intro p
    obtain ⟨ha, hl⟩ := xfiber_biLip hR hℓ p
    have hφm : Measurable fun y => X (y, p) := hXc.measurable.comp (measurable_id.prodMk measurable_const)
    calc ∫⁻ y, (closedBall c₁ (3 * L)).indicator 1 y *
          (closedBall c₂ (3 * δL)).indicator 1 p * ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α))
        = ∫⁻ y, (closedBall c₂ (3 * δL)).indicator 1 p * ((closedBall c₁ (3 * L)).indicator 1 y *
            ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α))) := lintegral_congr fun y => by ring
      _ = (closedBall c₂ (3 * δL)).indicator 1 p * ∫⁻ y, (closedBall c₁ (3 * L)).indicator 1 y *
            ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α)) := by
          refine lintegral_const_mul' _ _ ?_
          by_cases hp : p ∈ closedBall c₂ (3 * δL) <;> simp [hp]
      _ ≤ _ := mul_le_mul' le_rfl (hKf ha hφm hl c₁ y' (3 * L) (by positivity))
  calc ∫⁻ q : Phase d, (closedBall c₁ (3 * L)).indicator 1 q.1 *
          (closedBall c₂ (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (‖y' - X q‖ ^ (-α))
      = ∫⁻ p, ∫⁻ y, (closedBall c₁ (3 * L)).indicator 1 y *
          (closedBall c₂ (3 * δL)).indicator 1 p * ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α)) := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
    _ ≤ ∫⁻ p, (closedBall c₂ (3 * δL)).indicator 1 p *
          ENNReal.ofReal (Kf * (3 * L) ^ d * (3 * L) ^ (-α)) := lintegral_mono hin
    _ = ENNReal.ofReal ((3 * δL) ^ d * vB) * ENNReal.ofReal (Kf * (3 * L) ^ d * (3 * L) ^ (-α)) := by
        rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_closedBall),
          lintegral_indicator_one measurableSet_closedBall, vol_closedBall_pos _ (by positivity)]
    _ ≤ ENNReal.ofReal (9 ^ d * vB * Kf * (L ^ d * L ^ (-α) * δL ^ d)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm3 : (3 * L) ^ (-α) ≤ L ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hL (by linarith) (by linarith)
        have e : (3 * δL) ^ d * vB * (Kf * (3 * L) ^ d * (3 * L) ^ (-α)) =
            9 ^ d * vB * Kf * (L ^ d * δL ^ d) * (3 * L) ^ (-α) := by
          rw [mul_pow, mul_pow, show (9 : ℝ) ^ d = 3 ^ d * 3 ^ d by rw [← mul_pow]; norm_num]
          ring
        rw [e]
        calc 9 ^ d * vB * Kf * (L ^ d * δL ^ d) * (3 * L) ^ (-α)
            ≤ 9 ^ d * vB * Kf * (L ^ d * δL ^ d) * L ^ (-α) :=
              mul_le_mul_of_nonneg_left hm3 (by positivity)
          _ = _ := by ring

/-- Bound 2 (velocity fiber): `∫ 1{y ∈ B̄(c₁,3L)} 1{p ∈ B̄(c₂,3δ)} |y' - X(y,p)|^{-α}
≤ K L^d δ^d δ^{-α} σ^{-α}`. -/
theorem band_B2 {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ {X : Phase d → Pos d} {σ ℓ : ℝ}, Continuous X → 0 < σ → ℓ ≤ σ / 4 →
      (∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤ ℓ * ‖z - z'‖) →
      ∀ (c₁ c₂ y' : Pos d) (L δL : ℝ), 0 < L → 0 < δL →
      ∫⁻ q : Phase d, (closedBall c₁ (3 * L)).indicator 1 q.1 *
          (closedBall c₂ (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (‖y' - X q‖ ^ (-α)) ≤
        ENNReal.ofReal (Kq * (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α)))) := by
  obtain ⟨Kf, hKf0, hKf⟩ := fiber_ball_rpow (d := d) hα0 hαd
  set vB := (volume (closedBall (0 : Pos d) 1)).toReal with hvB
  have hvB0 : 0 ≤ vB := ENNReal.toReal_nonneg
  refine ⟨9 ^ d * vB * Kf, by positivity, fun {X σ ℓ} hXc hσ hℓ hR c₁ c₂ y' L δL hL hδ => ?_⟩
  have hm : Measurable fun q : Phase d => (closedBall c₁ (3 * L)).indicator 1 q.1 *
      (closedBall c₂ (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (‖y' - X q‖ ^ (-α)) :=
    ((measurable_ind_fst c₁ (3 * L)).mul (measurable_ind_snd c₂ (3 * δL))).mul
      (measurable_sing hXc y' α)
  have hsc : ∀ y p, ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α)) =
      ENNReal.ofReal (σ ^ (-α)) * ENNReal.ofReal (‖σ⁻¹ • y' - σ⁻¹ • X (y, p)‖ ^ (-α)) := by
    intro y p
    have e : ‖y' - X (y, p)‖ = σ * ‖σ⁻¹ • y' - σ⁻¹ • X (y, p)‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), ← mul_assoc,
        mul_inv_cancel₀ hσ.ne', one_mul]
    rw [e, Real.mul_rpow hσ.le (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
  have hin : ∀ y : Pos d, ∫⁻ p, (closedBall c₁ (3 * L)).indicator 1 y *
      (closedBall c₂ (3 * δL)).indicator 1 p * ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α)) ≤
      (closedBall c₁ (3 * L)).indicator 1 y * (ENNReal.ofReal (σ ^ (-α)) *
        ENNReal.ofReal (Kf * (3 * δL) ^ d * (3 * δL) ^ (-α))) := by
    intro y
    obtain ⟨ha, hl⟩ := vfiber_biLip hσ hR hℓ y
    have hφc : Continuous fun p : Pos d => σ⁻¹ • X (y, p) := by fun_prop
    have hφm : Measurable fun p => σ⁻¹ • X (y, p) := hφc.measurable
    have hne : (closedBall c₁ (3 * L)).indicator (1 : Pos d → ℝ≥0∞) y * ENNReal.ofReal (σ ^ (-α)) ≠ ⊤ := by
      by_cases hy : y ∈ closedBall c₁ (3 * L) <;> simp [hy]
    calc ∫⁻ p, (closedBall c₁ (3 * L)).indicator 1 y *
          (closedBall c₂ (3 * δL)).indicator 1 p * ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α))
        = ∫⁻ p, ((closedBall c₁ (3 * L)).indicator 1 y * ENNReal.ofReal (σ ^ (-α))) *
            ((closedBall c₂ (3 * δL)).indicator 1 p *
              ENNReal.ofReal (‖σ⁻¹ • y' - (fun p => σ⁻¹ • X (y, p)) p‖ ^ (-α))) :=
          lintegral_congr fun p => by rw [hsc]; ring
      _ = ((closedBall c₁ (3 * L)).indicator 1 y * ENNReal.ofReal (σ ^ (-α))) *
            ∫⁻ p, (closedBall c₂ (3 * δL)).indicator 1 p *
              ENNReal.ofReal (‖σ⁻¹ • y' - (fun p => σ⁻¹ • X (y, p)) p‖ ^ (-α)) :=
          lintegral_const_mul' _ _ hne
      _ ≤ ((closedBall c₁ (3 * L)).indicator 1 y * ENNReal.ofReal (σ ^ (-α))) *
            ENNReal.ofReal (Kf * (3 * δL) ^ d * (3 * δL) ^ (-α)) :=
          mul_le_mul' le_rfl (hKf ha hφm hl c₂ (σ⁻¹ • y') (3 * δL) (by positivity))
      _ = _ := by ring
  calc ∫⁻ q : Phase d, (closedBall c₁ (3 * L)).indicator 1 q.1 *
          (closedBall c₂ (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (‖y' - X q‖ ^ (-α))
      = ∫⁻ y, ∫⁻ p, (closedBall c₁ (3 * L)).indicator 1 y *
          (closedBall c₂ (3 * δL)).indicator 1 p * ENNReal.ofReal (‖y' - X (y, p)‖ ^ (-α)) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    _ ≤ ∫⁻ y, (closedBall c₁ (3 * L)).indicator 1 y * (ENNReal.ofReal (σ ^ (-α)) *
          ENNReal.ofReal (Kf * (3 * δL) ^ d * (3 * δL) ^ (-α))) := lintegral_mono hin
    _ = ENNReal.ofReal ((3 * L) ^ d * vB) * (ENNReal.ofReal (σ ^ (-α)) *
          ENNReal.ofReal (Kf * (3 * δL) ^ d * (3 * δL) ^ (-α))) := by
        rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_closedBall),
          lintegral_indicator_one measurableSet_closedBall, vol_closedBall_pos _ (by positivity)]
    _ ≤ ENNReal.ofReal (9 ^ d * vB * Kf * (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm3 : (3 * δL) ^ (-α) ≤ δL ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)
        have e : (3 * L) ^ d * vB * (σ ^ (-α) * (Kf * (3 * δL) ^ d * (3 * δL) ^ (-α))) =
            9 ^ d * vB * Kf * (L ^ d * δL ^ d * σ ^ (-α)) * (3 * δL) ^ (-α) := by
          rw [mul_pow, mul_pow, show (9 : ℝ) ^ d = 3 ^ d * 3 ^ d by rw [← mul_pow]; norm_num]
          ring
        rw [e]
        have hσa : 0 ≤ σ ^ (-α) := Real.rpow_nonneg hσ.le _
        calc 9 ^ d * vB * Kf * (L ^ d * δL ^ d * σ ^ (-α)) * (3 * δL) ^ (-α)
            ≤ 9 ^ d * vB * Kf * (L ^ d * δL ^ d * σ ^ (-α)) * δL ^ (-α) :=
              mul_le_mul_of_nonneg_left hm3 (by positivity)
          _ = _ := by ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
