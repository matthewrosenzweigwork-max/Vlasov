module

public import KineticRiesz.Impl.LaneG.FailFiv5Chart

/-!
# [FLOW-CD] node V3a: Householder frame facts and the Lipschitz bound of the chart parameter in `w` (lane V)

* `v_hhFrame_unit`: for unit `e, n, c` with `c ⊥ e` and `n + e ≠ 0`, `hhFrame e n c` is a unit vector orthogonal to `n`;
  hence `chartK σ e b u₀ c w` has unit, orthogonal `A, B` (`v_chartK_sphere`), i.e. it lies in the pair domain
  whenever `‖w‖ > 0`, `b > 0`.
* `v_chartK_sub_le`: `‖chartK … w' - chartK … w‖ ≤ (1 + 18/‖w‖) ‖w' - w‖` where `‖w/‖w‖ + e‖ ≥ 1`.
Used to place the `N^-4`-thickening of `fiv5S` in the enlarged set `fiv5SE` (node V3b). Proof pattern of the
normalisation bound after lane U's GlogChart (not imported). Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

theorem v_norm_normalize_le (x : Pos d) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- Normalisation is `2/‖w‖`-Lipschitz at `w`. -/
theorem v_normalize_sub_le (x w : Pos d) (hw : w ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖w‖⁻¹ • w‖ ≤ 2 * ‖x - w‖ / ‖w‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, inv_zero, smul_zero, zero_sub, norm_neg, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ hwn.ne', le_div_iff₀ hwn]; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : ‖x‖⁻¹ • x - ‖w‖⁻¹ • w = ‖w‖⁻¹ • (x - w) + (‖x‖⁻¹ - ‖w‖⁻¹) • x := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h2 : |‖x‖⁻¹ - ‖w‖⁻¹| * ‖x‖ = |‖w‖ - ‖x‖| / ‖w‖ := by
    rw [inv_sub_inv hxn.ne' hwn.ne', abs_div, abs_of_pos (mul_pos hxn hwn)]
    field_simp
  have h3 : |‖w‖ - ‖x‖| ≤ ‖x - w‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x w
  rw [h2]
  have : ‖w‖⁻¹ * ‖x - w‖ = ‖x - w‖ / ‖w‖ := by rw [inv_mul_eq_div]
  rw [this]
  have h4 : |‖w‖ - ‖x‖| / ‖w‖ ≤ ‖x - w‖ / ‖w‖ := div_le_div_of_nonneg_right h3 hwn.le
  linarith [show 2 * ‖x - w‖ / ‖w‖ = ‖x - w‖ / ‖w‖ + ‖x - w‖ / ‖w‖ by ring]

/-- `hhFrame` through the unit vector `u = (n+e)/‖n+e‖`. -/
theorem v_hhFrame_eq_unit (e n c : Pos d) :
    hhFrame e n c = c - (2 * inner ℝ (‖n + e‖⁻¹ • (n + e)) c) • (‖n + e‖⁻¹ • (n + e)) := by
  unfold hhFrame
  rcases eq_or_ne (n + e) 0 with h | h
  · simp [h]
  have hm : 0 < ‖n + e‖ := norm_pos_iff.2 h
  rw [real_inner_smul_left, smul_smul]
  congr 2
  field_simp

/-- `hhFrame` is `8`-Lipschitz in `n` where `‖n + e‖ ≥ 1` (unit `c`). -/
theorem v_hhFrame_sub_le (e c n n' : Pos d) (hc : ‖c‖ = 1) (hm : 1 ≤ ‖n + e‖) :
    ‖hhFrame e n' c - hhFrame e n c‖ ≤ 8 * ‖n' - n‖ := by
  have hm0 : n + e ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hm)
  rw [v_hhFrame_eq_unit, v_hhFrame_eq_unit]
  set u := ‖n + e‖⁻¹ • (n + e) with hu
  set u' := ‖n' + e‖⁻¹ • (n' + e) with hu'
  have huu : ‖u' - u‖ ≤ 2 * ‖n' - n‖ := by
    have := v_normalize_sub_le (n' + e) (n + e) hm0
    rw [show n' + e - (n + e) = n' - n by abel] at this
    refine this.trans ?_
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos hm)]
    nlinarith [norm_nonneg (n' - n)]
  have hu1 : ‖u‖ ≤ 1 := v_norm_normalize_le _
  have hu1' : ‖u'‖ ≤ 1 := v_norm_normalize_le _
  have e1 : c - (2 * inner ℝ u' c) • u' - (c - (2 * inner ℝ u c) • u) =
      (2 : ℝ) • ((inner ℝ (u - u') c) • u + (inner ℝ u' c) • (u - u')) := by
    rw [inner_sub_left, sub_smul, smul_sub, ← mul_smul, ← mul_smul]
    module
  rw [e1, norm_smul]
  have h1 : ‖(inner ℝ (u - u') c) • u‖ ≤ ‖u' - u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ (u - u') c| * ‖u‖ ≤ (‖u - u'‖ * ‖c‖) * 1 :=
          mul_le_mul (abs_real_inner_le_norm _ _) hu1 (norm_nonneg _) (by positivity)
      _ = ‖u' - u‖ := by rw [hc, norm_sub_rev]; ring
  have h2 : ‖(inner ℝ u' c) • (u - u')‖ ≤ ‖u' - u‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev u u']
    calc |inner ℝ u' c| * ‖u' - u‖ ≤ (‖u'‖ * ‖c‖) * ‖u' - u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * ‖u' - u‖ := by rw [hc]; gcongr
      _ = ‖u' - u‖ := by ring
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [Real.norm_eq_abs, abs_two]
  linarith

/-- For unit `e, n, c`, `c ⊥ e`, `n + e ≠ 0`: `hhFrame e n c` is a unit vector orthogonal to `n`. -/
theorem v_hhFrame_unit {e n c : Pos d} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hc : ‖c‖ = 1)
    (hce : inner ℝ c e = 0) (hm : n + e ≠ 0) :
    ‖hhFrame e n c‖ = 1 ∧ inner ℝ n (hhFrame e n c) = 0 := by
  have hmn : 0 < ‖n + e‖ := norm_pos_iff.2 hm
  have hsq : ‖n + e‖ ^ 2 = 2 + 2 * inner ℝ n e := by
    rw [norm_add_sq_real, hn, he]; ring
  have hnm : inner ℝ n (n + e) = ‖n + e‖ ^ 2 / 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hn, hsq]; ring
  have hcm : inner ℝ (n + e) c = inner ℝ n c := by
    rw [inner_add_left, real_inner_comm c e, hce, add_zero]
  unfold hhFrame
  set m := n + e with hmdef
  set a := 2 * inner ℝ m c / ‖m‖ ^ 2 with ha
  have hm2 : ‖m‖ ^ 2 ≠ 0 := by positivity
  constructor
  · have h1 : ‖c - a • m‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc,
        real_inner_comm, ha]
      field_simp
      ring
    have h0 : 0 ≤ ‖c - a • m‖ := norm_nonneg _
    nlinarith [h1]
  · rw [inner_sub_right, real_inner_smul_right, hnm, ha, hcm]
    field_simp
    ring

/-- A rotation of an orthonormal pair is orthonormal (up to the sign `σ = ±1`). -/
theorem v_rot_sphere {n f : Pos d} (hnn : inner ℝ n n = 1) (hff : inner ℝ f f = 1) (hnf : inner ℝ n f = 0)
    {σ : ℝ} (hσ2 : σ ^ 2 = 1) (θ : ℝ) :
    ‖σ • (Real.cos θ • n - Real.sin θ • f)‖ = 1 ∧ ‖Real.sin θ • n + Real.cos θ • f‖ = 1 ∧
      inner ℝ (σ • (Real.cos θ • n - Real.sin θ • f)) (Real.sin θ • n + Real.cos θ • f) = 0 := by
  have hfn : inner ℝ f n = 0 := by rw [real_inner_comm]; exact hnf
  have hcs := Real.cos_sq_add_sin_sq θ
  have key : ∀ v : Pos d, inner ℝ v v = 1 → ‖v‖ = 1 := fun v hv => by
    rw [real_inner_self_eq_norm_sq] at hv
    have := norm_nonneg v
    nlinarith
  refine ⟨key _ ?_, key _ ?_, ?_⟩
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, hnn, hff, hfn, hnf]
    linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hσ2 + hcs
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hnn, hff, hfn, hnf]
    linear_combination hcs
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right, inner_sub_left, hnn, hff, hfn, hnf]
    ring

/-- `chartK` has unit, orthogonal `A, B` (for `σ = ±1`, unit `e, c`, `c ⊥ e`, `w ≠ 0`, `n_σ + e ≠ 0`). -/
theorem v_chartK_sphere {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e c w : Pos d} (b u₀ : ℝ) (he : ‖e‖ = 1)
    (hc : ‖c‖ = 1) (hce : inner ℝ c e = 0) (hw : w ≠ 0) (hm : ‖w‖⁻¹ • w + e ≠ 0) :
    ‖(chartK σ e b u₀ c w).2.2.1‖ = 1 ∧ ‖(chartK σ e b u₀ c w).2.2.2.1‖ = 1 ∧
      inner ℝ (chartK σ e b u₀ c w).2.2.1 (chartK σ e b u₀ c w).2.2.2.1 = 0 := by
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  obtain ⟨hh1, hnh⟩ := v_hhFrame_unit he hn hc hce hm
  have hnn : inner ℝ (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hff : inner ℝ (hhFrame e (‖w‖⁻¹ • w) c) (hhFrame e (‖w‖⁻¹ • w) c) = 1 := by
    rw [real_inner_self_eq_norm_sq, hh1]; norm_num
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  exact v_rot_sphere hnn hff hnh hσ2 (pairTheta 0 b)

/-- Lipschitz bound of the chart parameter in `w` (unit `c`, `|σ| ≤ 1`, `‖n_w + e‖ ≥ 1`). -/
theorem v_chartK_sub_le {σ : ℝ} (hσ : |σ| ≤ 1) (e : Pos d) (b u₀ : ℝ) {c : Pos d} (hc : ‖c‖ = 1)
    {w : Pos d} (w' : Pos d) (hw : w ≠ 0) (hm : 1 ≤ ‖‖w‖⁻¹ • w + e‖) :
    ‖chartK σ e b u₀ c w' - chartK σ e b u₀ c w‖ ≤ (1 + 18 / ‖w‖) * ‖w' - w‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnn := v_normalize_sub_le w' w hw
  have hhh := v_hhFrame_sub_le e c (‖w‖⁻¹ • w) (‖w'‖⁻¹ • w') hc hm
  set n := ‖w‖⁻¹ • w
  set n' := ‖w'‖⁻¹ • w'
  set f := hhFrame e n c
  set f' := hhFrame e n' c
  set θ := pairTheta 0 b
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have h0 : 0 ≤ ‖w' - w‖ := norm_nonneg _
  have hq : 0 ≤ 18 / ‖w‖ * ‖w' - w‖ := by positivity
  have hnb : ‖n' - n‖ + ‖f' - f‖ ≤ 18 / ‖w‖ * ‖w' - w‖ := by
    have h9 : ‖n' - n‖ + ‖f' - f‖ ≤ 9 * ‖n' - n‖ := by linarith
    have h10 : 9 * ‖n' - n‖ ≤ 9 * (2 * ‖w' - w‖ / ‖w‖) := by linarith
    have h11 : 9 * (2 * ‖w' - w‖ / ‖w‖) = 18 / ‖w‖ * ‖w' - w‖ := by ring
    linarith
  have hA : ‖σ • (Real.cos θ • n' - Real.sin θ • f') - σ • (Real.cos θ • n - Real.sin θ • f)‖ ≤
      ‖n' - n‖ + ‖f' - f‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      show Real.cos θ • n' - Real.sin θ • f' - (Real.cos θ • n - Real.sin θ • f) =
        Real.cos θ • (n' - n) - Real.sin θ • (f' - f) by rw [smul_sub, smul_sub]; abel]
    refine (mul_le_of_le_one_left (norm_nonneg _) hσ).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hcos) (mul_le_of_le_one_left (norm_nonneg _) hsin)
  have hB : ‖(Real.sin θ • n' + Real.cos θ • f') - (Real.sin θ • n + Real.cos θ • f)‖ ≤
      ‖n' - n‖ + ‖f' - f‖ := by
    rw [show Real.sin θ • n' + Real.cos θ • f' - (Real.sin θ • n + Real.cos θ • f) =
        Real.sin θ • (n' - n) + Real.cos θ • (f' - f) by rw [smul_sub, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hsin) (mul_le_of_le_one_left (norm_nonneg _) hcos)
  have hp : ‖‖w'‖ - ‖w‖‖ ≤ ‖w' - w‖ := by
    rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le w' w
  simp only [chartK, Prod.mk_sub_mk, sub_self]
  refine norm_prod_le_iff.2 ⟨hp.trans (by nlinarith), norm_prod_le_iff.2 ⟨by simp; positivity,
    norm_prod_le_iff.2 ⟨hA.trans (by nlinarith), norm_prod_le_iff.2 ⟨hB.trans (by nlinarith),
      by simp; positivity⟩⟩⟩⟩

end KineticRiesz.Impl.LaneV
