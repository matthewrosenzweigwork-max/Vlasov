module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertDerPt
public import KineticRiesz.Impl.LaneC.PropGradientHilbertDerCore
public import KineticRiesz.Impl.LaneC.PropGradientHilbertDerNum
public import KineticRiesz.Impl.LaneC.PropGradientHilbertBand
public import KineticRiesz.Impl.LaneC.LemFieldderLpJ

/-!
# prop:gradient G2 (d), part 5: `sup_y ‖H ∇_v F(·, y)‖_{L²(ω_t²)} ≤ C H^{3/2} M^{x_*−1}` (source l.2441-2453)
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem posMaj_symm (L : ℝ) (a b : Pos d) : posMaj L (a - b) = posMaj L (b - a) := by
  simp only [posMaj, norm_sub_rev]

theorem bandMaj_le_indicator {δL : ℝ} (hδ : 0 < δL) (c X : Pos d) :
    ENNReal.ofReal (bandMaj δL (X - c)) ≤ (closedBall c (3 * δL)).indicator 1 X := by
  by_cases hX : X ∈ closedBall c (3 * δL)
  · rw [indicator_of_mem hX, Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (bandMaj_le_one _ _)
  · rw [indicator_of_notMem hX]
    rw [mem_closedBall, dist_eq_norm, not_le] at hX
    rw [bandMaj_eq_zero_of_ge hδ hX.le, ENNReal.ofReal_zero]

/-- Real per-time majorant: `Cb (C₁ g(a,b) + C₂ H) ≤ B₀ H + Σ_m (bP_m posMaj + bB_m posMaj·bandMaj)`. -/
theorem gMaj_split {N δ H α M r₀ Cb C₁ C₂ : ℝ} (hN : 0 < N) (hH : 0 < H) (hCb : 0 ≤ Cb)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M)
    (a b : Phase d) :
    Cb * (C₁ * gMaj N δ H α M r₀ a b + C₂ * H) ≤
      (Cb + 1) * (C₁ + C₂) * H + ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      ((Cb + 1) * C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) +
        (Cb + 1) * C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2))) := by
  rw [gMaj_eq_sum N δ H α r₀ hn a b]
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀)
  have hterm : ∀ m ∈ S, C₁ * (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (a.1 - b.1) *
        (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
            fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2) +
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2))) ≤
      C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) +
        C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2)) := fun m _ => by
    have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hp0 := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) (a.1 - b.1)
    have hf1 := fastMaj_le_one (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2)
    have hx : 0 ≤ H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) := mul_nonneg hH.le (Real.rpow_nonneg hL.le _)
    rw [posMaj_symm _ (a.1) (b.1)] at hp0 ⊢
    have h1 : H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2) ≤ H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) := by
      calc _ ≤ H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) * 1 := mul_le_mul_of_nonneg_left hf1 hx
        _ = _ := mul_one _
    have h2 := mul_le_mul_of_nonneg_left h1 hp0
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₁.le]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hS0 : 0 ≤ ∑ m ∈ S, (C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) +
      C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
        (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2))) := by
    refine Finset.sum_nonneg fun m _ => ?_
    have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hδ : 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := by
      unfold deltaL
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hN _) hH) (Real.rpow_pos_of_pos hL _)
    have := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1)
    have := bandMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2)
    have := Real.rpow_nonneg hL.le (-α - 1)
    have := Real.rpow_nonneg hL.le (-α)
    have := inv_nonneg.2 hδ.le
    positivity
  have e2 : ∑ m ∈ S, ((Cb + 1) * C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) +
      (Cb + 1) * C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
        (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2))) =
      (Cb + 1) * ∑ m ∈ S, (C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) +
      C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
        (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [e2]
  set T0 := ∑ m ∈ S, (C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) +
      C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
        (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2)))
  nlinarith [mul_le_mul_of_nonneg_left hsum hCb, mul_nonneg hCb hS0, mul_pos hC₁ hH, mul_pos hC₂ hH]


section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-family window bound: `|H⁻¹ ∫_{t₀}^t ξ G| ≤ B + Σ a_m ∫ I_m + Σ b_m ∫ J_m` from `|G| ≤ B + Σ H a_m I_m + Σ H b_m J_m`. -/
theorem enorm_window_le2 {H t₀ t : ℝ} (hH : 0 < H) (ht : t₀ ≤ t) (htH : t - t₀ ≤ H)
    {ξ : ℝ → ℝ} (hξ : ∀ u, |ξ u| ≤ 1) {G : ℝ → E} {B : ℝ} {S : Finset ℕ} {a b : ℕ → ℝ}
    (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m) {I J : ℕ → ℝ → ℝ≥0∞} (hI : ∀ m, Measurable (I m))
    (hJ : ∀ m, Measurable (J m))
    (hG : ∀ u ∈ Ioc t₀ t, ‖G u‖ₑ ≤ ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (H * a m) * I m u +
      ∑ m ∈ S, ENNReal.ofReal (H * b m) * J m u) :
    ‖H⁻¹ • ∫ u in t₀..t, ξ u • G u‖ₑ ≤
      ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (a m) * (∫⁻ u in Ioc t₀ t, I m u) +
        ∑ m ∈ S, ENNReal.ofReal (b m) * (∫⁻ u in Ioc t₀ t, J m u) := by
  have hvol : volume (Ioc t₀ t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal htH
  rw [enorm_smul, intervalIntegral.integral_of_le ht]
  have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc t₀ t))
    (fun u => ξ u • G u)
  have h2 : ∫⁻ u in Ioc t₀ t, ‖ξ u • G u‖ₑ ≤
      ∫⁻ u in Ioc t₀ t, (ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (H * a m) * I m u +
        ∑ m ∈ S, ENNReal.ofReal (H * b m) * J m u) := by
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
    rw [enorm_smul]
    have hx : ‖ξ u‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.2 (hξ u)
    exact (mul_le_mul' hx le_rfl).trans ((one_mul _).le.trans (hG u hu))
  have hmI : Measurable fun u => ∑ m ∈ S, ENNReal.ofReal (H * a m) * I m u :=
    Finset.measurable_sum _ fun m _ => (hI m).const_mul _
  have h3 : ∫⁻ u in Ioc t₀ t, (ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (H * a m) * I m u +
        ∑ m ∈ S, ENNReal.ofReal (H * b m) * J m u) =
      ENNReal.ofReal B * volume (Ioc t₀ t) +
        ∑ m ∈ S, ENNReal.ofReal (H * a m) * (∫⁻ u in Ioc t₀ t, I m u) +
        ∑ m ∈ S, ENNReal.ofReal (H * b m) * (∫⁻ u in Ioc t₀ t, J m u) := by
    rw [lintegral_add_left (show Measurable fun u => ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (H * a m) * I m u
      from measurable_const.add hmI), lintegral_add_left measurable_const,
      lintegral_const, Measure.restrict_apply_univ,
      lintegral_finsetSum _ (fun m _ => (hI m).const_mul _),
      lintegral_finsetSum _ (fun m _ => (hJ m).const_mul _)]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun m _ => lintegral_const_mul _ (hI m)
    · exact Finset.sum_congr rfl fun m _ => lintegral_const_mul _ (hJ m)
  have hHe : ‖H⁻¹‖ₑ = ENNReal.ofReal H⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hH)]
  have hHH : ENNReal.ofReal H⁻¹ * ENNReal.ofReal H = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hH.le), inv_mul_cancel₀ hH.ne', ENNReal.ofReal_one]
  have hc : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal H⁻¹ * ENNReal.ofReal (H * x) = ENNReal.ofReal x := fun x hx => by
    rw [ENNReal.ofReal_mul hH.le, ← mul_assoc, hHH, one_mul]
  rw [hHe]
  calc ENNReal.ofReal H⁻¹ * ‖∫ u in Ioc t₀ t, ξ u • G u‖ₑ
      ≤ ENNReal.ofReal H⁻¹ * (ENNReal.ofReal B * volume (Ioc t₀ t) +
        ∑ m ∈ S, ENNReal.ofReal (H * a m) * (∫⁻ u in Ioc t₀ t, I m u) +
        ∑ m ∈ S, ENNReal.ofReal (H * b m) * (∫⁻ u in Ioc t₀ t, J m u)) :=
        mul_le_mul' le_rfl (h1.trans (h2.trans (le_of_eq h3)))
    _ ≤ ENNReal.ofReal H⁻¹ * (ENNReal.ofReal B * ENNReal.ofReal H +
        ∑ m ∈ S, ENNReal.ofReal (H * a m) * (∫⁻ u in Ioc t₀ t, I m u) +
        ∑ m ∈ S, ENNReal.ofReal (H * b m) * (∫⁻ u in Ioc t₀ t, J m u)) :=
        mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hvol) le_rfl) le_rfl)
    _ = _ := by
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        congr 1
        · rw [mul_comm (ENNReal.ofReal B), ← mul_assoc, hHH, one_mul]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_assoc, hc _ (ha m)]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_assoc, hc _ (hb m)]

end Window

/-- Final numerics for the gradient clause. -/
theorem final_num_der {B b Iw k Q : ℝ} (hB : 0 ≤ B) (hBQ : B ≤ b * Q) (hb : 0 ≤ b) (hIw : 0 ≤ Iw)
    (hk : 0 ≤ k) (hQ : 0 ≤ Q) {X Y Wt : ℝ≥0∞} (hW : Wt = ENNReal.ofReal Iw)
    (hX : X ≤ ENNReal.ofReal (k * Q)) (hY : Y ≤ ENNReal.ofReal (k * Q)) :
    2 * (2 * ENNReal.ofReal B ^ 2 * Wt + 2 * X ^ 2) + 2 * (2 * ENNReal.ofReal 0 ^ 2 * Wt + 2 * Y ^ 2) ≤
      ENNReal.ofReal (((1 + 3 * (b * Real.sqrt Iw + k)) * Q) ^ 2) := by
  have hkQ : 0 ≤ k * Q := mul_nonneg hk hQ
  have hX2 : X ^ 2 ≤ ENNReal.ofReal ((k * Q) ^ 2) := by
    rw [ENNReal.ofReal_pow hkQ]; exact pow_le_pow_left₀ zero_le hX 2
  have hY2 : Y ^ 2 ≤ ENNReal.ofReal ((k * Q) ^ 2) := by
    rw [ENNReal.ofReal_pow hkQ]; exact pow_le_pow_left₀ zero_le hY 2
  have e0 : ENNReal.ofReal B ^ 2 * Wt = ENNReal.ofReal (B ^ 2 * Iw) := by
    rw [hW, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hB]
  rw [ENNReal.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_mul, zero_add, mul_assoc 2 _ Wt, e0]
  calc 2 * (2 * ENNReal.ofReal (B ^ 2 * Iw) + 2 * X ^ 2) + 2 * (2 * Y ^ 2)
      ≤ 2 * (2 * ENNReal.ofReal (B ^ 2 * Iw) + 2 * ENNReal.ofReal ((k * Q) ^ 2)) +
          2 * (2 * ENNReal.ofReal ((k * Q) ^ 2)) := by gcongr
    _ = 4 * ENNReal.ofReal (B ^ 2 * Iw) + 8 * ENNReal.ofReal ((k * Q) ^ 2) := by ring
    _ = ENNReal.ofReal (4 * (B ^ 2 * Iw) + 8 * (k * Q) ^ 2) := by
        have h4 : (0 : ℝ) ≤ 4 * (B ^ 2 * Iw) := by positivity
        have h8 : (0 : ℝ) ≤ 8 * (k * Q) ^ 2 := by positivity
        rw [ENNReal.ofReal_add h4 h8, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : Real.sqrt Iw ^ 2 = Iw := Real.sq_sqrt hIw
        have hs0 : 0 ≤ Real.sqrt Iw := Real.sqrt_nonneg _
        have hB2 : B ^ 2 ≤ (b * Q) ^ 2 := pow_le_pow_left₀ hB hBQ 2
        have h1 : B ^ 2 * Iw ≤ (b * Real.sqrt Iw * Q) ^ 2 := by
          calc B ^ 2 * Iw ≤ (b * Q) ^ 2 * Iw := mul_le_mul_of_nonneg_right hB2 hIw
            _ = (b * Real.sqrt Iw * Q) ^ 2 := by
                have : (b * Real.sqrt Iw * Q) ^ 2 = b ^ 2 * Q ^ 2 * Real.sqrt Iw ^ 2 := by ring
                rw [this, hsq]; ring
        have hy : 0 ≤ b * Real.sqrt Iw * Q := by positivity
        have h2 : 4 * (b * Real.sqrt Iw * Q) ^ 2 + 8 * (k * Q) ^ 2 ≤
            ((1 + 3 * (b * Real.sqrt Iw + k)) * Q) ^ 2 := by
          have : (1 + 3 * (b * Real.sqrt Iw + k)) * Q = Q + 3 * (b * Real.sqrt Iw * Q) + 3 * (k * Q) := by ring
          rw [this]
          nlinarith [mul_nonneg hy hkQ]
        linarith


section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Pointwise per-time bound for `H D_v L♮` in indicator form (source l.2441-2449). -/
theorem dpsi_ind_le {N δ H α M r₀ Cb C₁ C₂ : ℝ} (hN : 0 < N) (hH : 0 < H) (hCb : 0 ≤ Cb)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M)
    (a b : Phase d) {X : ℝ} (hX : X ≤ Cb * (C₁ * gMaj N δ H α M r₀ a b + C₂ * H)) :
    ENNReal.ofReal (H * X) ≤ ENNReal.ofReal ((Cb + 1) * (C₁ + C₂) * H * H) +
      ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
        ENNReal.ofReal (H * ((Cb + 1) * C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1))) *
          (closedBall b.1 (3 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞) a.1 +
      ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
        ENNReal.ofReal (H * ((Cb + 1) * C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
            (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹)) *
          ((closedBall b.1 (3 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞) a.1 *
            (closedBall b.2 (3 * deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))).indicator
              (1 : Pos d → ℝ≥0∞) a.2) := by
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  have hsplit := gMaj_split (d := d) (δ := δ) (α := α) (r₀ := r₀) hN hH hCb hC₁ hC₂ hn a b
  have hLp : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => Real.rpow_pos_of_pos two_pos _
  have hδp : ∀ m : ℕ, 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := fun m => by
    unfold deltaL
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hN _) hH) (Real.rpow_pos_of_pos (hLp m) _)
  have hp0 : ∀ m : ℕ, 0 ≤ H * ((Cb + 1) * C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) := fun m => by
    have := Real.rpow_nonneg (hLp m).le (-α - 1)
    have : 0 ≤ Cb + 1 := by linarith
    positivity
  have hb0 : ∀ m : ℕ, 0 ≤ H * ((Cb + 1) * C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
      (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹) := fun m => by
    have := Real.rpow_nonneg (hLp m).le (-α)
    have := inv_nonneg.2 (hδp m).le
    have : 0 ≤ Cb + 1 := by linarith
    positivity
  have hP : ∀ m : ℕ, 0 ≤ posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) := fun m => posMaj_nonneg _ _
  have hBd : ∀ m : ℕ, 0 ≤ bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2) :=
    fun m => bandMaj_nonneg _ _
  have hreal : H * X ≤ (Cb + 1) * (C₁ + C₂) * H * H +
      ∑ m ∈ S, H * ((Cb + 1) * C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) +
      ∑ m ∈ S, H * ((Cb + 1) * C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
          (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹) *
        (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2)) := by
    have h1 := mul_le_mul_of_nonneg_left (hX.trans hsplit) hH.le
    refine h1.trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ => by ring
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  have hs1 : 0 ≤ ∑ m ∈ S, H * ((Cb + 1) * C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hp0 m) (hP m)
  have hs2 : 0 ≤ ∑ m ∈ S, H * ((Cb + 1) * C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
          (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹) *
        (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1) *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (a.2 - b.2)) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hb0 m) (mul_nonneg (hP m) (hBd m))
  have hc0 : 0 ≤ (Cb + 1) * (C₁ + C₂) * H * H := by
    have : 0 ≤ Cb + 1 := by linarith
    positivity
  rw [ENNReal.ofReal_add (add_nonneg hc0 hs1) hs2, ENNReal.ofReal_add hc0 hs1,
    ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (hp0 m) (hP m)),
    ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (hb0 m) (mul_nonneg (hP m) (hBd m)))]
  have hpos : ∀ m : ℕ, ENNReal.ofReal (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (b.1 - a.1)) ≤
      (closedBall b.1 (3 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞) a.1 := fun m => by
    by_cases hX : a.1 ∈ closedBall b.1 (3 * (2 : ℝ) ^ (-(m : ℝ)))
    · rw [indicator_of_mem hX, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (posMaj_le_one _ _)
    · rw [indicator_of_notMem hX]
      rw [mem_closedBall, dist_eq_norm, not_le, ← norm_neg, neg_sub] at hX
      rw [posMaj_eq_zero (hLp m) hX.le, ENNReal.ofReal_zero]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun m _ => ?_))
    (Finset.sum_le_sum fun m _ => ?_)
  · rw [ENNReal.ofReal_mul (hp0 m)]
    exact mul_le_mul' le_rfl (hpos m)
  · rw [ENNReal.ofReal_mul (hb0 m), ENNReal.ofReal_mul (hP m)]
    exact mul_le_mul' le_rfl (mul_le_mul' (hpos m) (bandMaj_le_indicator (hδp m) b.2 a.2))


theorem sum_part_le {S : Finset ℕ} {u v : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) {K H P : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hP : ∑ m ∈ S, (u m + v m) ≤ P) :
    ∑ m ∈ S, K * (H * u m) ≤ K * H * P ∧ ∑ m ∈ S, K * (H * v m) ≤ K * H * P := by
  have hKH : 0 ≤ K * H := mul_nonneg hK hH
  constructor
  · calc ∑ m ∈ S, K * (H * u m) ≤ ∑ m ∈ S, K * H * (u m + v m) :=
          Finset.sum_le_sum fun m _ => by nlinarith [hv m, mul_nonneg hKH (hv m)]
      _ = K * H * ∑ m ∈ S, (u m + v m) := by rw [Finset.mul_sum]
      _ ≤ K * H * P := mul_le_mul_of_nonneg_left hP hKH
  · calc ∑ m ∈ S, K * (H * v m) ≤ ∑ m ∈ S, K * H * (u m + v m) :=
          Finset.sum_le_sum fun m _ => by nlinarith [hu m, mul_nonneg hKH (hu m)]
      _ = K * H * ∑ m ∈ S, (u m + v m) := by rw [Finset.mul_sum]
      _ ≤ K * H * P := mul_le_mul_of_nonneg_left hP hKH

theorem h_le_grad {H M e : ℝ} (hH : 0 < H) (hH1 : H ≤ 1) (hM : 0 < M) (hM1 : M ≤ 1) (he : 0 < e) :
    H ≤ H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1) := by
  have h1 : H = H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hH]; norm_num
  have h2 : H ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hH.le hH1 (by norm_num)
  have h3 : 1 ≤ M ^ (xStar e - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hM hM1 (by unfold xStar; linarith)
  have h4 : 0 ≤ H ^ (1 / 2 : ℝ) := Real.rpow_nonneg hH.le _
  calc H = H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := h1
    _ ≤ H ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1) := mul_le_mul_of_nonneg_left h3 h4

/-- G2 clause-3 kernel: `sup_y ‖H ∇_v F(·, y)‖²_{L²(ω_t²)} ≤ (C H^{3/2} M^{x_*−1})²` (source l.2441-2453),
for the window integral of the identified derivative `D_u(p, q)` (`dpsi_eq`). -/
theorem der_V (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ : ℝ} (hr₀ : 0 < r₀) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (κ K₀ δ N H M : ℝ), 0 < κ →
      ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ → H ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ q : Phase d,
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          ‖H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • (H •
            ((KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t p) (flowAt Zf u t q) -
                ∫ q', f u q' • KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t p) q').comp
              (fderiv ℝ (flowAt Zf u t) p)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))‖ₑ ^ 2 ≤
        ENNReal.ofReal ((C * (H * (H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1)))) ^ 2) := by
  obtain ⟨Cb, C₁, C₂, hCb, hC₁, hC₂, hD⟩ := dpsi_le hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hαs
  obtain ⟨τ₀, hτ₀, Co, hCo, hocc⟩ := occ_sq_le hd hKreg hs hK hrange hw hf hZ
  obtain ⟨Cd, hCd, hband⟩ := band_occ_sq hd hKreg hs hK hrange hw hf hZ
  obtain ⟨Cg, hCg, hsum⟩ := hilbert_sum_grad he he2
  have hfc := (LemFieldderAux.flowAt_regular hd hKreg hs hK hrange hw hf hZ).2.1
  have hwint : Integrable w := hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
      nlinarith [hw.1 z, sq_nonneg ‖z.2‖])
  have hIw0 : 0 ≤ ∫ z, w z := integral_nonneg fun z => (hw.1 z).le
  have hIw : ∀ t, ∫⁻ p, ENNReal.ofReal (shearWeight w t p) = ENNReal.ofReal (∫ z, w z) := fun t => by
    rw [lintegral_shearWeight_eq hw t,
      ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ fun z => (hw.1 z).le)]
  have hCb1 : 0 < Cb + 1 := by linarith
  set A : ℝ := (Cb + 1) * C₁ with hA
  have hA0 : 0 < A := mul_pos hCb1 hC₁
  set B₀ : ℝ := (Cb + 1) * (C₁ + C₂) with hB₀
  have hB₀0 : 0 < B₀ := mul_pos hCb1 (by linarith)
  set K1 : ℝ := A * Real.sqrt (Co * 3 ^ (d + 1)) with hK1
  set K2 : ℝ := A * Real.sqrt (Cd * 9 ^ d) with hK2
  have hK10 : 0 < K1 := mul_pos hA0 (Real.sqrt_pos.2 (by positivity))
  have hK20 : 0 < K2 := mul_pos hA0 (Real.sqrt_pos.2 (by positivity))
  have hk0 : 0 ≤ (K1 + K2) * Cg := by positivity
  refine ⟨1 + 3 * (B₀ * Real.sqrt (∫ z, w z) + (K1 + K2) * Cg), by positivity, τ₀, hτ₀,
    fun κ K₀ δ N H M hκ hreg hHτ hH1 t ht ξ hξ q => ?_⟩
  obtain ⟨hN, hH, hM, -, hδ1⟩ := LemFieldderAux.fieldlp_regime hκ hreg
  obtain ⟨-, -, -, -, -, -, hMH, -⟩ := id hreg
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  have hSM : ∀ m ∈ S, M ≤ (2 : ℝ) ^ (-(m : ℝ)) := fun m hm => (Finset.mem_filter.1 hm).2.1
  have hLp : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => Real.rpow_pos_of_pos two_pos _
  have hδp : ∀ m : ℕ, 0 < deltaL N δ H (alpha d e) ((2 : ℝ) ^ (-(m : ℝ))) := fun m => by
    unfold deltaL
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hN _) hH) (Real.rpow_pos_of_pos (hLp m) _)
  have ht₀t : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htH : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hcm : Measurable fun u : ℝ => (flowAt Zf u t q).1 :=
    (hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).fst.measurable
  have hcv : Measurable fun u : ℝ => (flowAt Zf u t q).2 :=
    (hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).snd.measurable
  set IP : ℕ → Phase d → ℝ → ℝ≥0∞ := fun m p u =>
    (closedBall (flowAt Zf u t q).1 (3 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
      ((flowAt Zf u t p).1) with hIP
  set IB : ℕ → Phase d → ℝ → ℝ≥0∞ := fun m p u =>
    (closedBall (flowAt Zf u t q).1 (3 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
      ((flowAt Zf u t p).1) *
    (closedBall (flowAt Zf u t q).2 (3 * deltaL N δ H (alpha d e) ((2 : ℝ) ^ (-(m : ℝ))))).indicator
      (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).2) with hIB
  have hIPm : ∀ m, Measurable (Function.uncurry (IP m)) := fun m => measurable_hitInd hfc t hcm _
  have hIBm : ∀ m, Measurable (Function.uncurry (IB m)) := fun m =>
    (measurable_hitInd hfc t hcm _).mul (measurable_hitIndV hfc t hcv _)
  have hoccP : ∀ m, Measurable fun p => ∫⁻ u in Ioc (max (t - H) 0) t, IP m p u := fun m =>
    (hIPm m).lintegral_prod_right' (ν := volume.restrict (Ioc (max (t - H) 0) t))
  have hoccB : ∀ m, Measurable fun p => ∫⁻ u in Ioc (max (t - H) 0) t, IB m p u := fun m =>
    (hIBm m).lintegral_prod_right' (ν := volume.restrict (Ioc (max (t - H) 0) t))
  set bP : ℕ → ℝ := fun m => (Cb + 1) * C₁ * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e) - 1) with hbP
  set bB : ℕ → ℝ := fun m => (Cb + 1) * C₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) *
    (deltaL N δ H (alpha d e) ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ with hbB
  have hbP0 : ∀ m, 0 ≤ bP m := fun m => by
    have := Real.rpow_nonneg (hLp m).le (-(alpha d e) - 1)
    simp only [hbP]; positivity
  have hbB0 : ∀ m, 0 ≤ bB m := fun m => by
    have := Real.rpow_nonneg (hLp m).le (-(alpha d e))
    have := inv_nonneg.2 (hδp m).le
    simp only [hbB]; positivity
  have hF : ∀ p, ‖H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • (H •
            ((KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t p) (flowAt Zf u t q) -
                ∫ q', f u q' • KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t p) q').comp
              (fderiv ℝ (flowAt Zf u t) p)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))‖ₑ ≤
      ENNReal.ofReal (B₀ * H * H) +
        ∑ m ∈ S, ENNReal.ofReal (bP m) * (∫⁻ u in Ioc (max (t - H) 0) t, IP m p u) +
        ∑ m ∈ S, ENNReal.ofReal (bB m) * (∫⁻ u in Ioc (max (t - H) 0) t, IB m p u) := fun p => by
    have hG : ∀ u ∈ Ioc (max (t - H) 0) t, ‖H •
            ((KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t p) (flowAt Zf u t q) -
                ∫ q', f u q' • KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t p) q').comp
              (fderiv ℝ (flowAt Zf u t) p)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ₑ ≤
        ENNReal.ofReal (B₀ * H * H) + ∑ m ∈ S, ENNReal.ofReal (H * bP m) * IP m p u +
          ∑ m ∈ S, ENNReal.ofReal (H * bB m) * IB m p u := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) T := ⟨le_trans (le_max_right _ _) hu.1.le, hu.2.trans ht.2⟩
      have hut : |u - t| ≤ H := by
        have := le_max_left (t - H) 0
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg hH.le]
      exact dpsi_ind_le (α := alpha d e) (r₀ := r₀) hN hH hCb hC₁ hC₂ hn (flowAt Zf u t p) (flowAt Zf u t q)
        (hD κ K₀ δ N H M hreg hH1 u hu' t ht hut p q)
    exact enorm_window_le2 (E := Pos d →L[ℝ] Pos d) (S := S) (a := bP) (b := bB) (I := fun m => IP m p) (J := fun m => IB m p)
      (B := B₀ * H * H) hH ht₀t htH hξ hbP0 hbB0 (fun m => (hIPm m).of_uncurry_left)
      (fun m => (hIBm m).of_uncurry_left) hG
  have hcP : ∀ m ∈ S, 0 < (K1 * (H * (H ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (xStar e - 1)))).toNNReal :=
    fun m _ => by
      rw [Real.toNNReal_pos]
      have := Real.rpow_pos_of_pos hH (1 / 2 : ℝ)
      have := Real.rpow_pos_of_pos (hLp m) (xStar e - 1)
      positivity
  have hcB : ∀ m ∈ S, 0 < (K2 * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))).toNNReal := fun m _ => by
    rw [Real.toNNReal_pos]
    have := Real.rpow_pos_of_pos (hLp m) (-e)
    positivity
  have hbdP : ∀ m ∈ S, ENNReal.ofReal (bP m) ^ 2 *
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * (∫⁻ u in Ioc (max (t - H) 0) t, IP m p u) ^ 2 ≤
      (((K1 * (H * (H ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (xStar e - 1)))).toNNReal : ℝ≥0) :
        ℝ≥0∞) ^ 2 := fun m _ =>
    pos_scale_bd hA0.le hCo.le (hLp m) hH (hocc t ht H hH hHτ _ hcm _ (by positivity [hLp m]))
  have hbdB : ∀ m ∈ S, ENNReal.ofReal (bB m) ^ 2 *
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * (∫⁻ u in Ioc (max (t - H) 0) t, IB m p u) ^ 2 ≤
      (((K2 * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 := fun m hm =>
    band_scale_bd hd hA0.le hCd.le (hLp m) hH (hδp m) (hδ1 _ (hSM m hm))
      (hband t ht H hH _ _ hcm hcv _ _ (by positivity [hLp m]) (by positivity [hδp m]))
  have hcore := der_core (measurable_shearWeight hw t) hoccP hoccB hcP hcB hbdP hbdB hF
  set R : ℝ := H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1) with hR
  have hR0 : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hM.le _)
  have hP := hsum H M hM hMH S hSM
  have hu0 : ∀ m : ℕ, 0 ≤ H ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (xStar e - 1) := fun m =>
    mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg (hLp m).le _)
  have hv0 : ∀ m : ℕ, 0 ≤ ((2 : ℝ) ^ (-(m : ℝ))) ^ (-e) := fun m => Real.rpow_nonneg (hLp m).le _
  have hparts := sum_part_le hu0 hv0 hK10.le hH.le hP
  have hparts2 := sum_part_le hu0 hv0 hK20.le hH.le hP
  have hQk1 : K1 * H * (Cg * R) ≤ (K1 + K2) * Cg * (H * R) := by
    have : 0 ≤ K2 * Cg * (H * R) := by positivity
    nlinarith
  have hQk2 : K2 * H * (Cg * R) ≤ (K1 + K2) * Cg * (H * R) := by
    have : 0 ≤ K1 * Cg * (H * R) := by positivity
    nlinarith
  have hX : ∑ m ∈ S, (((K1 * (H * (H ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (xStar e - 1)))).toNNReal :
      ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal ((K1 + K2) * Cg * (H * R)) := by
    calc _ = ENNReal.ofReal (∑ m ∈ S, K1 * (H * (H ^ (1 / 2 : ℝ) *
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (xStar e - 1)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by have := hu0 m; positivity]; rfl
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hparts.1.trans hQk1)
  have hY : ∑ m ∈ S, (((K2 * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal ((K1 + K2) * Cg * (H * R)) := by
    calc _ = ENNReal.ofReal (∑ m ∈ S, K2 * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by have := hv0 m; positivity]; rfl
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hparts2.2.trans hQk2)
  have hBQ : B₀ * H * H ≤ B₀ * (H * R) := by
    have := h_le_grad hH hH1 hM (hMH.trans hH1) he
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hH.le) hB₀0.le
  exact hcore.trans (final_num_der (by positivity) hBQ hB₀0.le hIw0 hk0 (by positivity) (hIw t) hX hY)

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
