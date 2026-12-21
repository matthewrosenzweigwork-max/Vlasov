module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertPt

/-!
# prop:gradient G2 (b), part 2: the single-source field in `L²(ω_t²)` (source l.2423-2450)

For a single source and no `1/(N−1)` factor,
`F(z,y) = H⁻¹ ∫_{t₀}^t ξ(u) L♮_u(Z_{u,t} z, Z_{u,t} y) du`, `t₀ = (t−H)∨0`, `|ξ| ≤ 1`.
`hilbert_F_L2` proves `∫ ω_t² |F(q,·)|² ≤ (C H^{-e})²` and `∫ ω_t² |F(·,q)|² ≤ (C H^{-e})²` for every fixed `q`.
The ingredients are:
* the pointwise scale bound `Lsharp_norm_scales`;
* the per-scale occupation bound `occ_sq_le` (PRD-52);
* Cauchy–Schwarz over the scales, with weights `min(L^{-e}, H^{-1/2} L^{x_*})`;
* the G1 sum `hilbert_sum_F`.
The internal hypotheses `H ≤ τ₀` and `H ≤ 1` are discharged by the G2 assembly from `ShiftRegime` (P52-1).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The windowed time average of a pointwise-majorised integrand. -/
theorem enorm_window_le {H t₀ t : ℝ} (hH : 0 < H) (ht : t₀ ≤ t) (htH : t - t₀ ≤ H)
    {ξ : ℝ → ℝ} (hξ : ∀ u, |ξ u| ≤ 1) {G : ℝ → Pos d} {B : ℝ} {S : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ m, 0 ≤ a m) {I : ℕ → ℝ → ℝ≥0∞} (hI : ∀ m, Measurable (I m))
    (hG : ∀ u ∈ Ioc t₀ t, ‖G u‖ₑ ≤ ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (a m) * I m u) :
    ‖H⁻¹ • ∫ u in t₀..t, ξ u • G u‖ₑ ≤
      ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (a m * H⁻¹) * ∫⁻ u in Ioc t₀ t, I m u := by
  have hvol : volume (Ioc t₀ t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal htH
  rw [enorm_smul, intervalIntegral.integral_of_le ht]
  have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc t₀ t))
    (fun u => ξ u • G u)
  have h2 : ∫⁻ u in Ioc t₀ t, ‖ξ u • G u‖ₑ ≤
      ∫⁻ u in Ioc t₀ t, (ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (a m) * I m u) := by
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
    rw [enorm_smul]
    have hx : ‖ξ u‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.2 (hξ u)
    exact (mul_le_mul' hx le_rfl).trans ((one_mul _).le.trans (hG u hu))
  have h3 : ∫⁻ u in Ioc t₀ t, (ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (a m) * I m u) =
      ENNReal.ofReal B * volume (Ioc t₀ t) +
        ∑ m ∈ S, ENNReal.ofReal (a m) * ∫⁻ u in Ioc t₀ t, I m u := by
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      lintegral_finsetSum _ (fun m _ => (hI m).const_mul _)]
    congr 1
    exact Finset.sum_congr rfl fun m _ => lintegral_const_mul _ (hI m)
  have hHe : ‖H⁻¹‖ₑ = ENNReal.ofReal H⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hH)]
  have hHH : ENNReal.ofReal H⁻¹ * ENNReal.ofReal H = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hH.le), inv_mul_cancel₀ hH.ne', ENNReal.ofReal_one]
  rw [hHe]
  calc ENNReal.ofReal H⁻¹ * ‖∫ u in Ioc t₀ t, ξ u • G u‖ₑ
      ≤ ENNReal.ofReal H⁻¹ * (ENNReal.ofReal B * volume (Ioc t₀ t) +
        ∑ m ∈ S, ENNReal.ofReal (a m) * ∫⁻ u in Ioc t₀ t, I m u) :=
        mul_le_mul' le_rfl (h1.trans (h2.trans (le_of_eq h3)))
    _ ≤ ENNReal.ofReal H⁻¹ * (ENNReal.ofReal B * ENNReal.ofReal H +
        ∑ m ∈ S, ENNReal.ofReal (a m) * ∫⁻ u in Ioc t₀ t, I m u) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hvol) le_rfl)
    _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · rw [mul_comm (ENNReal.ofReal B), ← mul_assoc, hHH, one_mul]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [ENNReal.ofReal_mul (ha m), ← mul_assoc, mul_comm (ENNReal.ofReal H⁻¹)]

/-- Abstract core: pointwise majorant `B + Σ b_m occ_m`, per-scale `L²(W)` bounds `c_m`. -/
theorem field_core {W : Phase d → ℝ≥0∞} (hW : Measurable W) {S : Finset ℕ}
    {occ : ℕ → Phase d → ℝ≥0∞} (hocc : ∀ m, Measurable (occ m)) {B : ℝ} {b : ℕ → ℝ}
    {c : ℕ → ℝ≥0} (hc : ∀ m ∈ S, 0 < c m)
    (hbd : ∀ m ∈ S, ENNReal.ofReal (b m) ^ 2 * ∫⁻ p, W p * occ m p ^ 2 ≤ (c m : ℝ≥0∞) ^ 2)
    {F : Phase d → ℝ≥0∞}
    (hF : ∀ p, F p ≤ ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (b m) * occ m p) :
    ∫⁻ p, W p * F p ^ 2 ≤
      2 * ENNReal.ofReal B ^ 2 * (∫⁻ p, W p) + 2 * (∑ m ∈ S, (c m : ℝ≥0∞)) ^ 2 := by
  set Y : ℕ → Phase d → ℝ≥0∞ := fun m p => ENNReal.ofReal (b m) * occ m p with hY
  have hYm : ∀ m, Measurable (Y m) := fun m => (hocc m).const_mul _
  set sc : ℝ≥0∞ := ∑ m ∈ S, (c m : ℝ≥0∞) with hsc
  have hpt : ∀ p, W p * F p ^ 2 ≤ W p * (2 * ENNReal.ofReal B ^ 2) +
      2 * sc * ∑ m ∈ S, ((c m : ℝ≥0∞))⁻¹ * (W p * Y m p ^ 2) := fun p => by
    have h1 : F p ^ 2 ≤ 2 * ENNReal.ofReal B ^ 2 + 2 * (∑ m ∈ S, Y m p) ^ 2 :=
      (pow_le_pow_left₀ zero_le (hF p) 2).trans (enn_add_sq_le _ _)
    have h2 := enn_sq_sum_le S (fun m => Y m p) c hc
    calc W p * F p ^ 2 ≤ W p * (2 * ENNReal.ofReal B ^ 2 + 2 * (sc * ∑ m ∈ S, Y m p ^ 2 / (c m : ℝ≥0∞))) :=
          mul_le_mul' le_rfl (h1.trans (add_le_add le_rfl (mul_le_mul' le_rfl h2)))
      _ = _ := by
          rw [mul_add]
          congr 1
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [div_eq_mul_inv]; ring
  have hmeas1 : Measurable fun p => W p * (2 * ENNReal.ofReal B ^ 2) := hW.mul_const _
  have hmeas2 : ∀ m, Measurable fun p => ((c m : ℝ≥0∞))⁻¹ * (W p * Y m p ^ 2) := fun m =>
    (hW.mul ((hYm m).pow_const 2)).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hmeas1, lintegral_mul_const _ hW,
    lintegral_const_mul _ (Finset.measurable_sum _ fun m _ => hmeas2 m),
    lintegral_finsetSum _ fun m _ => hmeas2 m]
  rw [mul_comm (∫⁻ p, W p) _]
  refine add_le_add le_rfl ?_
  rw [sq, ← mul_assoc]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun m hm => ?_)
  rw [lintegral_const_mul (f := fun p => W p * Y m p ^ 2) _ (hW.mul ((hYm m).pow_const 2))]
  have hY2 : ∫⁻ p, W p * Y m p ^ 2 = ENNReal.ofReal (b m) ^ 2 * ∫⁻ p, W p * occ m p ^ 2 := by
    rw [← lintegral_const_mul (f := fun p => W p * occ m p ^ 2) _ (hW.mul ((hocc m).pow_const 2))]
    refine lintegral_congr fun p => ?_
    simp only [hY, mul_pow]; ring
  have hc0 : (c m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hc m hm).ne'
  calc ((c m : ℝ≥0∞))⁻¹ * ∫⁻ p, W p * Y m p ^ 2 ≤ ((c m : ℝ≥0∞))⁻¹ * (c m : ℝ≥0∞) ^ 2 :=
        mul_le_mul' le_rfl (hY2 ▸ hbd m hm)
    _ = c m := by
        rw [sq, ← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]

/-- The per-scale real inequality (`α = d/2 + e`, `x_* = 1/2 − e`). -/
theorem scale_real {e A Co L H : ℝ} (hCo : 0 ≤ Co) (hL : 0 < L) (hH : 0 < H) :
    (A * L ^ (-(alpha d e)) * H⁻¹) ^ 2 * (Co * min (H ^ 2 * (2 * L) ^ d) (H * (2 * L) ^ (d + 1))) ≤
      (A * Real.sqrt (Co * 2 ^ (d + 1)) * min (L ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e)) ^ 2 := by
  have hu0 : 0 ≤ L ^ (-e) := Real.rpow_nonneg hL.le _
  have hv0 : 0 ≤ H ^ (-(1 / 2 : ℝ)) * L ^ xStar e :=
    mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hL.le _)
  have b1 : (L ^ (-(alpha d e)) * H⁻¹) ^ 2 * (H ^ 2 * (2 * L) ^ d) = 2 ^ d * (L ^ (-e)) ^ 2 := by
    have h := scale_branch_one (d := d) (e := e) hL
    calc _ = ((L ^ (-(alpha d e))) ^ 2 * L ^ d) * 2 ^ d * (H⁻¹ * H) ^ 2 := by ring
      _ = _ := by rw [h, inv_mul_cancel₀ hH.ne']; ring
  have b2 : (L ^ (-(alpha d e)) * H⁻¹) ^ 2 * (H * (2 * L) ^ (d + 1)) =
      2 ^ (d + 1) * (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e) ^ 2 := by
    have h := scale_branch_two (d := d) (e := e) hL hH
    calc _ = ((L ^ (-(alpha d e))) ^ 2 * L ^ (d + 1) * H⁻¹) * 2 ^ (d + 1) * (H⁻¹ * H) := by ring
      _ = _ := by rw [h, inv_mul_cancel₀ hH.ne']; ring
  have hq : 0 ≤ (L ^ (-(alpha d e)) * H⁻¹) ^ 2 := sq_nonneg _
  have hm : (L ^ (-(alpha d e)) * H⁻¹) ^ 2 * min (H ^ 2 * (2 * L) ^ d) (H * (2 * L) ^ (d + 1)) ≤
      2 ^ (d + 1) * min (L ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e) ^ 2 := by
    rcases le_total (L ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e) with huv | huv
    · rw [min_eq_left huv]
      calc _ ≤ (L ^ (-(alpha d e)) * H⁻¹) ^ 2 * (H ^ 2 * (2 * L) ^ d) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hq
        _ = 2 ^ d * (L ^ (-e)) ^ 2 := b1
        _ ≤ 2 ^ (d + 1) * (L ^ (-e)) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ d)) (sq_nonneg _)
    · rw [min_eq_right huv]
      calc _ ≤ (L ^ (-(alpha d e)) * H⁻¹) ^ 2 * (H * (2 * L) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hq
        _ = _ := b2
  have hs : Real.sqrt (Co * 2 ^ (d + 1)) ^ 2 = Co * 2 ^ (d + 1) := Real.sq_sqrt (by positivity)
  calc (A * L ^ (-(alpha d e)) * H⁻¹) ^ 2 * (Co * min (H ^ 2 * (2 * L) ^ d) (H * (2 * L) ^ (d + 1)))
      = A ^ 2 * Co * ((L ^ (-(alpha d e)) * H⁻¹) ^ 2 *
          min (H ^ 2 * (2 * L) ^ d) (H * (2 * L) ^ (d + 1))) := by ring
    _ ≤ A ^ 2 * Co * (2 ^ (d + 1) * min (L ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e) ^ 2) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, hs]; ring

/-- Per-scale bound in `ℝ≥0∞` form, with `c = (κ min(L^{-e}, H^{-1/2} L^{x_*}))₊`. -/
theorem scale_bd {e A Co L H : ℝ} (hA : 0 ≤ A) (hCo : 0 ≤ Co) (hL : 0 < L) (hH : 0 < H)
    {X : ℝ≥0∞} (hX : X ≤ ENNReal.ofReal (Co * min (H ^ 2 * (2 * L) ^ d) (H * (2 * L) ^ (d + 1)))) :
    ENNReal.ofReal (A * L ^ (-(alpha d e)) * H⁻¹) ^ 2 * X ≤
      (((A * Real.sqrt (Co * 2 ^ (d + 1)) *
        min (L ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e)).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 := by
  have hb : 0 ≤ A * L ^ (-(alpha d e)) * H⁻¹ :=
    mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hL.le _)) (inv_nonneg.2 hH.le)
  have hc : 0 ≤ A * Real.sqrt (Co * 2 ^ (d + 1)) * min (L ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e) :=
    mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) (le_min (Real.rpow_nonneg hL.le _)
      (mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hL.le _)))
  calc _ ≤ ENNReal.ofReal (A * L ^ (-(alpha d e)) * H⁻¹) ^ 2 *
        ENNReal.ofReal (Co * min (H ^ 2 * (2 * L) ^ d) (H * (2 * L) ^ (d + 1))) :=
        mul_le_mul' le_rfl hX
    _ = ENNReal.ofReal ((A * L ^ (-(alpha d e)) * H⁻¹) ^ 2 *
        (Co * min (H ^ 2 * (2 * L) ^ d) (H * (2 * L) ^ (d + 1)))) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hb]
    _ ≤ ENNReal.ofReal ((A * Real.sqrt (Co * 2 ^ (d + 1)) *
        min (L ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e)) ^ 2) :=
        ENNReal.ofReal_le_ofReal (scale_real hCo hL hH)
    _ = _ := by rw [ENNReal.ofReal_pow hc]; rfl

/-- The sum of the per-scale weights. -/
theorem sum_cw_le {e κs CF H : ℝ} (hκ : 0 ≤ κs) (hH : 0 < H) (S : Finset ℕ)
    (hsum : ∑ m ∈ S, min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
        (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e) ≤ CF * H ^ (-e)) :
    ∑ m ∈ S, (((κs * min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
        (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal (κs * (CF * H ^ (-e))) := by
  have hnn : ∀ m ∈ S, 0 ≤ κs * min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
      (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e) := fun m _ =>
    mul_nonneg hκ (le_min (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg (by positivity) _)))
  have heq : ∑ m ∈ S, (((κs * min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
        (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e)).toNNReal : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (∑ m ∈ S, κs * min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
        (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]; rfl
  rw [heq, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum hκ)

/-- The final numeric step: `2B²|ω| + 2(κ C_F H^{-e})² ≤ (C H^{-e})²` for `H ≤ 1`. -/
theorem final_num {B Iw κs CF H e : ℝ} (hB : 0 ≤ B) (hIw : 0 ≤ Iw) (hκs : 0 ≤ κs) (hCF : 0 ≤ CF)
    (hH : 0 < H) (hH1 : H ≤ 1) (he : 0 < e) {X Y : ℝ≥0∞} (hX : X = ENNReal.ofReal Iw)
    (hY : Y ≤ ENNReal.ofReal (κs * (CF * H ^ (-e)))) :
    2 * ENNReal.ofReal B ^ 2 * X + 2 * Y ^ 2 ≤
      ENNReal.ofReal (((1 + 2 * (B * Real.sqrt Iw + κs * CF)) * H ^ (-e)) ^ 2) := by
  have hh1 : 1 ≤ H ^ (-e) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH1 (by linarith)
  have hx0 : 0 ≤ κs * (CF * H ^ (-e)) := by positivity
  have e1 : 2 * ENNReal.ofReal B ^ 2 * ENNReal.ofReal Iw = ENNReal.ofReal (2 * B ^ 2 * Iw) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_pow hB,
      ENNReal.ofReal_ofNat]
  have e2 : 2 * ENNReal.ofReal (κs * (CF * H ^ (-e))) ^ 2 =
      ENNReal.ofReal (2 * (κs * (CF * H ^ (-e))) ^ 2) := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_pow hx0, ENNReal.ofReal_ofNat]
  rw [hX]
  calc 2 * ENNReal.ofReal B ^ 2 * ENNReal.ofReal Iw + 2 * Y ^ 2
      ≤ 2 * ENNReal.ofReal B ^ 2 * ENNReal.ofReal Iw +
          2 * ENNReal.ofReal (κs * (CF * H ^ (-e))) ^ 2 :=
        add_le_add le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 2))
    _ = ENNReal.ofReal (2 * B ^ 2 * Iw + 2 * (κs * (CF * H ^ (-e))) ^ 2) := by
        rw [e1, e2, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : Real.sqrt Iw ^ 2 = Iw := Real.sq_sqrt hIw
        have hyy : (B * Real.sqrt Iw) ^ 2 = B ^ 2 * Iw := by rw [mul_pow, hsq]
        have hy : 0 ≤ B * Real.sqrt Iw := by positivity
        have hz : 0 ≤ κs * CF := by positivity
        have hhh : 1 ≤ (H ^ (-e)) ^ 2 := one_le_pow₀ hh1
        have hkey : 2 * B ^ 2 * Iw + 2 * (κs * CF) ^ 2 ≤
            (1 + 2 * (B * Real.sqrt Iw + κs * CF)) ^ 2 := by
          nlinarith [sq_nonneg (B * Real.sqrt Iw - κs * CF)]
        have h0 : 0 ≤ 2 * B ^ 2 * Iw := by positivity
        calc 2 * B ^ 2 * Iw + 2 * (κs * (CF * H ^ (-e))) ^ 2
            ≤ (2 * B ^ 2 * Iw) * (H ^ (-e)) ^ 2 + 2 * (κs * CF) ^ 2 * (H ^ (-e)) ^ 2 := by
              have : 2 * (κs * (CF * H ^ (-e))) ^ 2 = 2 * (κs * CF) ^ 2 * (H ^ (-e)) ^ 2 := by ring
              rw [this]
              exact add_le_add (le_mul_of_one_le_right h0 hhh) le_rfl
          _ = (2 * B ^ 2 * Iw + 2 * (κs * CF) ^ 2) * (H ^ (-e)) ^ 2 := by ring
          _ ≤ (1 + 2 * (B * Real.sqrt Iw + κs * CF)) ^ 2 * (H ^ (-e)) ^ 2 :=
              mul_le_mul_of_nonneg_right hkey (by positivity)
          _ = _ := by ring

/-- One orientation, abstractly: a pointwise scale majorant, the per-scale occupation bound and the
G1 sum give `∫ W |F|² ≤ (C H^{-e})²` with an explicit `C`. -/
theorem orient_bound {W : Phase d → ℝ≥0∞} (hW : Measurable W) {Iw : ℝ} (hIw0 : 0 ≤ Iw)
    (hIw : ∫⁻ p, W p = ENNReal.ofReal Iw) {t₀ t H e B A₁ Co CF : ℝ} (hH : 0 < H) (hH1 : H ≤ 1)
    (he : 0 < e) (ht : t₀ ≤ t) (htH : t - t₀ ≤ H) (hB : 0 ≤ B) (hA₁ : 0 < A₁) (hCo : 0 < Co)
    (hCF : 0 ≤ CF) {S : Finset ℕ}
    (hsumF : ∑ m ∈ S, min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
        (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e) ≤ CF * H ^ (-e))
    {I : ℕ → Phase d → ℝ → ℝ≥0∞} (hIm : ∀ m, Measurable (Function.uncurry (I m)))
    (hocc : ∀ m ∈ S, ∫⁻ p, W p * (∫⁻ u in Ioc t₀ t, I m p u) ^ 2 ≤
      ENNReal.ofReal (Co * min (H ^ 2 * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d)
        (H * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ (d + 1))))
    {ξ : ℝ → ℝ} (hξ : ∀ u, |ξ u| ≤ 1) {G : Phase d → ℝ → Pos d}
    (hG : ∀ p, ∀ u ∈ Ioc t₀ t, ‖G p u‖ₑ ≤ ENNReal.ofReal B +
      ∑ m ∈ S, ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e))) * I m p u) :
    ∫⁻ p, W p * ‖H⁻¹ • ∫ u in t₀..t, ξ u • G p u‖ₑ ^ 2 ≤
      ENNReal.ofReal (((1 + 2 * (B * Real.sqrt Iw + A₁ * Real.sqrt (Co * 2 ^ (d + 1)) * CF)) *
        H ^ (-e)) ^ 2) := by
  have hLpos : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => by positivity
  have hκs0 : 0 < A₁ * Real.sqrt (Co * 2 ^ (d + 1)) := mul_pos hA₁ (Real.sqrt_pos.2 (by positivity))
  have hcwpos : ∀ m ∈ S, 0 < (A₁ * Real.sqrt (Co * 2 ^ (d + 1)) *
      min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
        (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e)).toNNReal := fun m _ => by
    rw [Real.toNNReal_pos]
    exact mul_pos hκs0 (lt_min (Real.rpow_pos_of_pos (hLpos m) _)
      (mul_pos (Real.rpow_pos_of_pos hH _) (Real.rpow_pos_of_pos (hLpos m) _)))
  have hoccm : ∀ m, Measurable fun p => ∫⁻ u in Ioc t₀ t, I m p u := fun m =>
    (hIm m).lintegral_prod_right' (ν := volume.restrict (Ioc t₀ t))
  have ha : ∀ m : ℕ, 0 ≤ A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) := fun m =>
    mul_nonneg hA₁.le (Real.rpow_nonneg (hLpos m).le _)
  have hIu : ∀ p m, Measurable (I m p) := fun p m => (hIm m).comp measurable_prodMk_left
  have hcore := field_core hW hoccm hcwpos
    (fun m hm => scale_bd hA₁.le hCo.le (hLpos m) hH (hocc m hm)) (B := B)
    (F := fun p => ‖H⁻¹ • ∫ u in t₀..t, ξ u • G p u‖ₑ)
    (fun p => enorm_window_le hH ht htH hξ ha (hIu p) (hG p))
  exact hcore.trans (final_num hB hIw0 hκs0.le hCF hH hH1 he hIw (sum_cw_le hκs0.le hH S hsumF))

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem enorm_Lsharp_scales {χ : Pos d → ℝ} {r₀ M N δ H e B A : ℝ} {g : Phase d → ℝ} (hA : 0 ≤ A)
    {S : Finset ℕ} {a b : Phase d}
    (h : ‖Lsharp K χ r₀ M N δ H (alpha d e) g a b‖ ≤ B + ∑ m ∈ S,
        A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) *
          (closedBall b.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ) a.1) :
    ‖Lsharp K χ r₀ M N δ H (alpha d e) g a b‖ₑ ≤ ENNReal.ofReal B + ∑ m ∈ S,
        ENNReal.ofReal (A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e))) *
          (closedBall b.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞) a.1 := by
  have hnn : ∀ m ∈ S, 0 ≤ A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) *
      (closedBall b.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ) a.1 := fun m _ =>
    mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by positivity) _))
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  refine (ENNReal.ofReal_add_le).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg (by positivity) _)), ofReal_indicator_one]

theorem enn_term_le {A A₁ P : ℝ} (hA : A ≤ A₁) (hP : 0 ≤ P) (x y : Pos d) (ρ : ℝ) :
    ENNReal.ofReal (A * P) * (closedBall y ρ).indicator (1 : Pos d → ℝ≥0∞) x ≤
      ENNReal.ofReal (A₁ * P) * (closedBall y ρ).indicator (1 : Pos d → ℝ≥0∞) x :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA hP)) le_rfl

theorem enn_term_swap_le {A A₁ P : ℝ} (hA : A ≤ A₁) (hP : 0 ≤ P) (x y : Pos d) (ρ : ℝ) :
    ENNReal.ofReal (A * P) * (closedBall y ρ).indicator (1 : Pos d → ℝ≥0∞) x ≤
      ENNReal.ofReal (A₁ * P) * (closedBall x ρ).indicator (1 : Pos d → ℝ≥0∞) y := by
  rw [← ofReal_indicator_one, ← ofReal_indicator_one, indicator_closedBall_comm,
    ofReal_indicator_one]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA hP)) le_rfl

/-- Both orientations of the pointwise majorant, centred at the orbit of the fixed point `q`. -/
theorem lsharp_orient_pt {χ : Pos d → ℝ} {r₀ M N δ H e B A : ℝ} (hA : 0 ≤ A) {S : Finset ℕ}
    {g : Phase d → ℝ} {a b : Phase d}
    (h1 : ‖Lsharp K χ r₀ M N δ H (alpha d e) g a b‖ ≤ B + ∑ m ∈ S,
        A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) *
          (closedBall b.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ) a.1)
    (h2 : ‖Lsharp K χ r₀ M N δ H (alpha d e) g b a‖ ≤ B + ∑ m ∈ S,
        A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) *
          (closedBall a.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ) b.1) :
    (‖Lsharp K χ r₀ M N δ H (alpha d e) g a b‖ₑ ≤ ENNReal.ofReal B + ∑ m ∈ S,
        ENNReal.ofReal ((A + 1) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e))) *
          (closedBall a.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞) b.1) ∧
    (‖Lsharp K χ r₀ M N δ H (alpha d e) g b a‖ₑ ≤ ENNReal.ofReal B + ∑ m ∈ S,
        ENNReal.ofReal ((A + 1) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e))) *
          (closedBall a.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞) b.1) := by
  have hA1 : A ≤ A + 1 := by linarith
  refine ⟨(enorm_Lsharp_scales hA h1).trans (add_le_add le_rfl (Finset.sum_le_sum fun m _ =>
      enn_term_swap_le hA1 (Real.rpow_nonneg (by positivity) _) _ _ _)),
    (enorm_Lsharp_scales hA h2).trans (add_le_add le_rfl (Finset.sum_le_sum fun m _ =>
      enn_term_le hA1 (Real.rpow_nonneg (by positivity) _) _ _ _))⟩

/-- G2 (b): single-source field in `L²(ω_t²)`, both orientations, uniform in the fixed point `q`. -/
theorem hilbert_F_L2 (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ : ℝ} (hr₀ : 0 < r₀) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (κ K₀ δ N H M : ℝ),
      ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ → H ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ q : Phase d,
      (∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          ‖H⁻¹ • ∫ u in (max (t - H) 0)..t,
            ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t q) (flowAt Zf u t p)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((C * H ^ (-e)) ^ 2)) ∧
      (∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          ‖H⁻¹ • ∫ u in (max (t - H) 0)..t,
            ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t p) (flowAt Zf u t q)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((C * H ^ (-e)) ^ 2)) := by
  obtain ⟨B, A, hB0, hA0, hL⟩ := Lsharp_norm_scales hd hs hKreg hK hχ hαs hr₀ hw hf
  obtain ⟨τ₀, hτ₀, Co, hCo, hocc⟩ := occ_sq_le hd hKreg hs hK hrange hw hf hZ
  obtain ⟨CF, hCF, hsumF⟩ := hilbert_sum_F he he2
  have hfc := (LemFieldderAux.flowAt_regular hd hKreg hs hK hrange hw hf hZ).2.1
  have hwint : Integrable w := hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
      nlinarith [hw.1 z, sq_nonneg ‖z.2‖])
  have hIw0 : 0 ≤ ∫ z, w z := integral_nonneg fun z => (hw.1 z).le
  have hIw : ∀ t, ∫⁻ p, ENNReal.ofReal (shearWeight w t p) = ENNReal.ofReal (∫ z, w z) := fun t => by
    rw [lintegral_shearWeight_eq hw t,
      ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ fun z => (hw.1 z).le)]
  have hA₁ : 0 < A + 1 := by linarith
  have hC0 : 0 < 1 + 2 * (B * Real.sqrt (∫ z, w z) + (A + 1) * Real.sqrt (Co * 2 ^ (d + 1)) * CF) := by
    have : 0 ≤ B * Real.sqrt (∫ z, w z) + (A + 1) * Real.sqrt (Co * 2 ^ (d + 1)) * CF := by positivity
    linarith
  refine ⟨_, hC0, τ₀, hτ₀, fun κ K₀ δ N H M hreg hHτ hH1 t ht ξ hξ q => ?_⟩
  obtain ⟨hN2, -, -, -, -, hNM, hMH, -⟩ := id hreg
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hNM
  have hH : 0 < H := hM.trans_le hMH
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  have ht₀t : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htH : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hmemT : ∀ u ∈ Ioc (max (t - H) 0) t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨le_trans (le_max_right _ _) hu.1.le, hu.2.trans ht.2⟩
  have hcm : Measurable fun u : ℝ => (flowAt Zf u t q).1 :=
    (hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).fst.measurable
  have hIm : ∀ m : ℕ, Measurable (Function.uncurry fun (p : Phase d) (u : ℝ) =>
      (closedBall (flowAt Zf u t q).1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
        ((flowAt Zf u t p).1)) := fun m => measurable_hitInd hfc t hcm _
  have hocc' : ∀ m ∈ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * (∫⁻ u in Ioc (max (t - H) 0) t,
        (closedBall (flowAt Zf u t q).1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
          ((flowAt Zf u t p).1)) ^ 2 ≤
      ENNReal.ofReal (Co * min (H ^ 2 * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d)
        (H * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ (d + 1))) := fun m _ =>
    hocc t ht H hH hHτ _ hcm _ (by positivity)
  have hpt := fun (p : Phase d) (u : ℝ) (hu : u ∈ Ioc (max (t - H) 0) t) =>
    lsharp_orient_pt hA0 (hL κ K₀ δ N H M hreg n hn u (hmemT u hu) (flowAt Zf u t q) (flowAt Zf u t p))
      (hL κ K₀ δ N H M hreg n hn u (hmemT u hu) (flowAt Zf u t p) (flowAt Zf u t q))
  exact ⟨orient_bound (measurable_shearWeight hw t) hIw0 (hIw t) hH hH1 he ht₀t htH hB0 hA₁ hCo
      hCF.le (hsumF H hH _) hIm hocc' hξ fun p u hu => (hpt p u hu).1,
    orient_bound (measurable_shearWeight hw t) hIw0 (hIw t) hH hH1 he ht₀t htH hB0 hA₁ hCo
      hCF.le (hsumF H hH _) hIm hocc' hξ fun p u hu => (hpt p u hu).2⟩

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
