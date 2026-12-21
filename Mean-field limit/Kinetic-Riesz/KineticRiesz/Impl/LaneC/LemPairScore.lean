module

public import KineticRiesz.Impl.LaneC.LemPairBpWin

/-!
# lem:pair, row 8, second range: eq:Bp with `h/r` deleted for the score-only derivative

Consumer: the second-range `L^p` conjunct of `Row8Window`, hence `lem_pair`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- Only the score is differentiated (l.1317-1318): the derivative is bounded by
`∫ 1_{|Y|≤2r} 2 K_max C Σ_u²`. -/
theorem scoreDeriv_enorm_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ}
    {N : ℕ} {R u₀ t h r b : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh : 0 < h)
    (hh1 : h ≤ 1) (hb : 0 < b) {Kmax C : ℝ} (hKm0 : 0 ≤ Kmax) (hC : 0 ≤ C)
    (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kmax * (closedBall (0 : Pos d) (2 * r)).indicator 1 y)
    (hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a u z' / b) • velScore (f u) z' - ψ (a u z / b) • velScore (f u) z‖ ≤
        C * (a u z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (hint : ∀ ζ vv, IntervalIntegrable (fun u => (1 - (t - u) / h) *
      inner ℝ (Kr K χ r ((P ζ u).1.1 - (P ζ u).2.1))
        (ψ (a u (P (withVel ζ vv) u).1 / b) • velScore (f u) (P (withVel ζ vv) u).1))
      volume u₀ t)
    (ζ : Phase d × Phase d) :
    ‖pairBScoreDeriv K χ ψ f a r b h u₀ t P ζ‖ₑ ≤
      ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * r)).indicator 1
        ((P ζ u).1.1 - (P ζ u).2.1) * ENNReal.ofReal (2 * Kmax * C * (a u (P ζ u).1 + b)⁻¹ ^ 2) := by
  unfold pairBScoreDeriv
  refine fderiv_enorm_le_of_local ?_
  set x₀ : Pos d × Pos d := (ζ.1.2, ζ.2.2) with hx₀
  filter_upwards [ball_mem_nhds x₀ (half_pos hb)] with vv' hvv'
  rw [mem_ball, dist_eq_norm] at hvv'
  have hδb : 2 * ‖vv' - (ζ.1.2, ζ.2.2)‖ ≤ b := by linarith
  have hw : withVel ζ x₀ = ζ := rfl
  rw [hw, mul_comm]
  refine intervalIntegral_sub_enorm_le (F := fun vv u => (1 - (t - u) / h) *
      inner ℝ (Kr K χ r ((P ζ u).1.1 - (P ζ u).2.1))
        (ψ (a u (P (withVel ζ vv) u).1 / b) • velScore (f u) (P (withVel ζ vv) u).1))
    hut (fun vv => hint ζ vv) (x₀ := x₀) fun u hu => ?_
  simp only [hw]
  have hdisp := (pairPath_disp hP hF hKR hN hut hth hsmall hh1 ζ vv' hu).1
  set Y := (P ζ u).1.1 - (P ζ u).2.1 with hY
  by_cases hYE : Y ∈ closedBall (0 : Pos d) (2 * r)
  · rw [indicator_of_mem hYE, Pi.one_apply, one_mul, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_sub, ← inner_sub_right, norm_mul]
    have hwt : ‖1 - (t - u) / h‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      have h1 : 0 ≤ (t - u) / h := div_nonneg (by linarith [hu.2]) hh.le
      have h2 : (t - u) / h ≤ 1 := (div_le_one hh).2 (by linarith [hu.1])
      constructor <;> linarith
    have hk : ‖Kr K χ r Y‖ ≤ Kmax := by
      have := hKmax Y; rwa [indicator_of_mem hYE, Pi.one_apply, mul_one] at this
    have hS := hSl u hu (P ζ u).1 (P (withVel ζ vv') u).1 (hdisp.trans hδb)
    have hSg : 0 ≤ C * (a u (P ζ u).1 + b)⁻¹ ^ 2 := by positivity
    calc ‖1 - (t - u) / h‖ * ‖inner ℝ (Kr K χ r Y) (ψ (a u (P (withVel ζ vv') u).1 / b) •
          velScore (f u) (P (withVel ζ vv') u).1 - ψ (a u (P ζ u).1 / b) • velScore (f u)
          (P ζ u).1)‖
        ≤ 1 * (Kmax * (C * (a u (P ζ u).1 + b)⁻¹ ^ 2 * (2 * ‖vv' - (ζ.1.2, ζ.2.2)‖))) := by
          refine mul_le_mul hwt ?_ (norm_nonneg _) zero_le_one
          refine (norm_inner_le_norm _ _).trans (mul_le_mul hk (hS.trans ?_) (norm_nonneg _) hKm0)
          exact mul_le_mul_of_nonneg_left hdisp hSg
      _ = _ := by ring
  · have hk : Kr K χ r Y = 0 := by
      have := hKmax Y
      rw [indicator_of_notMem hYE, mul_zero] at this
      exact norm_le_zero_iff.1 this
    rw [hk]
    simp

/-- Second-range `L^p` bound (l.1317-1320): eq:Bp for the score-only derivative, `h/r` deleted. -/
theorem score_window (hd : 1 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ}
    {N : ℕ} {R u₀ t h r b s α : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh : 0 < h)
    (hh1 : h ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hrh : r < h)
    (hχ : IsRadialCutoff χ) {Kc0 C : ℝ}
    (hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0)
    (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kc0 * r ^ (-(1 + s)))
    (hKc0 : 0 ≤ Kc0) (hC : 0 ≤ C) (hb : 0 < b)
    (ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a u z' / b) • velScore (f u) z' - ψ (a u z / b) • velScore (f u) z‖ ≤
        C * (a u z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (hint : ∀ ζ vv, IntervalIntegrable (fun u => (1 - (t - u) / h) *
      inner ℝ (Kr K χ r ((P ζ u).1.1 - (P ζ u).2.1))
        (ψ (a u (P (withVel ζ vv) u).1 / b) • velScore (f u) (P (withVel ζ vv) u).1))
      volume u₀ t)
    {k : ℝ} (hk : 0 ≤ k) (hat : Continuous (a t))
    (hcomp : ∀ ζ, ∀ u ∈ Icc u₀ t, (a u (P ζ u).1 + b)⁻¹ ≤ k * (a t ζ.1 + b)⁻¹)
    {wt g : Phase d → ℝ} {m : Pos d → ℝ} {Me M1 Pd Cw : ℝ}
    (hwt : Measurable wt) (hg : Measurable g) (hm : Measurable m) (hmi : Integrable m)
    (hmM : ∀ v, 0 ≤ m v ∧ m v ≤ Me) (hmI : ∫ v, m v ≤ M1)
    (henv : ∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v)
    (hdrift : ∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd)
    (hCw : 0 ≤ Cw) (hgw : ∀ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (Cw * wt z))
    (hMe : 0 ≤ Me) (hM1 : 0 ≤ M1) (hsα : 1 + s ≤ α)
    {p : ℝ} (hp : 1 < p) (hpd : p < d) {Cm2 : ℝ} (hC2 : 0 ≤ Cm2)
    (hm2 : ∫⁻ z, ENNReal.ofReal ((a t z + b)⁻¹ ^ (2 * p))
      ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
        ENNReal.ofReal (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0))))
    (hDm : AEStronglyMeasurable (fun zz => ‖pairBScoreDeriv K χ ψ f a r b h u₀ t P zz‖)
      ((volume.withDensity fun z => ENNReal.ofReal (g z)).prod
        (volume.withDensity fun z => ENNReal.ofReal (g z)))) :
    eLpNorm (fun zz => ‖pairBScoreDeriv K χ ψ f a r b h u₀ t P zz‖) (ENNReal.ofReal p)
      ((volume.withDensity fun z => ENNReal.ofReal (g z)).prod
        (volume.withDensity fun z => ENNReal.ofReal (g z))) ≤
    ENNReal.ofReal ((18 ^ (p - 1) * Cw * occQ d (lpA d hd) (p - 1) Me M1 * (3 / 2) ^ d * Cm2) ^
        (1 / p) * (2 * Kc0 * C * k ^ 2) *
      (r ^ (((d : ℝ) - 1) / p + 1 - α) * h ^ (1 / p) * b ^ (-(max (2 - 5 / (2 * p)) 0)))) := by
  set μ := volume.withDensity fun z => ENNReal.ofReal (g z) with hμ
  have hp0 : 0 < p := by linarith
  set σ : Phase d → ℝ := fun z => (a t z + b)⁻¹ with hσdef
  have hat0 : ∀ z, 0 ≤ a t z := ha0 t ⟨hut, le_rfl⟩
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => inv_nonneg.2 (by linarith [hat0 z])
  have hσm : Measurable σ := ((hat.add continuous_const).inv₀ fun z =>
    (show (0 : ℝ) < a t z + b by linarith [hat0 z]).ne').measurable
  have hrs0 : 0 ≤ r ^ (-(1 + s)) := by positivity
  set Km := Kc0 * r ^ (-(1 + s)) with hKm
  have hKm0 : 0 ≤ Km := by positivity
  have hKind : ∀ y, ‖Kr K χ r y‖ ≤ Km * (closedBall (0 : Pos d) (2 * r)).indicator 1 y := by
    intro y
    by_cases hy : y ∈ closedBall (0 : Pos d) (2 * r)
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]; exact hKmax y
    · rw [indicator_of_notMem hy, mul_zero, hKr0 y (by simpa using hy), norm_zero]
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = 2 * Km * C * k ^ 2 := ⟨_, rfl⟩
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  set S₂ : Phase d → ℝ := fun z => a₂ * σ z ^ 2 with hS₂
  have hpt : ∀ ζ, ‖pairBScoreDeriv K χ ψ f a r b h u₀ t P ζ‖ₑ ≤
      ENNReal.ofReal 0 * (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * (3 * r / 2))).indicator 1
        ((P ζ u).1.1 - (P ζ u).2.1)) +
      ENNReal.ofReal (S₂ ζ.1) * (∫⁻ u in Icc u₀ t,
        (closedBall (0 : Pos d) (2 * (3 * r / 2))).indicator 1 ((P ζ u).1.1 - (P ζ u).2.1)) +
      ENNReal.ofReal 0 * (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * (3 * r / 2))).indicator 1
        ((P ζ u).1.1 - (P ζ u).2.1) * ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹) := by
    intro ζ
    rw [ENNReal.ofReal_zero, zero_mul, zero_mul, zero_add, add_zero,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (scoreDeriv_enorm_le hP hF hKR hN hut hth hsmall hh hh1 hb hKm0 hC hKind hSl hint
      ζ).trans (setLIntegral_mono' measurableSet_Icc fun u hu => ?_)
    have hball : closedBall (0 : Pos d) (2 * r) ⊆ closedBall 0 (2 * (3 * r / 2)) :=
      closedBall_subset_closedBall (by linarith)
    rw [mul_comm (ENNReal.ofReal (S₂ ζ.1))]
    refine mul_le_mul' (indicator_le_indicator_of_subset hball (fun _ => zero_le_one) _)
      (ENNReal.ofReal_le_ofReal ?_)
    have hc := hcomp ζ u hu
    have hi0 : 0 ≤ (a u (P ζ u).1 + b)⁻¹ := inv_nonneg.2 (by linarith [ha0 u hu (P ζ u).1])
    have hsq : (a u (P ζ u).1 + b)⁻¹ ^ 2 ≤ (k * σ ζ.1) ^ 2 := pow_le_pow_left₀ hi0 hc 2
    simp only [hS₂, ha₂]
    calc 2 * Km * C * (a u (P ζ u).1 + b)⁻¹ ^ 2 ≤ 2 * Km * C * (k * σ ζ.1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have hz : ∫⁻ z, ENNReal.ofReal ((fun _ : Phase d => (0 : ℝ)) z) ^ p ∂μ ≤ ENNReal.ofReal 0 := by
    simp [ENNReal.zero_rpow_of_pos hp0]
  have hm2' : ∫⁻ z, ENNReal.ofReal ((σ z ^ 2) ^ p) ∂μ ≤
      ENNReal.ofReal (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0))) := by
    refine le_of_eq_of_le (lintegral_congr fun z => ?_) hm2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ0 z)]; norm_num; rfl
  have mom2 : ∫⁻ z, ENNReal.ofReal (S₂ z) ^ p ∂μ ≤
      ENNReal.ofReal (a₂ ^ p * (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0)))) :=
    moment_scale ha₂0 (fun z => sq_nonneg (σ z)) hp0.le hm2'
  have hS2m : Measurable S₂ := measurable_const.mul (hσm.pow_const 2)
  have h3 := (lp_three (d := d) hd).choose_spec hχ hP hF hKR hN hh hut hth hsmall
    (ρ := 3 * r / 2) (by positivity) hwt hg hm hmi hmM hmI henv hdrift hCw hgw hMe hM1
    measurable_const hS2m measurable_const hp.le hpd le_rfl (by positivity) le_rfl hz mom2 hz
    (D := fun zz => ‖pairBScoreDeriv K χ ψ f a r b h u₀ t P zz‖ₑ) hpt
  have hQ₁' := occQ_nonneg (d := d) (lp_three (d := d) hd).choose (b' := p - 1) hMe hM1
  have hpne : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hip : (1 / p) ≠ 0 := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hDm,
    ENNReal.toReal_ofReal hp0.le]
  simp only [enorm_norm]
  refine h3.trans ?_
  simp only [mul_zero, Real.zero_rpow hip, ENNReal.ofReal_zero, zero_add, add_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht2 := bp_real_t2 (d := d) (α := α) (A₂ := 2 * Kc0 * C * k ^ 2) hp hr hr1 hrh hb hsα hCw
    hQ₁' hC2 (by positivity) ha₂0 (le_of_eq (by rw [ha₂, hKm]; ring))
  exact ht2

end KineticRiesz.Impl.LaneC.LemPairAux
