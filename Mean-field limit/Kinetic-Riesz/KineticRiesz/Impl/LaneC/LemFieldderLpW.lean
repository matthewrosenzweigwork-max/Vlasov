module

public import KineticRiesz.Impl.LaneC.LemFieldderRepeat
public import KineticRiesz.Impl.LaneC.LemFieldderLpGen

/-!
# lem:fieldder, node eq:fieldlp (l.2287-2304): the fixed-time bound

"In time-`w` coordinates the two sums in eq:g have `L^{p₀}`-norms bounded respectively by
`C H ∑ L^{d/p₀-α-1} ≤ CH` and `C ∑ L^{d/p₀-α} δ_L^{d/p₀-1} ≤ CH`" (l.2290-2303).
Here: for `0 ≤ σ ≤ H`, `‖g'_σ(b, ·)‖_{L^p(ω_u²)} ≤ C H` (`gPrime_Lp_le`), with `C` uniform in
`N, δ, H, M, r₀, σ, u, b`. The band term uses `N^{-1+δ} H^{-α} ≤ 1` (l.2302-2303) and
`δ_L ≤ 1` for `L ≥ M` (`band_scale_le`); the matrix-derivative term `H L^{-α}` of `g'` is
`≤ H L^{-α-1}` ("the matrix derivative is bounded by the same majorant", l.2303).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

theorem pow_rpow_one_div {x : ℝ} (p : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ n) ^ (1 / p) = x ^ ((n : ℝ) / p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

theorem scaleA_eq {A H L α p : ℝ} (hA : 0 ≤ A) (hL : 0 < L) :
    2 * H * L ^ (-α - 1) * (A * (3 * L) ^ d) ^ (1 / p) =
      2 * (A * 3 ^ d) ^ (1 / p) * (H * L ^ ((d : ℝ) / p - α - 1)) := by
  have e : A * (3 * L) ^ d = (A * 3 ^ d) * L ^ d := by rw [mul_pow]; ring
  rw [e, Real.mul_rpow (by positivity) (by positivity), pow_rpow_one_div p hL.le]
  have e1 : L ^ (-α - 1) * L ^ ((d : ℝ) / p) = L ^ ((d : ℝ) / p - α - 1) := by
    rw [← Real.rpow_add hL]; ring_nf
  rw [← e1]; ring

theorem scaleB_eq {A L δL α p : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hδ : 0 < δL) :
    L ^ (-α) * δL⁻¹ * (A * (3 * L) ^ d * (3 * δL) ^ d) ^ (1 / p) =
      (A * 9 ^ d) ^ (1 / p) * (L ^ ((d : ℝ) / p - α) * δL ^ ((d : ℝ) / p - 1)) := by
  have e : A * (3 * L) ^ d * (3 * δL) ^ d = (A * 9 ^ d) * L ^ d * δL ^ d := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow, mul_pow, mul_pow]; ring
  rw [e, Real.mul_rpow (x := A * 9 ^ d * L ^ d) (y := δL ^ d) (by positivity) (by positivity),
    Real.mul_rpow (x := A * 9 ^ d) (y := L ^ d) (by positivity) (by positivity),
    pow_rpow_one_div p hL.le, pow_rpow_one_div p hδ.le]
  have e1 : L ^ (-α) * L ^ ((d : ℝ) / p) = L ^ ((d : ℝ) / p - α) := by
    rw [← Real.rpow_add hL]; ring_nf
  have e2 : δL⁻¹ * δL ^ ((d : ℝ) / p) = δL ^ ((d : ℝ) / p - 1) := by
    rw [Real.rpow_sub hδ, Real.rpow_one]; ring
  rw [← e1, ← e2]; ring

theorem deltaL_pos {N δ H α L : ℝ} (hN : 0 < N) (hH : 0 < H) (hL : 0 < L) :
    0 < deltaL N δ H α L := by
  unfold deltaL
  have := Real.rpow_pos_of_pos hN (-1 + δ); have := Real.rpow_pos_of_pos hL (-α)
  positivity

/-- One dyadic term of `g'_σ`, split into the position part and the band part. -/
theorem gPrime_term_le {N δ H α σ L : ℝ} (hH : 0 ≤ H) (hσ : 0 ≤ σ) (hσH : σ ≤ H) (hL : 0 < L)
    (hL1 : L ≤ 1) (y p : Pos d) :
    posMaj L y * ((σ * L ^ (-α - 1) + H * L ^ (-α)) * fastMaj (deltaL N δ H α L) p +
        L ^ (-α) * (deltaL N δ H α L)⁻¹ * bandMaj (deltaL N δ H α L) p) ≤
      2 * H * L ^ (-α - 1) * posMaj L y +
        L ^ (-α) * (deltaL N δ H α L)⁻¹ * (posMaj L y * bandMaj (deltaL N δ H α L) p) := by
  have hP0 := posMaj_nonneg L y
  have hF1 := fastMaj_le_one (deltaL N δ H α L) p
  have hLa : L ^ (-α) ≤ L ^ (-α - 1) := Real.rpow_le_rpow_of_exponent_ge hL hL1 (by linarith)
  have hLa0 : 0 ≤ L ^ (-α) := Real.rpow_nonneg hL.le _
  have hLb0 : 0 ≤ L ^ (-α - 1) := Real.rpow_nonneg hL.le _
  have hc : σ * L ^ (-α - 1) + H * L ^ (-α) ≤ 2 * H * L ^ (-α - 1) := by
    have h1 : σ * L ^ (-α - 1) ≤ H * L ^ (-α - 1) := mul_le_mul_of_nonneg_right hσH hLb0
    have h2 : H * L ^ (-α) ≤ H * L ^ (-α - 1) := mul_le_mul_of_nonneg_left hLa hH
    linarith
  have hc0 : 0 ≤ σ * L ^ (-α - 1) + H * L ^ (-α) := by positivity
  have h3 : (σ * L ^ (-α - 1) + H * L ^ (-α)) * fastMaj (deltaL N δ H α L) p ≤
      2 * H * L ^ (-α - 1) := (mul_le_of_le_one_right hc0 hF1).trans hc
  calc posMaj L y * ((σ * L ^ (-α - 1) + H * L ^ (-α)) * fastMaj (deltaL N δ H α L) p +
        L ^ (-α) * (deltaL N δ H α L)⁻¹ * bandMaj (deltaL N δ H α L) p)
      = posMaj L y * ((σ * L ^ (-α - 1) + H * L ^ (-α)) * fastMaj (deltaL N δ H α L) p) +
          L ^ (-α) * (deltaL N δ H α L)⁻¹ * (posMaj L y * bandMaj (deltaL N δ H α L) p) := by
        ring
    _ ≤ _ := add_le_add_left ((mul_le_mul_of_nonneg_left h3 hP0).trans_eq (mul_comm _ _)) _

/-- The position-part summand. -/
@[expose] noncomputable def fA (H α : ℝ) (m : ℕ) (z z' : Phase d) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
    posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1))

/-- The velocity-band summand. -/
@[expose] noncomputable def fB (N δ H α : ℝ) (m : ℕ) (z z' : Phase d) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
    (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
      bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)))

theorem ofReal_gPrime_le {N δ H α M r₀ σ : ℝ} (hN : 0 < N) (hH : 0 < H) (hσ : 0 ≤ σ)
    (hσH : σ ≤ H) (hr₀ : r₀ ≤ 1) {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M)
    (z z' : Phase d) :
    ENNReal.ofReal (gPrime N δ H α M r₀ σ z z') ≤ ENNReal.ofReal H + ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      (fA H α m z z' + fB N δ H α m z z') := by
  rw [gPrime_eq_sum N δ H α r₀ σ hn]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
    gPrime_term_nonneg hN hH.le hσ (by positivity) _ _ (deltaL_pos hN hH (by positivity))]
  refine Finset.sum_le_sum fun m hm => ?_
  have hL1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := ((Finset.mem_filter.1 hm).2.2).trans hr₀
  refine (ENNReal.ofReal_le_ofReal (gPrime_term_le hH.le hσ hσH (by positivity) hL1 _ _)).trans ?_
  exact ENNReal.ofReal_add_le

/-- Total mass of `ω_u²`. -/
theorem shearWeight_mass_le {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ Wm : ℝ, 0 ≤ Wm ∧ ∀ u : ℝ, ∫⁻ y : Phase d, ENNReal.ofReal (shearWeight w u y) ≤
      ENNReal.ofReal Wm := by
  have hI : Integrable w := by
    refine hw.2.2.2.mono hw.2.1.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h0 := hw.1 z
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos (by positivity)]
    nlinarith [sq_nonneg ‖z.2‖]
  refine ⟨∫ z, w z, integral_nonneg fun z => (hw.1 z).le, fun u => ?_⟩
  rw [lintegral_shearWeight_eq hw u, ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun z => (hw.1 z).le)]

/-- `L^p(ω_u²)` norm of a `[0,1]`-valued integrand, converted from the `withDensity` form. -/
theorem lintegral_withDensity_ofReal {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (u : ℝ)
    {F : Phase d → ℝ} (hF : Measurable F) :
    ∫⁻ y, ENNReal.ofReal (F y) ∂(volume.withDensity fun y => ENNReal.ofReal (shearWeight w u y)) =
      ∫⁻ y, ENNReal.ofReal (F y) * ENNReal.ofReal (shearWeight w u y) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_shearWeight hw u)
    hF.ennreal_ofReal]
  exact lintegral_congr fun y => by simp only [Pi.mul_apply]; exact mul_comm _ _

theorem fA_Lp_le (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (H α u p : ℝ) (m : ℕ) (b : Phase d), 0 ≤ H → 1 ≤ p →
      (∫⁻ y, fA H α m b y ^ p ∂(volume.withDensity fun y =>
          ENNReal.ofReal (shearWeight w u y))) ^ (1 / p) ≤
        ENNReal.ofReal (2 * (A * 3 ^ d) ^ (1 / p) *
          (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) / p - α - 1))) := by
  obtain ⟨A, hA, hb⟩ := lintegral_posMaj_le hd hw
  refine ⟨A, hA, fun H α u p m b hH hp => ?_⟩
  set L : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hLdef
  have hL : 0 < L := by positivity
  have hFm : Measurable fun y : Phase d => posMaj L (b.1 - y.1) :=
    (continuous_posMaj L).measurable.comp (by fun_prop)
  have hint : ∫⁻ y, ENNReal.ofReal (posMaj L (b.1 - y.1)) ∂(volume.withDensity fun y =>
      ENNReal.ofReal (shearWeight w u y)) ≤ ENNReal.ofReal (A * (3 * L) ^ d) := by
    rw [lintegral_withDensity_ofReal hw u hFm]
    have := hb u 1 L b.1 zero_le_one hL
    simpa only [one_mul] using this
  have h := lintegral_ofReal_mul_rpow_le (μ := volume.withDensity fun y =>
      ENNReal.ofReal (shearWeight w u y)) (F := fun y => posMaj L (b.1 - y.1))
    (fun y => posMaj_nonneg _ _) (fun y => posMaj_le_one _ _)
    (c := 2 * H * L ^ (-α - 1)) (by positivity) (by positivity) hp hint
  rw [scaleA_eq hA hL] at h
  exact h

theorem fB_Lp_le {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N δ H α u p : ℝ) (m : ℕ) (b : Phase d), 0 < N → 0 < H → 1 ≤ p →
      (∫⁻ y, fB N δ H α m b y ^ p ∂(volume.withDensity fun y =>
          ENNReal.ofReal (shearWeight w u y))) ^ (1 / p) ≤
        ENNReal.ofReal ((A * 9 ^ d) ^ (1 / p) *
          (((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) / p - α) *
            deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) / p - 1))) := by
  obtain ⟨A, hA, hb⟩ := lintegral_posBand_le hw
  refine ⟨A, hA, fun N δ H α u p m b hN hH hp => ?_⟩
  set L : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hLdef
  have hL : 0 < L := by positivity
  set δL := deltaL N δ H α L with hδLdef
  have hδ : 0 < δL := deltaL_pos hN hH hL
  have hFm : Measurable fun y : Phase d => posMaj L (b.1 - y.1) * bandMaj δL (b.2 - y.2) :=
    ((continuous_posMaj L).measurable.comp (by fun_prop)).mul
      ((continuous_bandMaj δL).measurable.comp (by fun_prop))
  have hint : ∫⁻ y, ENNReal.ofReal (posMaj L (b.1 - y.1) * bandMaj δL (b.2 - y.2))
      ∂(volume.withDensity fun y => ENNReal.ofReal (shearWeight w u y)) ≤
        ENNReal.ofReal (A * (3 * L) ^ d * (3 * δL) ^ d) := by
    rw [lintegral_withDensity_ofReal hw u hFm]
    have := hb u 1 L δL b.1 b.2 zero_le_one hL hδ
    simpa only [one_mul] using this
  have h := lintegral_ofReal_mul_rpow_le (μ := volume.withDensity fun y =>
      ENNReal.ofReal (shearWeight w u y))
    (F := fun y => posMaj L (b.1 - y.1) * bandMaj δL (b.2 - y.2))
    (fun y => mul_nonneg (posMaj_nonneg _ _) (bandMaj_nonneg _ _))
    (fun y => (mul_le_mul (posMaj_le_one _ _) (bandMaj_le_one _ _) (bandMaj_nonneg _ _)
      zero_le_one).trans_eq (one_mul 1))
    (c := L ^ (-α) * δL⁻¹) (by positivity) (by positivity) hp hint
  rw [scaleB_eq hA hL hδ] at h
  exact h

/-- The final dyadic summation (l.2292-2301). -/
theorem fieldlp_sum_le {H Wm c₁ c₂ q : ℝ} (hH : 0 ≤ H) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hq : 0 < q) (p : ℝ) (S : Finset ℕ) :
    H * Wm ^ (1 / p) + ∑ m ∈ S, (c₁ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q) +
        c₂ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q)) ≤
      (Wm ^ (1 / p) + (c₁ + c₂) * (1 / (1 - (2 : ℝ) ^ (-q)))) * H := by
  have hs := dyadic_sum_pos hq S
  have e : ∑ m ∈ S, (c₁ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q) +
      c₂ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q)) =
      (c₁ + c₂) * H * ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  have h1 : (c₁ + c₂) * H * ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q ≤
      (c₁ + c₂) * H * (1 / (1 - (2 : ℝ) ^ (-q))) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

end KineticRiesz.Impl.LaneC.LemFieldderAux
