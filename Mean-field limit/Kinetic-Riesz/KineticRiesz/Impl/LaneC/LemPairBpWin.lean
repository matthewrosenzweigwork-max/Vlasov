module

public import KineticRiesz.Impl.LaneC.LemPairLp
public import KineticRiesz.Impl.LaneC.LemPairBpReal

/-!
# lem:pair, row 8: eq:Bp on one window (l.1424-1440)

Consumer: the eq:Bp conjunct of `Row8Window` (`row8`), hence `lem_pair`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- The occint constant of `lp_three`. -/
@[expose] noncomputable def lpA (d : ℕ) (hd : 1 ≤ d) : ℝ≥0 := (lp_three (d := d) hd).choose

theorem moment_scale {μ : Measure (Phase d)} {c : ℝ} (hc : 0 ≤ c) {T : Phase d → ℝ}
    (hT : ∀ z, 0 ≤ T z) {p : ℝ} (hp : 0 ≤ p) {M : ℝ}
    (hM : ∫⁻ z, ENNReal.ofReal (T z ^ p) ∂μ ≤ ENNReal.ofReal M) :
    ∫⁻ z, ENNReal.ofReal (c * T z) ^ p ∂μ ≤ ENNReal.ofReal (c ^ p * M) := by
  calc ∫⁻ z, ENNReal.ofReal (c * T z) ^ p ∂μ
      = ∫⁻ z, ENNReal.ofReal (c ^ p) * ENNReal.ofReal (T z ^ p) ∂μ := lintegral_congr fun z => by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc (hT z)) hp, Real.mul_rpow hc (hT z),
          ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (c ^ p) * ∫⁻ z, ENNReal.ofReal (T z ^ p) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (c ^ p) * ENNReal.ofReal M := by gcongr
    _ = ENNReal.ofReal (c ^ p * M) := (ENNReal.ofReal_mul (by positivity)).symm

theorem bp_finish {X : ℝ≥0∞} {p r h b s α Cw Q₁ Q₂ Cm1 Cm2 M Kc0 Lc0 CS C La k a₁ a₂ a₃ : ℝ}
    (hp : 1 < p) (hr : 0 < r) (hr1 : r ≤ 1) (hrh : r < h) (hb : 0 < b) (hs0 : 0 ≤ s)
    (hsα : 1 + s ≤ α) (hCw : 0 ≤ Cw) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hC1 : 0 ≤ Cm1)
    (hC2 : 0 ≤ Cm2) (hM0 : 0 ≤ M) (hKc0 : 0 ≤ Kc0) (hLc0 : 0 ≤ Lc0) (hCS : 0 ≤ CS) (hC : 0 ≤ C)
    (hLa0 : 0 ≤ La) (hk : 0 ≤ k)
    (ha₁ : a₁ = 4 * (CS + C) * (Lc0 * r ^ (-(2 + s))) * h * k)
    (ha₂ : a₂ = (2 * C * (Kc0 * r ^ (-(1 + s))) +
      2 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * La) * k ^ 2)
    (ha₃ : a₃ = 4 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * k + 2)
    (hX : X ≤ ENNReal.ofReal (((12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) *
        (a₁ ^ p * Cm1)) ^ (1 / p)) +
      ENNReal.ofReal (((12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) *
        (a₂ ^ p * (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0))))) ^ (1 / p)) +
      ENNReal.ofReal ((h ^ (p - 1) * Cw * h * (Q₂ * (3 * r / 2) ^ d) * (a₃ ^ p * Cm1)) ^
        (1 / p))) :
    X ≤ ENNReal.ofReal (((18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm1) ^ (1 / p) *
        (4 * (CS + C) * Lc0 * k) +
      (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm2) ^ (1 / p) *
        ((2 * C * Kc0 + 2 * max (4 * M) 2 * CS * Kc0 * La) * k ^ 2) +
      (Cw * Q₂ * (3 / 2) ^ d * Cm1) ^ (1 / p) * (4 * max (4 * M) 2 * CS * Kc0 * k + 2)) *
      r ^ (((d : ℝ) - 1) / p + 1 - α) * h ^ (1 / p) *
      (h / r + b ^ (-(max (2 - 5 / (2 * p)) 0)))) := by
  have hh : 0 < h := hr.trans hrh
  have hrs1 : 1 ≤ r ^ (-(1 + s)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
  have hmx : 0 ≤ max (4 * M) 2 := le_max_of_le_right (by norm_num)
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  have ha₃0 : 0 ≤ a₃ := by rw [ha₃]; positivity
  refine hX.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine bp_real hp hr hr1 hrh hb hsα hCw hQ₁ hQ₂ hC1 hC2 (by positivity) (by positivity)
    (by positivity) ha₁0 ha₂0 ha₃0 (le_of_eq (by rw [ha₁]; ring)) (le_of_eq (by rw [ha₂]; ring)) ?_
  rw [ha₃]
  have : 0 ≤ 4 * max (4 * M) 2 * CS * Kc0 * k := by positivity
  nlinarith

/-- eq:Bp on one window, from the window data (kernel scale `r^{-(1+s)}`, kernel Lipschitz scale
`r^{-(2+s)}`, score bounds, comparability `Σ_u ≤ k σ_t`, weights and the moments
`∫ σ^p ≤ C`, `∫ σ^{2p} ≤ C b^{-(2p-5/2)_+}`). -/
theorem bp_window (hd : 1 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ}
    {N : ℕ} {R u₀ t h r b lam s α : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d} {cutoff : Bool}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh : 0 < h)
    (hh1 : h ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hrh : r < h)
    (hχ : IsRadialCutoff χ) {M Kc0 Lc0 CS C La : ℝ}
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0)
    (hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0)
    (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kc0 * r ^ (-(1 + s)))
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lc0 * r ^ (-(2 + s)) * ‖y' - y‖)
    (hKc0 : 0 ≤ Kc0) (hLc0 : 0 ≤ Lc0)
    (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La) (hb : 0 < b) (hb1 : b ≤ 1) (hlam : 0 < lam)
    (ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (haL : ∀ u ∈ Icc u₀ t, ∀ z z', |a u z' - a u z| ≤ La * ‖z' - z‖)
    (hS : ∀ u ∈ Icc u₀ t, ∀ z, ‖ψ (a u z / b) • velScore (f u) z‖ ≤ CS * (a u z + b)⁻¹)
    (hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a u z' / b) • velScore (f u) z' - ψ (a u z / b) • velScore (f u) z‖ ≤
        C * (a u z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (hint : ∀ ζ, IntervalIntegrable (fun u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P ζ u).1 (P ζ u).2) volume u₀ t)
    {k : ℝ} (hk : 0 ≤ k) (hat : Continuous (a t)) (ha1t : ∀ z, a t z ≤ 1)
    (hcomp : ∀ ζ, ∀ u ∈ Icc u₀ t, (a u (P ζ u).1 + b)⁻¹ ≤ k * (a t ζ.1 + b)⁻¹)
    {wt g : Phase d → ℝ} {m : Pos d → ℝ} {Me M1 Pd Cw : ℝ}
    (hwt : Measurable wt) (hg : Measurable g) (hm : Measurable m) (hmi : Integrable m)
    (hmM : ∀ v, 0 ≤ m v ∧ m v ≤ Me) (hmI : ∫ v, m v ≤ M1)
    (henv : ∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v)
    (hdrift : ∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd)
    (hCw : 0 ≤ Cw) (hgw : ∀ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (Cw * wt z))
    (hMe : 0 ≤ Me) (hM1 : 0 ≤ M1) (hs0 : 0 ≤ s) (hsα : 1 + s ≤ α)
    {p : ℝ} (hp : 1 < p) (hpd : p < d) {Cm1 Cm2 : ℝ} (hC1 : 0 ≤ Cm1) (hC2 : 0 ≤ Cm2)
    (hm1 : ∫⁻ z, ENNReal.ofReal ((a t z + b)⁻¹ ^ p)
      ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤ ENNReal.ofReal Cm1)
    (hm2 : ∫⁻ z, ENNReal.ofReal ((a t z + b)⁻¹ ^ (2 * p))
      ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
        ENNReal.ofReal (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0))))
    (hDm : AEStronglyMeasurable (fun zz => ‖pairBVelDeriv K χ ψ f a r b lam h u₀ t cutoff P zz‖)
      ((volume.withDensity fun z => ENNReal.ofReal (g z)).prod
        (volume.withDensity fun z => ENNReal.ofReal (g z)))) :
    eLpNorm (fun zz => ‖pairBVelDeriv K χ ψ f a r b lam h u₀ t cutoff P zz‖) (ENNReal.ofReal p)
      ((volume.withDensity fun z => ENNReal.ofReal (g z)).prod
        (volume.withDensity fun z => ENNReal.ofReal (g z))) ≤
    ENNReal.ofReal (((18 ^ (p - 1) * Cw * occQ d (lpA d hd) (p - 1) Me M1 * (3 / 2) ^ d * Cm1) ^
        (1 / p) * (4 * (CS + C) * Lc0 * k) +
      (18 ^ (p - 1) * Cw * occQ d (lpA d hd) (p - 1) Me M1 * (3 / 2) ^ d * Cm2) ^ (1 / p) *
        ((2 * C * Kc0 + 2 * max (4 * M) 2 * CS * Kc0 * La) * k ^ 2) +
      (Cw * occQ d (lpA d hd) p Me M1 * (3 / 2) ^ d * Cm1) ^ (1 / p) *
        (4 * max (4 * M) 2 * CS * Kc0 * k + 2)) *
      r ^ (((d : ℝ) - 1) / p + 1 - α) * h ^ (1 / p) *
      (h / r + b ^ (-(max (2 - 5 / (2 * p)) 0)))) := by
  set A := lpA d hd with hAdef
  set μ := volume.withDensity fun z => ENNReal.ofReal (g z) with hμ
  have hp0 : 0 < p := by linarith
  set σ : Phase d → ℝ := fun z => (a t z + b)⁻¹ with hσdef
  have hat0 : ∀ z, 0 ≤ a t z := ha0 t ⟨hut, le_rfl⟩
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => inv_nonneg.2 (by linarith [hat0 z])
  have hσ1 : ∀ z, 1 ≤ 2 * σ z := by
    intro z
    have h1 : a t z + b ≤ 2 := by linarith [ha1t z]
    have hpos : 0 < a t z + b := by linarith [hat0 z]
    simp only [hσdef]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
  have hσm : Measurable σ := ((hat.add continuous_const).inv₀ fun z =>
    (show (0 : ℝ) < a t z + b by linarith [hat0 z]).ne').measurable
  have hrs1 : 1 ≤ r ^ (-(1 + s)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
  have hKr0' : 0 ≤ r ^ (-(1 + s)) := by positivity
  have hLr0' : 0 ≤ r ^ (-(2 + s)) := by positivity
  have hmx : 0 ≤ max (4 * M) 2 := le_max_of_le_right (by norm_num)
  have hpt := fun ζ => bp_pointwise (σ := σ) (Kmax := Kc0 * r ^ (-(1 + s)))
    (Lr := Lc0 * r ^ (-(2 + s))) (cutoff := cutoff) hP hF hKR hN hut hth hsmall hh hh1 hr hχ
    hM0 hdχ hMχ h2χ hKr0 hKmax hLr (by positivity) hCS hC hLa0 hb hlam ha0 haL hS hSl hint hk
    hσ1 hcomp ζ
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = 4 * (CS + C) * (Lc0 * r ^ (-(2 + s))) * h * k := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (2 * C * (Kc0 * r ^ (-(1 + s))) +
    2 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * La) * k ^ 2 := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : ℝ, a₃ = 4 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * k + 2 :=
    ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  have ha₃0 : 0 ≤ a₃ := by rw [ha₃]; positivity
  have mom1 : ∫⁻ z, ENNReal.ofReal (4 * (CS + C) * (Lc0 * r ^ (-(2 + s))) * h * (k * σ z)) ^ p ∂μ ≤
      ENNReal.ofReal (a₁ ^ p * Cm1) := by
    refine le_of_eq_of_le (lintegral_congr fun z => ?_) (moment_scale ha₁0 hσ0 hp0.le hm1)
    rw [ha₁]; congr 2; ring
  have hm2' : ∫⁻ z, ENNReal.ofReal ((σ z ^ 2) ^ p) ∂μ ≤
      ENNReal.ofReal (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0))) := by
    refine le_of_eq_of_le (lintegral_congr fun z => ?_) hm2
    rw [Real.rpow_mul (hσ0 z), Real.rpow_two]
  have mom2 : ∫⁻ z, ENNReal.ofReal ((2 * C * (Kc0 * r ^ (-(1 + s))) +
      2 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * La) * (k * σ z) ^ 2) ^ p ∂μ ≤
      ENNReal.ofReal (a₂ ^ p * (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0)))) := by
    refine le_of_eq_of_le (lintegral_congr fun z => ?_)
      (moment_scale ha₂0 (fun z => sq_nonneg (σ z)) hp0.le hm2')
    rw [ha₂]; congr 2; ring
  have mom3 : ∫⁻ z, ENNReal.ofReal ((4 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * k + 2) *
      σ z) ^ p ∂μ ≤ ENNReal.ofReal (a₃ ^ p * Cm1) := by
    rw [← ha₃]; exact moment_scale ha₃0 hσ0 hp0.le hm1
  have hS1m : Measurable fun z => 4 * (CS + C) * (Lc0 * r ^ (-(2 + s))) * h * (k * σ z) :=
    measurable_const.mul (measurable_const.mul hσm)
  have hS2m : Measurable fun z => (2 * C * (Kc0 * r ^ (-(1 + s))) +
      2 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * La) * (k * σ z) ^ 2 :=
    measurable_const.mul ((measurable_const.mul hσm).pow_const 2)
  have hS3m : Measurable fun z => (4 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * k + 2) *
      σ z := measurable_const.mul hσm
  have h3 := (lp_three (d := d) hd).choose_spec hχ hP hF hKR hN hh hut hth hsmall (ρ := 3 * r / 2) (by positivity) hwt hg hm
    hmi hmM hmI henv hdrift hCw hgw hMe hM1 hS1m hS2m hS3m hp.le hpd
    (by positivity) (by positivity) (by positivity) mom1 mom2 mom3
    (D := fun zz => ‖pairBVelDeriv K χ ψ f a r b lam h u₀ t cutoff P zz‖ₑ) hpt
  have hQ₁' := occQ_nonneg (d := d) (lp_three (d := d) hd).choose (b' := p - 1) hMe hM1
  have hQ₂' := occQ_nonneg (d := d) (lp_three (d := d) hd).choose (b' := p) hMe hM1
  have hpne : ENNReal.ofReal p ≠ 0 := by simp; linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hDm,
    ENNReal.toReal_ofReal hp0.le]
  simp only [enorm_norm]
  exact bp_finish hp hr hr1 hrh hb hs0 hsα hCw hQ₁' hQ₂' hC1 hC2 hM0 hKc0 hLc0 hCS hC hLa0 hk
    ha₁ ha₂ ha₃ h3

end KineticRiesz.Impl.LaneC.LemPairAux
