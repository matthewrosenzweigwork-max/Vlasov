module
public import KineticRiesz.Impl.LaneC.LemPairRow8
/-! Refinement of LemPairBpWin for the mixed estimate in dimension three.
The inverse-speed majorant admits a square estimate here since 2 < d. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.MainC
open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Exponents
variable {d : ℕ}


theorem to_majorant {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ≥0∞} (hm : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) {C : ℝ}
    (hb : (∫⁻ z, f z ^ p ∂μ) ^ (1/p) ≤ ENNReal.ofReal C) :
    ∃ F : E → ℝ, Measurable F ∧ (∀ᵐ z ∂μ, ‖F z‖ₑ = f z) ∧
      eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
  have hfin : (∫⁻ z, f z ^ p ∂μ) ≠ ⊤ := by
    intro he
    rw [he,ENNReal.top_rpow_of_pos (by positivity)] at hb
    exact ENNReal.ofReal_ne_top (top_unique hb)
  let F := fun z => (hm.mk f z).toReal
  have hF : Measurable F := hm.measurable_mk.ennreal_toReal
  have he : ∀ᵐ z ∂μ, ‖F z‖ₑ = f z := by
    filter_upwards [ae_lt_top' (hm.pow_const _) hfin,hm.ae_eq_mk] with z hz hmz
    have hn : f z ≠ ⊤ := by
      intro h; rw [h,ENNReal.top_rpow_of_pos hp] at hz; exact lt_irrefl _ hz
    unfold F
    rw [←hmz, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hn]
  refine ⟨F,hF,he,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    lintegral_congr_ae (he.mono fun z hz => congrArg (fun t => t ^ p) hz)]
  exact hb

theorem mixed_window (hd : 1 ≤ d) (hd3 : (2:ℝ) < d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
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
    (hm1 : ∫⁻ z, ENNReal.ofReal ((a t z + b)⁻¹ ^ (2:ℝ))
      ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤ ENNReal.ofReal Cm1)
    (hm2 : ∫⁻ z, ENNReal.ofReal ((a t z + b)⁻¹ ^ (2 * p))
      ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
        ENNReal.ofReal (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0)))) :
    let μ := volume.withDensity fun z => ENNReal.ofReal (g z)
    ∃ X Y : Phase d × Phase d → ℝ, Measurable X ∧ Measurable Y ∧
    (∀ᵐ z ∂μ.prod μ, ‖pairBVelDeriv K χ ψ f a r b lam h u₀ t cutoff P z‖ ≤ ‖X z‖ + ‖Y z‖) ∧
    eLpNorm X (ENNReal.ofReal 2) (μ.prod μ) ≤
    ENNReal.ofReal (((18 ^ ((2:ℝ) - 1) * Cw * occQ d (lpA d hd) ((2:ℝ) - 1) Me M1 * (3 / 2) ^ d * Cm1) ^
        (1 / (2:ℝ)) * (4 * (CS + C) * Lc0 * k) +
      (18 ^ ((2:ℝ) - 1) * Cw * occQ d (lpA d hd) ((2:ℝ) - 1) Me M1 * (3 / 2) ^ d * 0) ^ (1 / (2:ℝ)) *
        ((2 * C * Kc0 + 2 * max (4 * M) 2 * CS * Kc0 * La) * k ^ 2) +
      (Cw * occQ d (lpA d hd) (2:ℝ) Me M1 * (3 / 2) ^ d * Cm1) ^ (1 / (2:ℝ)) *
        (4 * max (4 * M) 2 * CS * Kc0 * k + 2)) *
      r ^ (((d : ℝ) - 1) / (2:ℝ) + 1 - α) * h ^ (1 / (2:ℝ)) *
      (h / r + 1 ^ (-(max (2 - 5 / (2 * (2:ℝ))) 0)))) ∧
    eLpNorm Y (ENNReal.ofReal p) (μ.prod μ) ≤
      ENNReal.ofReal ((18 ^ (p - 1) * Cw * occQ d (lpA d hd) (p - 1) Me M1 * (3 / 2) ^ d * Cm2) ^
        (1/p) * ((2 * C * Kc0 + 2 * max (4 * M) 2 * CS * Kc0 * La) * k ^ 2) *
        (r ^ (((d:ℝ)-1)/p + 1 - α) * h ^ (1/p) * b ^ (-(max (2 - 5/(2*p)) 0)))) := by
  intro μ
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
  have mom1 : ∫⁻ z, ENNReal.ofReal (4 * (CS + C) * (Lc0 * r ^ (-(2 + s))) * h * (k * σ z)) ^ (2:ℝ) ∂μ ≤
      ENNReal.ofReal (a₁ ^ (2:ℝ) * Cm1) := by
    refine le_of_eq_of_le (lintegral_congr fun z => ?_) (moment_scale ha₁0 hσ0 (by norm_num : (0:ℝ) ≤ 2) hm1)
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
      σ z) ^ (2:ℝ) ∂μ ≤ ENNReal.ofReal (a₃ ^ (2:ℝ) * Cm1) := by
    rw [← ha₃]; exact moment_scale ha₃0 hσ0 (by norm_num : (0:ℝ) ≤ 2) hm1
  have hS1m : Measurable fun z => 4 * (CS + C) * (Lc0 * r ^ (-(2 + s))) * h * (k * σ z) :=
    measurable_const.mul (measurable_const.mul hσm)
  have hS2m : Measurable fun z => (2 * C * (Kc0 * r ^ (-(1 + s))) +
      2 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * La) * (k * σ z) ^ 2 :=
    measurable_const.mul ((measurable_const.mul hσm).pow_const 2)
  have hS3m : Measurable fun z => (4 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * k + 2) *
      σ z := measurable_const.mul hσm
  let ρ := 3*r/2
  let S₁ := fun z => 4 * (CS + C) * (Lc0 * r ^ (-(2 + s))) * h * (k * σ z)
  let S₂ := fun z => (2 * C * (Kc0 * r ^ (-(1 + s))) +
      2 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * La) * (k * σ z) ^ 2
  let S₃ := fun z => (4 * max (4 * M) 2 * CS * (Kc0 * r ^ (-(1 + s))) * k + 2) * σ z
  have hsf0 : SFinite (volume : Measure (Phase d)) := inferInstance
  have hsf1 : SFinite μ := Measure.withDensity.instSFinite
  have : SFinite (μ.prod μ) := Measure.prod.instSFinite
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  set I : Phase d × Phase d → ℝ≥0∞ := fun zz => ∫⁻ u in Icc u₀ t,
    (closedBall (0 : Pos d) (2 * ρ)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) with hIdef
  set J : Phase d × Phase d → ℝ≥0∞ := fun zz => ∫⁻ u in Icc u₀ t,
    (closedBall (0 : Pos d) (2 * ρ)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) *
      ‖(P zz u).1.2 - (P zz u).2.2‖ₑ⁻¹ with hJdef
  have hX : Measurable fun q : Phase d × Phase d => q.1.1 - q.2.1 := by fun_prop
  have hV : Measurable fun q : Phase d × Phase d => q.1.2 - q.2.2 := by fun_prop
  have hIm : AEMeasurable I (μ.prod μ) :=
    aemeasurable_timeInt hPc (G := fun q => (closedBall (0 : Pos d) (2 * ρ)).indicator
      (1 : Pos d → ℝ≥0∞) (q.1.1 - q.2.1))
      ((measurable_one.indicator measurableSet_closedBall).comp hX) _
  have hJm : AEMeasurable J (μ.prod μ) :=
    aemeasurable_timeInt hPc (G := fun q => (closedBall (0 : Pos d) (2 * ρ)).indicator
      (1 : Pos d → ℝ≥0∞) (q.1.1 - q.2.1) * ‖q.1.2 - q.2.2‖ₑ⁻¹)
      (((measurable_one.indicator measurableSet_closedBall).comp hX).mul hV.enorm.inv) _
  set X₁ : Phase d × Phase d → ℝ≥0∞ := fun zz => ENNReal.ofReal (S₁ zz.1) * I zz
  set X₂ : Phase d × Phase d → ℝ≥0∞ := fun zz => ENNReal.ofReal (S₂ zz.1) * I zz
  set X₃ : Phase d × Phase d → ℝ≥0∞ := fun zz => ENNReal.ofReal (S₃ zz.1) * J zz
  have hX₁ : AEMeasurable X₁ (μ.prod μ) :=
    (hS1m.ennreal_ofReal.comp measurable_fst).aemeasurable.mul hIm
  have hX₂ : AEMeasurable X₂ (μ.prod μ) :=
    (hS2m.ennreal_ofReal.comp measurable_fst).aemeasurable.mul hIm
  have hX₃ : AEMeasurable X₃ (μ.prod μ) :=
    (hS3m.ennreal_ofReal.comp measurable_fst).aemeasurable.mul hJm
  have hz (q : ℝ) (hq : 0 < q) : ∫⁻ _z, ENNReal.ofReal 0 ^ q ∂μ ≤ ENNReal.ofReal 0 := by
    simp [ENNReal.zero_rpow_of_pos hq]
  have hA := (lp_three (d := d) hd).choose_spec hχ hP hF hKR hN hh hut hth hsmall (ρ := 3*r/2)
    (by positivity) hwt hg hm hmi hmM hmI henv hdrift hCw hgw hMe hM1 hS1m
    (measurable_const (a := (0:ℝ))) hS3m (by norm_num : (1:ℝ) ≤ 2) hd3
    (by positivity) le_rfl (by positivity) mom1 (hz _ (by norm_num)) mom3
    (D := fun z => X₁ z + X₃ z) (by intro z; simp only [ENNReal.ofReal_zero,zero_mul,add_zero]; exact le_rfl)
  have hB := (lp_three (d := d) hd).choose_spec hχ hP hF hKR hN hh hut hth hsmall (ρ := 3*r/2)
    (by positivity) hwt hg hm hmi hmM hmI henv hdrift hCw hgw hMe hM1
    (measurable_const (a := (0:ℝ))) hS2m (measurable_const (a := (0:ℝ))) hp.le hpd
    le_rfl (by positivity) le_rfl (hz _ hp0) mom2 (hz _ hp0)
    (D := X₂) (by intro z; simp only [ENNReal.ofReal_zero,zero_mul,add_zero,zero_add]; exact le_rfl)
  have hQ₁ := occQ_nonneg (d := d) (lp_three (d := d) hd).choose (b' := 2 - 1) hMe hM1
  have hQ₂ := occQ_nonneg (d := d) (lp_three (d := d) hd).choose (b' := 2) hMe hM1
  have ha := bp_finish (d := d) (by norm_num : (1:ℝ) < 2) hr hr1 hrh
    (by norm_num : (0:ℝ) < 1) hs0 hsα hCw hQ₁ hQ₂ hC1 (le_refl 0) hM0 hKc0 hLc0 hCS hC hLa0 hk
    ha₁ ha₂ ha₃ (X := (∫⁻ z, (X₁ z+X₃ z) ^ (2:ℝ) ∂μ.prod μ) ^ (1/(2:ℝ))) (by
      simp only [zero_mul,mul_zero] at hA ⊢
      exact hA)
  have hQp := occQ_nonneg (d := d) (lp_three (d := d) hd).choose (b' := p-1) hMe hM1
  have hbt := bp_real_t2 (d := d) (A₂ := (2 * C * Kc0 + 2 * max (4 * M) 2 * CS * Kc0 * La) * k ^ 2)
    hp hr hr1 hrh hb hsα hCw hQp hC2 (by positivity) ha₂0 (le_of_eq (by rw [ha₂]; ring))
  simp only [mul_zero,Real.zero_rpow (ne_of_gt (show 0 < 1/p by positivity)),
    ENNReal.ofReal_zero,zero_add,add_zero] at hB
  obtain ⟨X,hXm,hXe,hXa⟩ := to_majorant (hX₁.add hX₃) (by norm_num : (0:ℝ) < 2) ha
  obtain ⟨Y,hYm,hYe,hYb⟩ := to_majorant hX₂ hp0 (hB.trans (ENNReal.ofReal_le_ofReal hbt))
  refine ⟨X,Y,hXm,hYm,?_,hXa,hYb⟩
  filter_upwards [hXe,hYe] with z hx hy
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ‖X z‖ + ‖Y z‖)).mp
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ofReal_norm,ofReal_norm,ofReal_norm,hx,hy]
  change _ ≤ X₁ z + X₃ z + X₂ z
  rw [add_right_comm]
  exact hpt z

#print axioms mixed_window
end KineticRiesz.Pro.MainC

/-! Uniform bounds for the two majorants, using the data of LemPairRow8. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.MainC
open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Exponents
variable {d : ℕ}

theorem mixed_row (hd3 : (2:ℝ) < d) (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    {p : ℝ} (hp : p ∈ Ioo (1:ℝ) 2) :
  ∃ CF : ℝ≥0, ∃ BX BY : ℝ, ∀ {e : ℝ} {N : ℕ} {R r h b lam E u₀ t : ℝ} {LR : ℝ≥0}
    {cutoff : Bool} {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    s ≤ alpha d e - 1 → 2 ≤ N → 0 < r → r ≤ 1 / 2 → r < h → 0 < h → h ≤ 1 → 0 ≤ u₀ → u₀ ≤ t →
    t - u₀ ≤ h → t ≤ T → 0 < lam → lam ≤ b → b ≤ 1 → LipschitzWith LR (KR K χ R) →
    ((CF : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 →
    (∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ R y‖ ≤ E) → E * h ≤ lam →
    IsPairPath K χ f N R u₀ t P →
    let μ := densAt f t
    ∃ X Y : Phase d × Phase d → ℝ, Measurable X ∧ Measurable Y ∧
    (∀ᵐ z ∂μ.prod μ, ‖pairBVelDeriv K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P z‖ ≤ ‖X z‖ + ‖Y z‖) ∧
    eLpNorm X (ENNReal.ofReal 2) (μ.prod μ) ≤
      ENNReal.ofReal (BX * r ^ (((d:ℝ)-1)/2 + 1 - alpha d e) * h ^ (1/(2:ℝ)) * (h / r + 1)) ∧
    eLpNorm Y (ENNReal.ofReal p) (μ.prod μ) ≤
      ENNReal.ofReal (BY * (r ^ (((d:ℝ)-1)/p + 1 - alpha d e) * h ^ (1/p) *
        b ^ (-(max (2 - 5/(2*p)) 0)))) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CF, hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hKreg hs0 hK hrange hw hf
  have hFL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hCF u hu).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hCF u hu).2.1 x).2
  have hFB : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF := fun u hu x =>
    ((hCF u hu).2.1 x).1
  obtain ⟨Cg, La', hG⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨CS, hSB⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ hψ
  obtain ⟨CL, hCL⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.regScore_local_lip hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ hψ
  choose Cm1 Cm2 hCm1 hCm2 hCm using
    row8_moments hd hs0 hKreg hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨Cenv, Menv, hCenv, hMenv, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨Cw0, hW⟩ := hf.weighted
  obtain ⟨La, hLa⟩ := ha₀.1
  have hCK := kernelBounds_nonneg hd hK
  obtain ⟨M, hM0, hdχ, hMχ, h2χ⟩ := chi_data hχ
  obtain ⟨Lc0, hLc0, hKrb⟩ := kr_bounds hd hs0 hKreg hK hχ
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn
  set Pbar : ℝ := 2 * ((CF : ℝ) + 1) with hPbar
  obtain ⟨m, hmm, hmi, hmM, hmI, hmEnv⟩ := hEnv Pbar (by positivity)
  set mm : ℝ := max 1 (CF : ℝ) with hmm'
  set Kc : ℝ := La * Real.exp (mm * T) * Real.exp (mm * T) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set CS' : ℝ := max CS 0 with hCS'
  have hCS0 : 0 ≤ CS' := le_max_right _ _
  set C' : ℝ := max CL 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set Cw : ℝ := max (max Cw0 Cg) 0 with hCw
  have hCw0 : 0 ≤ Cw := le_max_right _ _
  set M1 : ℝ := Cenv * (1 + Pbar) ^ d with hM1
  have hM10 : 0 ≤ M1 := by positivity
  set Kc0 : ℝ := CK * 2 ^ (1 + s) with hKc0'
  have hKc00 : 0 ≤ Kc0 := by positivity
  set k : ℝ := 1 + Kc with hk'
  have hk0 : 0 ≤ k := by positivity
  set La0 : ℝ := (La' : ℝ) with hLa0'
  have hLa0 : 0 ≤ La0 := La'.2
  obtain ⟨Cm, hm2'⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds_moment hd hKreg hs0 hK hrange
    hw hf₀ ha₀ hT hf hZ 2 (by norm_num)
  let BX : ℝ :=
    ((18 ^ ((2:ℝ) - 1) * Cw * occQ d (lpA d hd1) ((2:ℝ) - 1) Menv M1 * (3 / 2) ^ d * max Cm 0) ^
        (1 / (2:ℝ)) * (4 * (CS' + C') * Lc0 * k) +
      (18 ^ ((2:ℝ) - 1) * Cw * occQ d (lpA d hd1) ((2:ℝ) - 1) Menv M1 * (3 / 2) ^ d * 0) ^ (1 / (2:ℝ)) *
        ((2 * C' * Kc0 + 2 * max (4 * M) 2 * CS' * Kc0 * La0) * k ^ 2) +
      (Cw * occQ d (lpA d hd1) (2:ℝ) Menv M1 * (3 / 2) ^ d * max Cm 0) ^ (1 / (2:ℝ)) *
        (4 * max (4 * M) 2 * CS' * Kc0 * k + 2))
  let BY : ℝ :=
      (18 ^ (p - 1) * Cw * occQ d (lpA d hd1) (p - 1) Menv M1 * (3 / 2) ^ d * Cm2 p) ^ (1 / p) *
        ((2 * C' * Kc0 + 2 * max (4 * M) 2 * CS' * Kc0 * La0) * k ^ 2)
  refine ⟨CF, BX, BY, ?_⟩
  intro e N R r h b lam E u₀ t LR cutoff P hsα hN hr hr12 hrh hh hh1 hu₀ hut hth htT hlam hlb hb1
    hKR hsmall hE hEh hP
  have hr1 : r ≤ 1 := by linarith
  have ht : t ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hut, htT⟩
  have hsub : ∀ u ∈ Icc u₀ t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨hu₀.trans hu.1, hu.2.trans htT⟩
  have hb : 0 < b := hlam.trans_le hlb
  have hbI : b ∈ Ioc (0 : ℝ) 1 := ⟨hb, hb1⟩
  have hF' : ∀ u ∈ Icc u₀ t, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    hFL u (hsub u hu)
  have haA : ∀ u z, aAt a₀ Z u z ∈ Icc (0 : ℝ) 1 := fun u z => by unfold aAt; exact ha₀.2.1 _
  have ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ aAt a₀ Z u z := fun u _ z => (haA u z).1
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hsα' : 1 + s ≤ alpha d e := by linarith
  obtain ⟨hKmax, hLr⟩ := hKrb r hr hr12
  have hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0 := Kr_eq_zero_of_far hχ hr
  have hKrc : Continuous (Kr K χ r) := Kr_continuous hχ hKreg.continuousOn hr
  -- comparability of `σ` along the path (l.1385-1390)
  have hcomp0 : ∀ zz, ∀ u ∈ Icc u₀ t, |aAt a₀ Z u (P zz u).1 - aAt a₀ Z t zz.1| ≤ Kc * b := by
    intro zz u hu
    refine (aAt_pairPath_le hZ hFL hLa hP hu₀ ht hE hE0 zz u hu).1.trans ?_
    have htu : t - u ≤ h := by linarith [hu.1]
    have htuT : t - u ≤ T := by linarith [hu.1]
    have hexp : Real.exp (mm * (t - u)) ≤ Real.exp (mm * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htuT (by positivity))
    have hEtu : E * (t - u) ≤ b := (mul_le_mul_of_nonneg_left htu hE0).trans (hEh.trans hlb)
    calc (La : ℝ) * Real.exp (max 1 (CF : ℝ) * T) *
          (E * (t - u) * Real.exp (max 1 (CF : ℝ) * (t - u)))
        ≤ La * Real.exp (mm * T) * (b * Real.exp (mm * T)) := by
          gcongr
      _ = Kc * b := by rw [hKc]; ring
  have hcomp : ∀ ζ, ∀ u ∈ Icc u₀ t,
      (aAt a₀ Z u (P ζ u).1 + b)⁻¹ ≤ k * (aAt a₀ Z t ζ.1 + b)⁻¹ := fun ζ u hu =>
    sigma_comparable (haA t ζ.1).1 (haA u _).1 hb hKc0 (by rw [abs_sub_comm]; exact hcomp0 ζ u hu)
  -- score bounds
  have hS : ∀ u ∈ Icc u₀ t, ∀ z,
      ‖ψ (aAt a₀ Z u z / b) • velScore (f u) z‖ ≤ CS' * (aAt a₀ Z u z + b)⁻¹ := by
    intro u hu z
    have h1 := (hSB b hbI u (hsub u hu)).2.1 z
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore,
      KineticRiesz.Impl.LaneB.Vacuum.regSigma] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (inv_nonneg.2 (by linarith [(haA u z).1])))
  have hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (aAt a₀ Z u z' / b) • velScore (f u) z' - ψ (aAt a₀ Z u z / b) • velScore (f u) z‖ ≤
        C' * (aAt a₀ Z u z + b)⁻¹ ^ 2 * ‖z' - z‖ := by
    intro u hu z z' hzz
    have h1 := (hCL b hbI u (hsub u hu) z z' hzz).1
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore,
      KineticRiesz.Impl.LaneB.Vacuum.regSigma] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _)) (norm_nonneg _))
  have haL : ∀ u ∈ Icc u₀ t, ∀ z z', |aAt a₀ Z u z' - aAt a₀ Z u z| ≤ La0 * ‖z' - z‖ := by
    intro u hu z z'
    have := ((hG u (hsub u hu)).1).dist_le_mul z' z
    rwa [Real.dist_eq, dist_eq_norm] at this
  have haC : ∀ u ∈ Icc u₀ t, Continuous (aAt a₀ Z u) := fun u hu =>
    (hG u (hsub u hu)).1.continuous
  -- a Borel version of the time integrand
  have haJ : Continuous fun p : ℝ × Phase d => aAt a₀ Z p.1 p.2 :=
    hLa.continuous.comp (flowZero_continuous hZ hFL hFB)
  have hvS := velScore_proj_measurable (f_proj_continuous hf₀ hf hZ hFL hFB hKm)
    fun t ht => ((hf.regular t ht).1.differentiable one_ne_zero)
  have hGm := fun (c : Bool) => pairG_joint_measurable (K := K) (χ := χ) (ψ := ψ) (r := r)
    (b := b) (lam := lam) (c := c) (F := fun u => f (projIcc 0 (T : ℝ) T.2 u))
    hχ hKreg.continuousOn hr hb.le hψ.1.continuousOn haJ
    (fun u z => (haA u z).1) hvS
  have hGe : ∀ (c : Bool), ∀ u ∈ Icc u₀ t, ∀ z₁ z₂,
      pairG K χ ψ r b lam c (f u) (aAt a₀ Z u) z₁ z₂ =
        pairG K χ ψ r b lam c (f (projIcc 0 (T : ℝ) T.2 (u, (z₁, z₂)).1)) (aAt a₀ Z (u, (z₁, z₂)).1)
          (u, (z₁, z₂)).2.1 (u, (z₁, z₂)).2.2 := by
    intro c u hu z₁ z₂
    have e : (projIcc 0 (T : ℝ) T.2 u : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ (hsub u hu))
    simp only [e]
  have hGbd : ∀ u ∈ Icc u₀ t, ∀ (c : Bool) z₁ z₂,
      |pairG K χ ψ r b lam c (f u) (aAt a₀ Z u) z₁ z₂| ≤
        CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * (CS' * b⁻¹) := fun u hu c z₁ z₂ =>
    pairG_unif_le hd hs0 hK hχ hr hr12 hb hCS0 (fun z => (haA u z).1) (hS u hu) c z₁ z₂
  have hint := pairB_integrand_intervalIntegrable hP hF' hKR hN hut hh hth
    (fun u hu => hGbd u hu cutoff) _ (hGm cutoff) (hGe cutoff)
  have hμ : densAt f t = volume.withDensity fun z => ENNReal.ofReal (f t z) := rfl
  -- weights
  have hwc : Continuous w := hw.2.1.continuous
  have hwtm : Measurable (shearWeight w t) := by
    unfold shearWeight; exact (hwc.comp (by fun_prop)).measurable
  have hgm : Measurable (f t) := (hf.regular t ht).1.continuous.measurable
  have hdrift : ∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pbar :=
    pair_drift_bound hP (fun u hu => hFB u (hsub u hu)) hE hh1 hth hEh hlb hb1
  have hgw : ∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (Cw * shearWeight w t z) := by
    intro z
    refine ENNReal.ofReal_le_ofReal (((hW t ht).1 z).trans ?_)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (hw.1 _).le
  have hm1 := hm2' b hbI t ht
  rw [show max ((2:ℝ)-5/2) 0 = 0 by norm_num,neg_zero,Real.rpow_zero,mul_one] at hm1
  obtain ⟨_,hm2⟩ := hCm p hp.1 hp.2 b hbI t ht
  rw [hμ] at hm1 hm2 ⊢
  have hB := mixed_window hd1 hd3 hP hF' hKR hN hut hth hsmall hh hh1 hr hr1 hrh hχ hM0 hdχ hMχ h2χ
    hKr0 hKmax hLr hKc00 hLc0 hCS0 hC'0 hLa0 hb hb1 hlam ha0 haL hS hSl hint hk0 (haC t ⟨hut, le_rfl⟩)
    (fun z => (haA t z).2) hcomp hwtm hgm hmm hmi hmM hmI (fun x v v' hv => hmEnv t x v v' hv)
    hdrift hCw0 hgw hMenv hM10 hs0 hsα' hp.1 (by linarith [hp.2]) (le_max_right Cm 0) (hCm2 p) (hm1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hm2
  simp only [Real.one_rpow] at hB
  exact hB

#print axioms mixed_row
end KineticRiesz.Pro.MainC
