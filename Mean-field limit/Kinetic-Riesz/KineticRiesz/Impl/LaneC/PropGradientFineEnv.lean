module

public import KineticRiesz.Impl.LaneC.PropGradientFineDefect
public import KineticRiesz.Impl.LaneC.LemPairG
public import KineticRiesz.Impl.LaneC.LemPairMeas
public import KineticRiesz.Impl.LaneC.PairFlow

/-!
# prop:gradient G7c part 3 + G7e (author E, reviewer C): the shifted field is bounded, per-velocity envelope

Source l.2624-2625 and l.2641-2645: `‖ρ^E_{f_u}‖_∞ ≤ C` by eq:envelope, and `‖K_r‖₁ ≤ C r^ρ`, so
`‖K_r * ρ^E_{f_u}‖_∞ ≤ C r^ρ`. Lean form (review C, condition C4 and addendum (a)): for the shifted field
`Ψ(x̃) = ∫ f_u(y') K_r(x̃.1 - (y'.1 + e(y'))) dy'` (the j-endpoint, `e` its position shift, `y ↦ (e y, 0)` Lipschitz-small),
the envelope is used BEFORE the change of variables and at each fixed velocity: `f_u(y') ≤ C_f m(y'.2)` with the measurable
envelope `m` of `envelope_L1_Linfty` (A3), then `∫⁻ G(y + (e y, 0)) ≤ 2 ∫⁻ G` (G7-L L2, `exists_eps_lintegral`) for
`G(y') = |K_r(x - y'.1)| m(y'.2)` (`(φ y).2 = y.2`), so `‖Ψ‖ ≤ 2 C_f ‖K_r‖₁ ‖m‖₁`. G7e: `‖K_r‖₁ ≤ C r^{d-1-s} ≤ C r^{d-α}`
(`Kr_norm_le`, `addHaar_closedBall`, `1 + s ≤ α`, `r ≤ 1`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal Interval InnerProductSpace

variable {d : ℕ}

/-- The shifted field of the second endpoint: `Ψ(x̃) = ∫ f(y') K_r(x̃.1 - (y'.1 + e y')) dy'`. -/
def shiftField (K : Pos d → Pos d) (χ : Pos d → ℝ) (r : ℝ) (g : Phase d → ℝ) (e : Phase d → Pos d)
    (x : Phase d) : Pos d :=
  ∫ y, g y • Kr K χ r (x.1 - (y.1 + e y))

/-- Per-velocity form of G7-L (L2): `∫⁻ g(x - (y.1 + e y)) m(y.2) ≤ 2 ‖g‖₁ ‖m‖₁`. -/
theorem exists_eps_env_lintegral :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ (e : Phase d → Pos d) (ε : ℝ≥0),
      LipschitzWith ε (fun y => ((e y, 0) : Phase d)) → ε ≤ ε₀ →
      ∀ (g m : Pos d → ℝ≥0∞), Measurable g → Measurable m → ∀ x : Pos d,
        ∫⁻ y, g (x - (y.1 + e y)) * m y.2 ≤ 2 * ((∫⁻ v, g v) * ∫⁻ v, m v) := by
  have := phase_isAddHaar (d := d)
  obtain ⟨ε₀, h0, -, hL⟩ := exists_eps_lintegral (volume : Measure (Phase d))
  refine ⟨ε₀, h0, fun e ε he hε g m hg hm x => ?_⟩
  set G : Phase d → ℝ≥0∞ := fun y => g (x - y.1) * m y.2 with hG
  have hGm : Measurable G :=
    (hg.comp (measurable_const.sub measurable_fst)).mul (hm.comp measurable_snd)
  have h1 := (hL _ ε he hε G hGm).1
  have h2 : ∫⁻ y, G y = (∫⁻ v, g v) * ∫⁻ v, m v := by
    rw [Measure.volume_eq_prod]
    rw [show (∫⁻ y, G y ∂((volume : Measure (Pos d)).prod volume)) =
        ∫⁻ y, (fun v => g (x - v)) y.1 * m y.2 ∂((volume : Measure (Pos d)).prod volume) from rfl,
      lintegral_prod_mul (show AEMeasurable (fun v : Pos d => g (x - v)) volume from
        (hg.comp (measurable_const.sub measurable_id)).aemeasurable) hm.aemeasurable,
      PairFlow.lintegral_sub_left_eq_self' hg x]
  calc ∫⁻ y, g (x - (y.1 + e y)) * m y.2 = ∫⁻ y, G (y + ((e y, 0) : Phase d)) := by
        refine lintegral_congr fun y => ?_
        simp only [hG, Prod.fst_add, Prod.snd_add, add_zero]
    _ ≤ 2 * ∫⁻ y, G y := h1
    _ = 2 * ((∫⁻ v, g v) * ∫⁻ v, m v) := by rw [h2]

/-- **G7e.** `∫⁻ |K_r| ≤ C r^{d-α}` for `0 < r ≤ 1/2`, `1 + s ≤ α`. -/
theorem lintegral_norm_Kr_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ) {α : ℝ} (hαs : 1 + s ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y, ENNReal.ofReal ‖Kr K χ r y‖ ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - α)) := by
  set Vb : ℝ := (volume (ball (0 : Pos d) 1)).toReal with hVb
  refine ⟨max CK 0 * 2 ^ (1 + s) * 2 ^ d * Vb, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans (by norm_num)
  set A : ℝ := max CK 0 * 2 ^ (1 + s) * r ^ (-(1 + s)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ y, ENNReal.ofReal ‖Kr K χ r y‖ ≤
      ENNReal.ofReal A * (closedBall (0 : Pos d) (2 * r)).indicator 1 y := fun y => by
    have h := LemPairAux.Kr_norm_le hd hs hKb hχ hr0 hr.2 y
    have hind : (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) y ≥ 0 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have h' : ‖Kr K χ r y‖ ≤ A * (closedBall (0 : Pos d) (2 * r)).indicator 1 y :=
      h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (by positivity)) hind)
    refine (ENNReal.ofReal_le_ofReal h').trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hA0]
    congr 1
    by_cases hy : y ∈ closedBall (0 : Pos d) (2 * r)
    · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, Pi.one_apply, ENNReal.ofReal_one]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]
  have hball : volume (closedBall (0 : Pos d) (2 * r)) = ENNReal.ofReal ((2 * r) ^ d) * ENNReal.ofReal Vb := by
    rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin, hVb,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  calc ∫⁻ y, ENNReal.ofReal ‖Kr K χ r y‖
      ≤ ∫⁻ y, ENNReal.ofReal A * (closedBall (0 : Pos d) (2 * r)).indicator 1 y := lintegral_mono hpt
    _ = ENNReal.ofReal A * volume (closedBall (0 : Pos d) (2 * r)) := by
        rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_closedBall),
          lintegral_indicator_one measurableSet_closedBall]
    _ = ENNReal.ofReal (A * ((2 * r) ^ d * Vb)) := by
        rw [hball, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0]
    _ ≤ ENNReal.ofReal (max CK 0 * 2 ^ (1 + s) * 2 ^ d * Vb * r ^ ((d : ℝ) - α)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hrp : r ^ (-(1 + s)) * r ^ d = r ^ ((d : ℝ) - 1 - s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; ring_nf
        have hmono : r ^ ((d : ℝ) - 1 - s) ≤ r ^ ((d : ℝ) - α) :=
          Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
        have hV0 : 0 ≤ Vb := ENNReal.toReal_nonneg
        calc A * ((2 * r) ^ d * Vb) = max CK 0 * 2 ^ (1 + s) * 2 ^ d * Vb * (r ^ (-(1 + s)) * r ^ d) := by
              rw [hA, mul_pow]; ring
          _ = max CK 0 * 2 ^ (1 + s) * 2 ^ d * Vb * r ^ ((d : ℝ) - 1 - s) := by rw [hrp]
          _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)


section Main

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

/-- **G7c part 3 (C4) + G7e.** The shifted field of the second endpoint is strongly measurable and
`‖Ψ‖ ≤ C r^{d-α}`, by the per-velocity envelope (`f_u(y') ≤ C_f m(y'.2)` before the change of variables). -/
theorem fine_shiftField_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {α : ℝ} (hαs : 1 + s ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      ∀ (e : Phase d → Pos d) (ε : ℝ≥0), LipschitzWith ε (fun y => ((e y, 0) : Phase d)) → ε ≤ ε₀ →
      StronglyMeasurable (shiftField K χ r (f u) e) ∧
        ∀ x, ‖shiftField K χ r (f u) e x‖ ≤ C * r ^ ((d : ℝ) - α) := by
  obtain ⟨Ck, hCk, hKr⟩ := lintegral_norm_Kr_le hd hs hKb hχ hαs
  obtain ⟨ε₀, h0, henvL⟩ := exists_eps_env_lintegral (d := d)
  obtain ⟨Ce, Me, hCe, hMe, henv⟩ := envelope_L1_Linfty hw
  obtain ⟨m, hmm, hmi, hm0, hmint, hmdom⟩ := henv 0 le_rfl
  obtain ⟨Cf0, hCf⟩ := hsol.weighted
  set Cf := max Cf0 0 with hCfdef
  have hCf0 : 0 ≤ Cf := le_max_right _ _
  refine ⟨2 * (Ck * (Cf * Ce)), by positivity, ε₀, h0, fun u hu r hr e ε he hε => ?_⟩
  have hr0 : 0 < r := hr.1
  have hec : Continuous e := by
    have := continuous_fst.comp he.continuous
    exact this
  have hKc : Continuous (Kr K χ r) := LemPairAux.Kr_continuous hχ hK2.continuousOn hr0
  have hfc : Continuous (f u) := (hsol.regular u hu).1.continuous
  have hf0 : ∀ z, 0 ≤ f u z := hsol.nonneg u hu
  have hfdom : ∀ y : Phase d, f u y ≤ Cf * m y.2 := fun y => by
    have h1 := (hCf u hu).1 y
    have h2 : shearWeight w u y ≤ m y.2 := hmdom u y.1 y.2 y.2 (by simp)
    have hω0 : 0 ≤ shearWeight w u y := (hw.1 _).le
    calc f u y ≤ Cf0 * shearWeight w u y := h1
      _ ≤ Cf * shearWeight w u y := mul_le_mul_of_nonneg_right (le_max_left _ _) hω0
      _ ≤ Cf * m y.2 := mul_le_mul_of_nonneg_left h2 hCf0
  have hfint : Integrable (f u) :=
    ((integrable_shearWeight hw u).const_mul Cf).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
        exact ((hCf u hu).1 y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le))
  set Bk : ℝ := max CK 0 * 2 ^ (1 + s) * r ^ (-(1 + s)) with hBk
  have hKb' : ∀ y, ‖Kr K χ r y‖ ≤ Bk := fun y => by
    have h := LemPairAux.Kr_norm_le hd hs hKb hχ hr0 hr.2 y
    have hind : (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) y ≤ 1 := by
      by_cases hy : y ∈ closedBall (0 : Pos d) (2 * r)
      · rw [indicator_of_mem hy, Pi.one_apply]
      · rw [indicator_of_notMem hy]; exact zero_le_one
    have hind0 : 0 ≤ (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) y :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hB0 : 0 ≤ Bk := by positivity
    calc ‖Kr K χ r y‖ ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) *
          (closedBall (0 : Pos d) (2 * r)).indicator 1 y := h
      _ ≤ Bk * (closedBall (0 : Pos d) (2 * r)).indicator 1 y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (by positivity)) (by positivity)) hind0
      _ ≤ Bk * 1 := mul_le_mul_of_nonneg_left hind hB0
      _ = Bk := mul_one _
  have hcont : Continuous (shiftField K χ r (f u) e) := by
    unfold shiftField
    refine continuous_of_dominated (bound := fun y => f u y * Bk) (fun x => ?_) (fun x => ?_)
      (hfint.mul_const Bk) (Eventually.of_forall fun y => ?_)
    · exact (hfc.smul (hKc.comp (continuous_const.sub (continuous_fst.add hec)))).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
      exact mul_le_mul_of_nonneg_left (hKb' _) (hf0 y)
    · fun_prop
  refine ⟨hcont.stronglyMeasurable, fun x => ?_⟩
  have hFi : Integrable (fun y => f u y • Kr K χ r (x.1 - (y.1 + e y))) :=
    (hfint.mul_const Bk).mono' (hfc.smul (hKc.comp (continuous_const.sub
      (continuous_fst.add hec)))).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
        exact mul_le_mul_of_nonneg_left (hKb' _) (hf0 y))
  have hmL : ∫⁻ v, ENNReal.ofReal (Cf * m v) ≤ ENNReal.ofReal (Cf * Ce) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hmi.const_mul Cf)
      (Eventually.of_forall fun v => mul_nonneg hCf0 (hm0 v).1), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCf0)
    simpa using hmint
  have hL : ∫⁻ y, ENNReal.ofReal ‖f u y • Kr K χ r (x.1 - (y.1 + e y))‖ ≤
      ENNReal.ofReal (2 * (Ck * r ^ ((d : ℝ) - α) * (Cf * Ce))) := by
    calc ∫⁻ y, ENNReal.ofReal ‖f u y • Kr K χ r (x.1 - (y.1 + e y))‖
        ≤ ∫⁻ y, ENNReal.ofReal ‖Kr K χ r (x.1 - (y.1 + e y))‖ * ENNReal.ofReal (Cf * m y.2) :=
          lintegral_mono fun y => by
            rw [← ENNReal.ofReal_mul (norm_nonneg _), norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (hf0 y), mul_comm]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hfdom y) (norm_nonneg _))
      _ ≤ 2 * ((∫⁻ v, ENNReal.ofReal ‖Kr K χ r v‖) * ∫⁻ v, ENNReal.ofReal (Cf * m v)) :=
          henvL e ε he hε (fun v => ENNReal.ofReal ‖Kr K χ r v‖) (fun v => ENNReal.ofReal (Cf * m v))
            (ENNReal.measurable_ofReal.comp hKc.norm.measurable)
            (ENNReal.measurable_ofReal.comp (measurable_const.mul hmm)) x.1
      _ ≤ 2 * (ENNReal.ofReal (Ck * r ^ ((d : ℝ) - α)) * ENNReal.ofReal (Cf * Ce)) :=
          mul_le_mul' le_rfl (mul_le_mul' (hKr r hr) hmL)
      _ = ENNReal.ofReal (2 * (Ck * r ^ ((d : ℝ) - α) * (Cf * Ce))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_ofNat]
  unfold shiftField
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => norm_nonneg _)
    hFi.norm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hL.trans (le_of_eq ?_))
  congr 1; ring

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
