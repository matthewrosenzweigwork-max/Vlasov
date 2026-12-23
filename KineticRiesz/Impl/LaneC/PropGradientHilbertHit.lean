module

public import KineticRiesz.Impl.LaneC.PropGradientTwohitCases
public import KineticRiesz.Impl.LaneC.PropGradientTwohitFlow
public import KineticRiesz.Impl.LaneC.LemFieldderShiftPos
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# prop:gradient G2: unshifted one- and two-time hits along characteristics (source l.2436-2443)

Internal lemmas of G2 (sec:gradient#hilbert). For the unshifted characteristics `X_u = (Z_{u,t}·).1`:
* `single_hit`: `∫ ω_t² 1{|X_u(p) - c| ≤ ρ} ≤ C ρ^d` (transport to time `u`, position volume);
* `double_hit`: `∫ ω_t² 1{|X_u(p) - c| ≤ ρ} 1{|X_{u'}(p) - c'| ≤ ρ} ≤ C ρ^{2d}/|u-u'|^d` for lags `≤ σ ≤ τ₀`
  (the eq:twohit contraction `twohit_core` with zero shifts);
* `time_kernel_le`, `lintegral_time_kernel_le`: `∫ min(a, a ρ^d/|τ - w|^d) dτ ≤ 2π a ρ` (`d ≥ 2`).
These replace the source's `1/|W|` occupation integral (eq:occupation, eq:occint) by the two-time form of the
same contraction. The bound for `‖F_L‖_2²` is unchanged; see the G2 handback.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem time_kernel_le (hd : 2 ≤ d) {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (τ : ℝ) :
    min a (a * ρ ^ d / |τ| ^ d) ≤ a * (2 * (1 + (τ / ρ) ^ 2)⁻¹) := by
  rcases le_or_gt |τ| ρ with h | h
  · refine (min_le_left _ _).trans ?_
    have h1 : (τ / ρ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), ← sq_abs τ]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h2 : 1 ≤ 2 * (1 + (τ / ρ) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    nlinarith
  · refine (min_le_right _ _).trans ?_
    have hτ : 0 < |τ| := hρ.trans h
    have hr : ρ / |τ| ≤ 1 := (div_le_one hτ).2 h.le
    have hr0 : 0 ≤ ρ / |τ| := by positivity
    have hpow : (ρ / |τ|) ^ d ≤ (ρ / |τ|) ^ 2 := pow_le_pow_of_le_one hr0 hr hd
    have e1 : a * ρ ^ d / |τ| ^ d = a * (ρ / |τ|) ^ d := by rw [div_pow]; ring
    rw [e1]
    have hlt : ρ ^ 2 < τ ^ 2 := by rw [← sq_abs τ]; nlinarith
    have h2 : (ρ / |τ|) ^ 2 ≤ 2 * (1 + (τ / ρ) ^ 2)⁻¹ := by
      simp only [div_pow, sq_abs]
      rw [← div_eq_mul_inv, div_le_div_iff₀ (lt_trans (by positivity) hlt) (by positivity)]
      have e : ρ ^ 2 * (1 + τ ^ 2 / ρ ^ 2) = ρ ^ 2 + τ ^ 2 := by field_simp
      rw [e]; linarith
    exact mul_le_mul_of_nonneg_left (hpow.trans h2) ha

theorem lintegral_time_kernel_le (hd : 2 ≤ d) {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (w : ℝ) :
    ∫⁻ τ, ENNReal.ofReal (min a (a * ρ ^ d / |τ - w| ^ d)) ≤
      ENNReal.ofReal (a * (2 * Real.pi * ρ)) := by
  set g : ℝ → ℝ := fun τ => a * (2 * (1 + ((τ - w) / ρ) ^ 2)⁻¹) with hg
  have h1 : Integrable (fun x : ℝ => (1 + (x / ρ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hρ.ne'
  have hgi : Integrable g := ((h1.comp_sub_right w).const_mul 2).const_mul a
  have hg0 : ∀ τ, 0 ≤ g τ := fun τ => by simp only [hg]; positivity
  have hint : ∫ τ, g τ = a * (2 * Real.pi * ρ) := by
    simp only [hg]
    rw [integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun x => (1 + (x / ρ) ^ 2)⁻¹) w,
      Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) ρ, integral_univ_inv_one_add_sq,
      abs_of_pos hρ, smul_eq_mul]
    ring
  calc ∫⁻ τ, ENNReal.ofReal (min a (a * ρ ^ d / |τ - w| ^ d))
      ≤ ∫⁻ τ, ENNReal.ofReal (g τ) := lintegral_mono fun τ =>
        ENNReal.ofReal_le_ofReal (time_kernel_le hd ha hρ (τ - w))
    _ = ENNReal.ofReal (∫ τ, g τ) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
    _ = _ := by rw [hint]

theorem indicator_closedBall_sub (c x : Pos d) (ρ : ℝ) :
    (closedBall c ρ).indicator (1 : Pos d → ℝ≥0∞) x =
      (closedBall (0 : Pos d) ρ).indicator 1 (x + 0 - c) := by
  by_cases h : x ∈ closedBall c ρ
  · have h' : x + 0 - c ∈ closedBall (0 : Pos d) ρ := by
      rw [mem_closedBall, dist_eq_norm] at h ⊢; simpa using h
    rw [indicator_of_mem h, indicator_of_mem h']; rfl
  · have h' : x + 0 - c ∉ closedBall (0 : Pos d) ρ := by
      rw [mem_closedBall, dist_eq_norm] at h ⊢; simpa using h
    rw [indicator_of_notMem h, indicator_of_notMem h']

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- One hit at time `u`, weight `ω_t²`. -/
theorem single_hit (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ (c : Pos d) (ρ : ℝ), 0 ≤ ρ →
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          (closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) ≤ ENNReal.ofReal (C₁ * ρ ^ d) := by
  obtain ⟨Cw, hCw, hCwle⟩ := shearWeight_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Kc, hKc, hKcle⟩ := lintegral_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Msh, hMsh, hpos⟩ := lintegral_pos_shearWeight_le hd hw
  set V : ℝ := (volume (closedBall (0 : Pos d) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨Cw * (Kc.toReal * (Msh.toReal * V)) + 1, by positivity, fun u hu t ht c ρ hρ => ?_⟩
  set G : Phase d → ℝ≥0∞ := fun z =>
    (closedBall c ρ).indicator (1 : Pos d → ℝ≥0∞) z.1 * ENNReal.ofReal (shearWeight w u z) with hG
  have hGm : Measurable G :=
    ((measurable_one.indicator measurableSet_closedBall).comp measurable_fst).mul
      (measurable_shearWeight hw u)
  have hball : ∫⁻ x : Pos d, (closedBall c ρ).indicator (1 : Pos d → ℝ≥0∞) x =
      ENNReal.ofReal (ρ ^ d) * ENNReal.ofReal V := by
    rw [lintegral_indicator_one measurableSet_closedBall,
      Measure.addHaar_closedBall' (volume : Measure (Pos d)) c hρ, finrank_euclideanSpace_fin, hV,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  calc ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * (closedBall c ρ).indicator 1 ((flowAt Zf u t p).1)
      ≤ ∫⁻ p, ENNReal.ofReal Cw * G (flowAt Zf u t p) := lintegral_mono fun p => by
        simp only [hG]
        calc ENNReal.ofReal (shearWeight w t p) * (closedBall c ρ).indicator 1 ((flowAt Zf u t p).1)
            ≤ ENNReal.ofReal (Cw * shearWeight w u (flowAt Zf u t p)) *
                (closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (hCwle u hu t ht p)) le_rfl
          _ = _ := by rw [ENNReal.ofReal_mul hCw.le]; ring
    _ = ENNReal.ofReal Cw * ∫⁻ p, G (flowAt Zf u t p) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Cw * (Kc * ∫⁻ z, G z) := mul_le_mul' le_rfl (hKcle u hu t ht G hGm)
    _ ≤ ENNReal.ofReal Cw * (Kc * (Msh * (ENNReal.ofReal (ρ ^ d) * ENNReal.ofReal V))) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        rw [← hball]
        exact hpos u _ (measurable_one.indicator measurableSet_closedBall)
    _ = ENNReal.ofReal (Cw * (Kc.toReal * (Msh.toReal * (ρ ^ d * V)))) := by
        rw [ENNReal.ofReal_mul hCw.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (pow_nonneg hρ d),
          ENNReal.ofReal_toReal hKc, ENNReal.ofReal_toReal hMsh]
    _ ≤ ENNReal.ofReal ((Cw * (Kc.toReal * (Msh.toReal * V)) + 1) * ρ ^ d) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : Cw * (Kc.toReal * (Msh.toReal * (ρ ^ d * V))) =
            Cw * (Kc.toReal * (Msh.toReal * V)) * ρ ^ d := by ring
        rw [e]; nlinarith [pow_nonneg hρ d]

/-- Two hits at distinct times `u ≠ u'` of the same unshifted characteristic, weight `ω_t²`. -/
theorem double_hit (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ σ : ℝ, 0 < σ → σ ≤ τ₀ →
      ∀ u ∈ Icc (max (t - σ) 0) t, ∀ u' ∈ Icc (max (t - σ) 0) t, u ≠ u' →
      ∀ (c c' : Pos d) (ρ : ℝ), 0 ≤ ρ →
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          (closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) *
          (closedBall c' ρ).indicator 1 ((flowAt Zf u' t p).1) ≤
        ENNReal.ofReal (C₂ * ρ ^ (2 * d) / |u - u'| ^ d) := by
  obtain ⟨Cr, hCr, hrowL⟩ := LemFieldderAux.row_lip hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cv, hCv, hdq⟩ := dq_row hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Mw, hMw0, hMw⟩ := KineticRiesz.Impl.LaneB.Vacuum.weight_bounded hw
  obtain ⟨Kc, hKc, hcore⟩ := twohit_core d
  have hshear : ∀ t z, shearWeight w t z ≤ Mw := fun t z => hMw _
  refine ⟨min 1 (1 / (8 * (Cr + Cv + 1))), lt_min one_pos (by positivity), Mw * Kc + 1,
    by positivity, ?_⟩
  intro t ht σ hσ0 hστ u hu u' hu' huu c c' ρ hρ
  have hσ1 : σ ≤ 1 := hστ.trans (min_le_left _ _)
  have hσs : σ ≤ 1 / (8 * (Cr + Cv + 1)) := hστ.trans (min_le_right _ _)
  have hsm : (Cr + Cv + 1) * σ ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hσs; nlinarith
  have hu'T : u' ∈ Icc (0 : ℝ) T := ⟨(le_max_right _ _).trans hu'.1, hu'.2.trans ht.2⟩
  have hτ0 : 0 ≤ t - u' := by linarith [hu'.2]
  have hτσ : t - u' ≤ σ := by linarith [(le_max_left (t - σ) 0).trans hu'.1]
  have hrow : ∀ p p' : Phase d,
      ‖((flowAt Zf u' t p).1 - p.1 + (t - u') • p.2) - ((flowAt Zf u' t p').1 - p'.1 + (t - u') • p'.2)‖ ≤
        Cr * σ ^ 2 * ‖p - p'‖ := by
    intro p p'
    have e : ∀ z : Phase d, (flowAt Zf u' t z).1 - z.1 + (t - u') • z.2 =
        (flowAt Zf u' t z).1 - z.1 - (u' - t) • z.2 := fun z => by
      rw [show t - u' = -(u' - t) by ring, neg_smul, ← sub_eq_add_neg]
    rw [e, e]
    refine (hrowL u' hu'T t ht p p').trans ?_
    have : (u' - t) ^ 2 ≤ σ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hCr) (norm_nonneg _)
  have hcore' := hcore (σ := σ) (τ := t - u') (u := u) (u' := u') (Cr := Cr) (Cv := Cv) (a := 0) (b := 0)
    hσ0 hσ1 hτ0 hτσ huu hCr hCv (by nlinarith) (by nlinarith)
    (fun p => (flowAt Zf u t p).1) (fun p => (flowAt Zf u' t p).1) (fun _ => 0) (fun _ => 0) c c'
    hrow (fun p p' => hdq t ht σ u u' hu hu' p p') (fun p p' => by simp) (fun p p' => by simp) ρ hρ
  have hp : 0 < |u - u'| := abs_pos.2 (sub_ne_zero.2 huu)
  calc ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          (closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) *
          (closedBall c' ρ).indicator 1 ((flowAt Zf u' t p).1)
      ≤ ENNReal.ofReal Mw * ∫⁻ p, (closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) *
          (closedBall c' ρ).indicator 1 ((flowAt Zf u' t p).1) := weight_out (hshear t) _ _
    _ = ENNReal.ofReal Mw * ∫⁻ p, (closedBall (0 : Pos d) ρ).indicator 1 ((flowAt Zf u t p).1 + 0 - c) *
          (closedBall (0 : Pos d) ρ).indicator 1 ((flowAt Zf u' t p).1 + 0 - c') := by
        refine congrArg _ (lintegral_congr fun p => ?_)
        rw [indicator_closedBall_sub c _ ρ, indicator_closedBall_sub c' _ ρ]
    _ ≤ ENNReal.ofReal Mw * ENNReal.ofReal (Kc * ρ ^ (2 * d) / |u - u'| ^ d) := mul_le_mul' le_rfl hcore'
    _ = ENNReal.ofReal (Mw * Kc * ρ ^ (2 * d) / |u - u'| ^ d) := by
        rw [← ENNReal.ofReal_mul hMw0]; congr 1; ring
    _ ≤ ENNReal.ofReal ((Mw * Kc + 1) * ρ ^ (2 * d) / |u - u'| ^ d) := by
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
        nlinarith [pow_nonneg hρ (2 * d)]

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
