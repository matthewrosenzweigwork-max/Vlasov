import Mathlib
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Glassey.Classical.Kernel
import TerminalFieldCoulomb.Potential.Polar

/-!
# Elementary integrals for the good/bad/ugly estimate

Glassey §4.4, (4.40) and (4.45)–(4.48) (supporting estimate `g_good_bad_ugly`, partial). Pure measure
theory; no solution is involved.

* `lintegral_phase`, `lintegral_phase'`: Tonelli on phase space `ℝ⁶ = ℝ³ × ℝ³`.
* `lintegral_ball_invSq`: `∫_{|y-x|<ρ} |x-y|⁻² dy = 4πρ` (bad set, (4.40)).
* `lintegral_annulus_inv_cube`: `∫_{a≤|w|≤b} |w|⁻³ dw = 4π ln(b/a)` (bad set, (4.40)).
* `lintegral_lorentz`: `∫_ℝ (L² + α²(r-r₀)²)⁻¹ dr = π/(αL)`.
* `exists_lower_bound_of_deriv`: a curve whose velocity stays within `|d|/4` of `d ≠ 0` satisfies
  `|Z(r)| ≥ (3/4)|d| |r - r₀|` on the window for some `r₀` (replaces (4.41)–(4.45)).
* `lintegral_min_invSq_le`: the ugly-set time integral (4.46)–(4.48):
  `∫_window min(|Z|⁻², L⁻²) dr ≤ 8π / (3 |d| L)`.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function Real
open scoped ENNReal NNReal

/-- Tonelli on phase space (position outside). -/
theorem lintegral_phase {G : Phase → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z = ∫⁻ x, ∫⁻ v, G (phase x v) := by
  have hmp := WithLp.volume_preserving_ofLp (U := Space) (V := Space)
  have hm : Measurable fun p : Space × Space => G (WithLp.toLp 2 p) :=
    hG.comp (WithLp.measurable_toLp 2 (Space × Space))
  have h1 := hmp.lintegral_comp hm
  simp only [WithLp.toLp_ofLp] at h1
  rw [h1, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  rfl

/-- Tonelli on phase space (velocity outside). -/
theorem lintegral_phase' {G : Phase → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z = ∫⁻ v, ∫⁻ x, G (phase x v) := by
  have hmp := WithLp.volume_preserving_ofLp (U := Space) (V := Space)
  have hm : Measurable fun p : Space × Space => G (WithLp.toLp 2 p) :=
    hG.comp (WithLp.measurable_toLp 2 (Space × Space))
  have h1 := hmp.lintegral_comp hm
  simp only [WithLp.toLp_ofLp] at h1
  rw [h1, Measure.volume_eq_prod, lintegral_prod_symm' _ hm]
  rfl

/-- `∫_{|y-x|<ρ} |x-y|⁻² dy = 4πρ`. -/
theorem lintegral_ball_invSq (x : Space) (ρ : ℝ) :
    ∫⁻ y, (ball x ρ).indicator (fun y => ENNReal.ofReal (invSq (x - y))) y =
      ENNReal.ofReal (4 * π * ρ) := by
  set f : ℝ → ℝ≥0∞ := fun r => if r < ρ then ENNReal.ofReal ((r ^ 2)⁻¹) else 0 with hfdef
  have e : (fun y => (ball x ρ).indicator (fun y => ENNReal.ofReal (invSq (x - y))) y) =
      fun y => f ‖x - y‖ := by
    funext y
    simp only [indicator, mem_ball, dist_eq_norm, invSq, hfdef]
    rw [← norm_neg (y - x), neg_sub]
  have hf : Measurable f := Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have h2 := lintegral_sub_left_eq_self (μ := (volume : Measure Space)) (fun w => f ‖w‖) x
  rw [e, h2, Potential.lintegral_fun_norm_space hf]
  have h3 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f r =
      ∫⁻ r in Ioi (0 : ℝ), (Iio ρ).indicator 1 r := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr0 : 0 < r := hr
    simp only [hfdef, indicator, mem_Iio, Pi.one_apply]
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    · simp
  rw [h3, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    show Iio ρ ∩ Ioi 0 = Ioo 0 ρ by ext; simp [and_comm], Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]

/-- `∫_{a ≤ |w| ≤ b} |w|⁻³ dw = 4π ln(b/a)`. -/
theorem lintegral_annulus_inv_cube {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ w : Space, (if a ≤ ‖w‖ ∧ ‖w‖ ≤ b then ENNReal.ofReal ((‖w‖ ^ 3)⁻¹) else 0) =
      ENNReal.ofReal (4 * π * log (b / a)) := by
  set f : ℝ → ℝ≥0∞ := fun r => if a ≤ r ∧ r ≤ b then ENNReal.ofReal ((r ^ 3)⁻¹) else 0 with hfdef
  have hf : Measurable f :=
    Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) (by fun_prop) measurable_const
  have e1 := Potential.lintegral_fun_norm_space hf
  simp only [hfdef] at e1
  rw [e1]
  have h3 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        (if a ≤ r ∧ r ≤ b then ENNReal.ofReal ((r ^ 3)⁻¹) else 0) =
      ∫⁻ r in Ioi (0 : ℝ), (Icc a b).indicator (fun r => ENNReal.ofReal r⁻¹) r := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr0 : 0 < r := hr
    simp only [indicator, mem_Icc]
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · simp
  have hsub : Icc a b ∩ Ioi 0 = Icc a b := inter_eq_left.2 fun r hr => lt_of_lt_of_le ha hr.1
  have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    (continuousOn_inv₀.mono fun r hr => (lt_of_lt_of_le ha hr.1).ne').integrableOn_Icc
  rw [h3, lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, hsub,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr =>
        inv_nonneg.2 (ha.le.trans hr.1))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), ← ENNReal.ofReal_mul (by positivity)]

/-- `∫_ℝ (L² + α²(r-r₀)²)⁻¹ dr = π/(αL)`. -/
theorem lintegral_lorentz {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (r₀ : ℝ) :
    ∫⁻ r, ENNReal.ofReal ((L ^ 2 + α ^ 2 * (r - r₀) ^ 2)⁻¹) = ENNReal.ofReal (π / (α * L)) := by
  have key : ∀ u : ℝ, (L ^ 2 + α ^ 2 * u ^ 2)⁻¹ = (L ^ 2)⁻¹ * (1 + (α / L * u) ^ 2)⁻¹ := by
    intro u
    rw [← mul_inv]
    congr 1
    field_simp
  have hi : Integrable fun u : ℝ => (L ^ 2 + α ^ 2 * u ^ 2)⁻¹ := by
    simp_rw [key]
    exact (integrable_inv_one_add_sq.comp_mul_left' (by positivity : α / L ≠ 0)).const_mul _
  have hval : ∫ u : ℝ, (L ^ 2 + α ^ 2 * u ^ 2)⁻¹ = π / (α * L) := by
    simp_rw [key]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹),
      integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (by positivity)]
    field_simp
  have h2 := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun u => ENNReal.ofReal ((L ^ 2 + α ^ 2 * u ^ 2)⁻¹)) r₀
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => by positivity),
    hval]

/-- Lower bound for a curve whose velocity stays within `|d|/4` of a fixed `d ≠ 0`
(replaces Glassey's (4.41)–(4.45)). -/
theorem exists_lower_bound_of_deriv {Z Zd : ℝ → Space} {a s : ℝ} (has : a ≤ s) {d : Space}
    (hd : d ≠ 0) (hZ : ∀ r, HasDerivAt Z (Zd r) r)
    (hZd : ∀ r ∈ Icc a s, ‖Zd r - d‖ ≤ ‖d‖ / 4) :
    ∃ r₀ : ℝ, ∀ r ∈ Icc a s, 3 / 4 * ‖d‖ * |r - r₀| ≤ ‖Z r‖ := by
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  set g : ℝ → ℝ := fun r => inner ℝ d (Z r) with hgdef
  have hg : ∀ r, HasDerivAt g (inner ℝ d (Zd r)) r := fun r => by
    have := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt r (hZ r)
    exact this
  set m := 3 / 4 * ‖d‖ ^ 2 with hm
  have hder : ∀ r ∈ Icc a s, m ≤ inner ℝ d (Zd r) := by
    intro r hr
    have h1 : inner ℝ d (Zd r) = ‖d‖ ^ 2 + inner ℝ d (Zd r - d) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h2 := neg_abs_le (inner ℝ d (Zd r - d))
    have h3 := abs_real_inner_le_norm d (Zd r - d)
    have h4 := mul_le_mul_of_nonneg_left (hZd r hr) hdn.le
    rw [h1]; nlinarith
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun r => (hg r).continuousAt
  have hmono : ∀ r ∈ Icc a s, ∀ r' ∈ Icc a s, r ≤ r' → m * (r' - r) ≤ g r' - g r :=
    (convex_Icc a s).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      (fun r _ => (hg r).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [interior_Icc] at hr
        rw [(hg r).deriv]
        exact hder r (Ioo_subset_Icc_self hr))
  have hgZ : ∀ r, |g r| ≤ ‖d‖ * ‖Z r‖ := fun r => abs_real_inner_le_norm d (Z r)
  -- it suffices to find `r₀` with `m |r - r₀| ≤ |g r|`
  suffices h : ∃ r₀ : ℝ, ∀ r ∈ Icc a s, m * |r - r₀| ≤ |g r| by
    obtain ⟨r₀, hr₀⟩ := h
    refine ⟨r₀, fun r hr => ?_⟩
    have h1 := (hr₀ r hr).trans (hgZ r)
    have h2 : ‖d‖ * (3 / 4 * ‖d‖ * |r - r₀|) ≤ ‖d‖ * ‖Z r‖ := by
      rw [hm] at h1; nlinarith
    exact le_of_mul_le_mul_left h2 hdn
  by_cases h1 : 0 ≤ g a
  · refine ⟨a, fun r hr => ?_⟩
    have := hmono a ⟨le_rfl, has⟩ r hr hr.1
    have : 0 ≤ m * (r - a) := mul_nonneg (by positivity) (sub_nonneg.2 hr.1)
    rw [abs_of_nonneg (sub_nonneg.2 hr.1)]
    rw [abs_of_nonneg (by linarith)]
    linarith
  by_cases h2 : g s ≤ 0
  · refine ⟨s, fun r hr => ?_⟩
    have := hmono r hr s ⟨has, le_rfl⟩ hr.2
    have : 0 ≤ m * (s - r) := mul_nonneg (by positivity) (sub_nonneg.2 hr.2)
    rw [abs_of_nonpos (sub_nonpos.2 hr.2)]
    rw [abs_of_nonpos (by linarith)]
    linarith
  push Not at h1 h2
  obtain ⟨r₀, hr₀, hgr₀⟩ := intermediate_value_Icc has hcont.continuousOn ⟨h1.le, h2.le⟩
  refine ⟨r₀, fun r hr => ?_⟩
  rcases le_total r₀ r with hrr | hrr
  · have := hmono r₀ hr₀ r hr hrr
    have : 0 ≤ m * (r - r₀) := mul_nonneg (by positivity) (sub_nonneg.2 hrr)
    rw [abs_of_nonneg (sub_nonneg.2 hrr), abs_of_nonneg (by linarith)]
    linarith
  · have := hmono r hr r₀ hr₀ hrr
    have : 0 ≤ m * (r₀ - r) := mul_nonneg (by positivity) (sub_nonneg.2 hrr)
    rw [abs_of_nonpos (sub_nonpos.2 hrr), abs_of_nonpos (by linarith)]
    linarith

/-- `min(A⁻¹, B⁻¹) ≤ 2 (B + u)⁻¹` for `B > 0`, `0 ≤ u ≤ A`. -/
theorem min_inv_le_two_mul_inv {A B u : ℝ} (hB : 0 < B) (hu : 0 ≤ u) (huA : u ≤ A) :
    min A⁻¹ B⁻¹ ≤ 2 * (B + u)⁻¹ := by
  have hBu : 0 < B + u := by linarith
  rcases le_total A B with h | h
  · refine (min_le_right _ _).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hBu, inv_mul_eq_div, div_le_iff₀ hB]
    linarith
  · have hA : 0 < A := lt_of_lt_of_le hB h
    refine (min_le_left _ _).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hBu, inv_mul_eq_div, div_le_iff₀ hA]
    linarith

/-- **Ugly-set time integral** ((4.46)–(4.48)). -/
theorem lintegral_min_invSq_le {Z Zd : ℝ → Space} {a s : ℝ} (has : a ≤ s) {d : Space}
    (hd : d ≠ 0) (hZ : ∀ r, HasDerivAt Z (Zd r) r)
    (hZd : ∀ r ∈ Icc a s, ‖Zd r - d‖ ≤ ‖d‖ / 4) {L : ℝ} (hL : 0 < L) :
    ∫⁻ r in Icc a s, ENNReal.ofReal (min (invSq (Z r)) ((L ^ 2)⁻¹)) ≤
      ENNReal.ofReal (8 * π / (3 * ‖d‖ * L)) := by
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  obtain ⟨r₀, hr₀⟩ := exists_lower_bound_of_deriv has hd hZ hZd
  set α := 3 / 4 * ‖d‖ with hα
  have hα0 : 0 < α := by positivity
  calc ∫⁻ r in Icc a s, ENNReal.ofReal (min (invSq (Z r)) ((L ^ 2)⁻¹))
      ≤ ∫⁻ r in Icc a s, ENNReal.ofReal 2 *
          ENNReal.ofReal ((L ^ 2 + α ^ 2 * (r - r₀) ^ 2)⁻¹) := by
        refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hr₀ r hr
        have h2 : α ^ 2 * (r - r₀) ^ 2 ≤ ‖Z r‖ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h1 2
          rwa [mul_pow, sq_abs] at this
        exact min_inv_le_two_mul_inv (by positivity) (by positivity) h2
    _ ≤ ∫⁻ r, ENNReal.ofReal 2 * ENNReal.ofReal ((L ^ 2 + α ^ 2 * (r - r₀) ^ 2)⁻¹) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (π / (α * L)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lorentz hα0 hL r₀]
    _ = ENNReal.ofReal (8 * π / (3 * ‖d‖ * L)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [hα]
        field_simp
        ring

end TerminalFieldCoulomb.Glassey
