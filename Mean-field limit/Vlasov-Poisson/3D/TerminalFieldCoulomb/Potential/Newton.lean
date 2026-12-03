import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Potential.Polar

/-! Newton's shell theorem for radial lower integrals (potential-theory lane, P3):
for a measurable radial weight `R(‖y‖)` one has
`∫ R(‖y‖) ‖x - y‖⁻¹ dy = ∫ R(‖y‖) (‖x‖ ∨ ‖y‖)⁻¹ dy`.
The proof reduces by an isometry to `x = s e₃`, splits `ℝ³ = ℝ × ℝ²` (cylindrical
coordinates), uses polar coordinates in `ℝ²`, the substitution `r = √(z² + ρ²)` and an
explicit one-dimensional integration. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- The elementary `z`-integral behind the shell theorem. -/
theorem lintegral_inv_sqrt_Ioo {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫⁻ z in Ioo (-r) r, ENNReal.ofReal ((√(r ^ 2 + s ^ 2 - 2 * s * z))⁻¹) =
      ENNReal.ofReal ((r + s - |r - s|) / s) := by
  set F : ℝ → ℝ := fun z => -(1 / s) * √(r ^ 2 + s ^ 2 - 2 * s * z) with hF
  set f : ℝ → ℝ := fun z => (√(r ^ 2 + s ^ 2 - 2 * s * z))⁻¹ with hf
  have hw : ∀ z, z ≤ r → 0 ≤ r ^ 2 + s ^ 2 - 2 * s * z := by
    intro z hz
    nlinarith [sq_nonneg (r - s)]
  have hwpos : ∀ z, z < r → 0 < r ^ 2 + s ^ 2 - 2 * s * z := by
    intro z hz
    nlinarith [sq_nonneg (r - s)]
  have hcont : ContinuousOn F (Icc (-r) r) := by
    apply Continuous.continuousOn
    simp only [hF]
    fun_prop
  have hderiv : ∀ z ∈ Ioo (-r) r, HasDerivAt F (f z) z := by
    intro z hz
    have hz' : 0 < r ^ 2 + s ^ 2 - 2 * s * z := hwpos z hz.2
    have h1 : HasDerivAt (fun z => r ^ 2 + s ^ 2 - 2 * s * z) (-(2 * s)) z := by
      have := ((hasDerivAt_id z).const_mul (2 * s)).const_sub (r ^ 2 + s ^ 2)
      simpa using this
    have h2 := (h1.sqrt hz'.ne').const_mul (-(1 / s))
    convert h2 using 1
    simp only [hf]
    have hsq : 0 < √(r ^ 2 + s ^ 2 - 2 * s * z) := Real.sqrt_pos.mpr hz'
    field_simp
  have hnn : ∀ z ∈ Ioo (-r) r, 0 ≤ f z := fun z _ => by simp only [hf]; positivity
  have hint : IntegrableOn f (Ioc (-r) r) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  have hmain : ∫ z in (-r)..r, f z = F r - F (-r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hint)
  have hFr : F r - F (-r) = (r + s - |r - s|) / s := by
    simp only [hF]
    have e1 : r ^ 2 + s ^ 2 - 2 * s * r = (r - s) ^ 2 := by ring
    have e2 : r ^ 2 + s ^ 2 - 2 * s * (-r) = (r + s) ^ 2 := by ring
    rw [e1, e2, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < r + s)]
    field_simp
    ring
  have hnn2 : 0 ≤ᵐ[volume.restrict (Ioc (-r) r)] f := by
    filter_upwards with z using by simp only [hf, Pi.zero_apply]; positivity
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn2,
    ← intervalIntegral.integral_of_le (by linarith), hmain, hFr]

/-- The substitution `r = √(z² + ρ²)` on `(0, ∞)`. -/
theorem lintegral_subst_sqrt {R : ℝ → ℝ≥0∞} (s z : ℝ) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
        (R (√(z ^ 2 + ρ ^ 2)) * ENNReal.ofReal ((√((s - z) ^ 2 + ρ ^ 2))⁻¹)) =
      ∫⁻ r in Ioi |z|, ENNReal.ofReal r *
        (R r * ENNReal.ofReal ((√(r ^ 2 + s ^ 2 - 2 * s * z))⁻¹)) := by
  set f : ℝ → ℝ := fun ρ => √(z ^ 2 + ρ ^ 2) with hf
  set f' : ℝ → ℝ := fun ρ => ρ / √(z ^ 2 + ρ ^ 2) with hf'
  have himg : f '' Ioi 0 = Ioi |z| := by
    ext r
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      simp only [hf]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    · intro hr
      have hr0 : 0 ≤ |z| := abs_nonneg z
      refine ⟨√(r ^ 2 - z ^ 2), ?_, ?_⟩
      · apply Real.sqrt_pos.mpr
        have : |z| ^ 2 < r ^ 2 := by nlinarith
        rw [sq_abs] at this
        linarith
      · simp only [hf]
        have : 0 ≤ r ^ 2 - z ^ 2 := by
          have : |z| ^ 2 < r ^ 2 := by nlinarith
          rw [sq_abs] at this; linarith
        rw [Real.sq_sqrt this]
        have : z ^ 2 + (r ^ 2 - z ^ 2) = r ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
  have hder : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' ρ) (Ioi 0) ρ := by
    intro ρ hρ
    have hpos : 0 < z ^ 2 + ρ ^ 2 := by have : 0 < ρ := hρ; positivity
    have h1 : HasDerivAt (fun ρ : ℝ => z ^ 2 + ρ ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_pow 2 ρ).const_add (z ^ 2))
    have h2 := h1.sqrt hpos.ne'
    have : f' ρ = 2 * ρ / (2 * √(z ^ 2 + ρ ^ 2)) := by
      simp only [hf']
      have : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hpos
      field_simp
    rw [this]
    exact h2.hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := by
    intro a ha b hb hab
    simp only [hf] at hab
    have := congrArg (· ^ 2) hab
    simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ z ^ 2 + a ^ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ z ^ 2 + b ^ 2)] at this
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    nlinarith
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
    (fun r => ENNReal.ofReal r * (R r * ENNReal.ofReal ((√(r ^ 2 + s ^ 2 - 2 * s * z))⁻¹)))
  rw [himg] at key
  rw [key]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
  have hρ' : 0 < ρ := hρ
  have hpos : 0 < z ^ 2 + ρ ^ 2 := by positivity
  have hsq : 0 < √(z ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hpos
  simp only [hf, hf']
  have e : (√(z ^ 2 + ρ ^ 2)) ^ 2 + s ^ 2 - 2 * s * z = (s - z) ^ 2 + ρ ^ 2 := by
    rw [Real.sq_sqrt hpos.le]; ring
  rw [e, abs_of_pos (by positivity : 0 < ρ / √(z ^ 2 + ρ ^ 2))]
  have hsplit : ENNReal.ofReal ρ =
      ENNReal.ofReal (ρ / √(z ^ 2 + ρ ^ 2)) * ENNReal.ofReal √(z ^ 2 + ρ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hsq.ne']
  rw [hsplit]
  ring

theorem norm_sq_space (v : Space) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

theorem norm_sq_fin_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

theorem norm_space_eq_cyl (v : Space) :
    ‖v‖ = √((v 2) ^ 2 + ‖(WithLp.toLp 2 ![v 0, v 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
  rw [norm_sq_fin_two, ← Real.sqrt_sq (norm_nonneg v), norm_sq_space]
  congr 1
  ring

/-- The unit vector on the third axis. -/
noncomputable def axisVec : Space := EuclideanSpace.single 2 1

theorem norm_axisVec : ‖axisVec‖ = 1 := by simp [axisVec]

/-- Shell theorem for `x = s e₃`, `s > 0`, in the form of lower integrals. -/
theorem lintegral_newton_axis {R : ℝ → ℝ≥0∞} (hR : Measurable R) {s : ℝ} (hs : 0 < s) :
    ∫⁻ y : Space, R ‖y‖ * ENNReal.ofReal (‖s • axisVec - y‖⁻¹) =
      ∫⁻ y : Space, R ‖y‖ * ENNReal.ofReal ((max s ‖y‖)⁻¹) := by
  -- Step A: cylindrical coordinates
  set G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p =>
    R (√(p.1 ^ 2 + ‖p.2‖ ^ 2)) * ENNReal.ofReal ((√((s - p.1) ^ 2 + ‖p.2‖ ^ 2))⁻¹) with hG
  have hGm : Measurable G := by simp only [hG]; fun_prop
  have hptw : ∀ y : Space, R ‖y‖ * ENNReal.ofReal (‖s • axisVec - y‖⁻¹) =
      G (y 2, WithLp.toLp 2 ![y 0, y 1]) := by
    intro y
    simp only [hG]
    rw [norm_space_eq_cyl y, norm_space_eq_cyl (s • axisVec - y)]
    have h2 : (s • axisVec - y) 2 = s - y 2 := by simp [axisVec]
    have h0 : (s • axisVec - y) 0 = - y 0 := by simp [axisVec]
    have h1 : (s • axisVec - y) 1 = - y 1 := by simp [axisVec]
    rw [h2, h0, h1]
    have : ‖(WithLp.toLp 2 ![-y 0, -y 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ‖(WithLp.toLp 2 ![y 0, y 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
      rw [norm_sq_fin_two, norm_sq_fin_two]; ring
    rw [this]
  simp_rw [hptw]
  rw [lintegral_space_cyl hGm]
  -- Step B: polar coordinates in the plane
  have hB : ∀ z : ℝ, ∫⁻ w : EuclideanSpace ℝ (Fin 2), G (z, w) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi |z|, ENNReal.ofReal r *
        (R r * ENNReal.ofReal ((√(r ^ 2 + s ^ 2 - 2 * s * z))⁻¹)) := by
    intro z
    have := lintegral_fun_norm_fin_two (f := fun ρ : ℝ =>
      R (√(z ^ 2 + ρ ^ 2)) * ENNReal.ofReal ((√((s - z) ^ 2 + ρ ^ 2))⁻¹)) (by fun_prop)
    simp only [hG]
    rw [this, lintegral_subst_sqrt s z]
  simp_rw [hB]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step D: Tonelli
  set H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.2 *
    (R p.2 * ENNReal.ofReal ((√(p.2 ^ 2 + s ^ 2 - 2 * s * p.1))⁻¹)) with hH
  have hHm : Measurable H := by simp only [hH]; fun_prop
  set P : Set (ℝ × ℝ) := {p | |p.1| < p.2} with hP
  have hPm : MeasurableSet P := measurableSet_lt (by fun_prop) (by fun_prop)
  have hD1 : ∀ z : ℝ, ∫⁻ r in Ioi |z|, ENNReal.ofReal r *
        (R r * ENNReal.ofReal ((√(r ^ 2 + s ^ 2 - 2 * s * z))⁻¹)) =
      ∫⁻ r : ℝ, P.indicator H (z, r) := by
    intro z
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr (fun r => ?_)
    by_cases h : |z| < r
    · simp [Set.indicator, hP, hH, h]
    · simp [Set.indicator, hP, h]
  simp_rw [hD1]
  rw [lintegral_lintegral_swap (f := fun z r => P.indicator H (z, r))
    (hHm.indicator hPm).aemeasurable]
  -- Step E: the `z`-integral
  have hE : ∀ r : ℝ, ∫⁻ z : ℝ, P.indicator H (z, r) =
      (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal r *
        (R r * ENNReal.ofReal ((r + s - |r - s|) / s))) r := by
    intro r
    by_cases hr : 0 < r
    · have h1 : ∀ z : ℝ, P.indicator H (z, r) = (Ioo (-r) r).indicator
          (fun z => ENNReal.ofReal r * (R r *
            ENNReal.ofReal ((√(r ^ 2 + s ^ 2 - 2 * s * z))⁻¹))) z := by
        intro z
        by_cases h : z ∈ Ioo (-r) r
        · have : (z, r) ∈ P := by
            simp only [hP, mem_ofPred_eq]
            exact abs_lt.mpr h
          simp [Set.indicator, this, h, hH]
        · have : (z, r) ∉ P := by
            simp only [hP, mem_ofPred_eq]
            exact fun h' => h (abs_lt.mp h')
          simp [Set.indicator, this, h]
      simp_rw [h1]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop),
        lintegral_const_mul _ (by fun_prop), lintegral_inv_sqrt_Ioo hr hs]
      simp [Set.indicator, hr]
    · have h1 : ∀ z : ℝ, P.indicator H (z, r) = 0 := by
        intro z
        have : (z, r) ∉ P := by
          simp only [hP, mem_ofPred_eq]
          intro h'
          exact hr ((abs_nonneg z).trans_lt h')
        simp [Set.indicator, this]
      simp_rw [h1]
      simp [Set.indicator, hr]
  simp_rw [hE]
  rw [lintegral_indicator measurableSet_Ioi]
  -- the right-hand side
  have hRm : Measurable (fun r : ℝ => R r * ENNReal.ofReal ((max s r)⁻¹)) := by fun_prop
  rw [show (fun y : Space => R ‖y‖ * ENNReal.ofReal ((max s ‖y‖)⁻¹)) =
      fun y : Space => (fun r : ℝ => R r * ENNReal.ofReal ((max s r)⁻¹)) ‖y‖ from rfl,
    lintegral_fun_norm_space hRm]
  have e42 : ENNReal.ofReal (4 * Real.pi) = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [e42, mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal 2) _ ENNReal.ofReal_ne_top]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr' : 0 < r := hr
  have key : ENNReal.ofReal r * ENNReal.ofReal ((r + s - |r - s|) / s) =
      ENNReal.ofReal 2 * (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((max s r)⁻¹)) := by
    rw [← ENNReal.ofReal_mul hr'.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rcases le_total r s with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left h]
      field_simp
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right h]
      field_simp
      ring
  calc ENNReal.ofReal r * (R r * ENNReal.ofReal ((r + s - |r - s|) / s))
      = R r * (ENNReal.ofReal r * ENNReal.ofReal ((r + s - |r - s|) / s)) := by ring
    _ = R r * (ENNReal.ofReal 2 * (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((max s r)⁻¹))) := by
        rw [key]
    _ = _ := by ring

/-- **Newton's shell theorem** (lower-integral form): for a measurable radial weight `R(‖y‖)`,
`∫ R(‖y‖) ‖x - y‖⁻¹ dy = ∫ R(‖y‖) (‖x‖ ∨ ‖y‖)⁻¹ dy`, for every `x`. -/
theorem lintegral_newton {R : ℝ → ℝ≥0∞} (hR : Measurable R) (x : Space) :
    ∫⁻ y : Space, R ‖y‖ * ENNReal.ofReal (‖x - y‖⁻¹) =
      ∫⁻ y : Space, R ‖y‖ * ENNReal.ofReal ((max ‖x‖ ‖y‖)⁻¹) := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set w : Space := ‖x‖ • axisVec with hw
  have hwn : ‖w‖ = ‖x‖ := by simp [hw, norm_axisVec, norm_smul]
  let T : Space ≃ₗᵢ[ℝ] Space := Submodule.reflection (ℝ ∙ (x - w))ᗮ
  have hT : T x = w := Submodule.reflection_sub hwn.symm
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hf : Measurable (fun y : Space => R ‖y‖ * ENNReal.ofReal (‖w - y‖⁻¹)) := by fun_prop
  have h1 := hmp.lintegral_comp hf
  have hg : Measurable (fun y : Space => R ‖y‖ * ENNReal.ofReal ((max ‖w‖ ‖y‖)⁻¹)) := by
    fun_prop
  have h2 := hmp.lintegral_comp hg
  have e1 : ∀ y : Space, R ‖T y‖ * ENNReal.ofReal (‖w - T y‖⁻¹) =
      R ‖y‖ * ENNReal.ofReal (‖x - y‖⁻¹) := by
    intro y
    rw [← hT, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have e2 : ∀ y : Space, R ‖T y‖ * ENNReal.ofReal ((max ‖w‖ ‖T y‖)⁻¹) =
      R ‖y‖ * ENNReal.ofReal ((max ‖x‖ ‖y‖)⁻¹) := by
    intro y
    rw [LinearIsometryEquiv.norm_map, hwn]
  simp only [e1] at h1
  simp only [e2] at h2
  rw [h1, h2]
  have := lintegral_newton_axis hR hs
  rw [hwn]
  exact this

end TerminalFieldCoulomb.Potential
