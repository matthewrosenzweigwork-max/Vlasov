import TerminalFieldCoulomb.Banuelos.MarcinkiewiczCore

/-!
# Marcinkiewicz interpolation with explicit constant (supporting estimate `b_marcinkiewicz_interp`)

Source: `external:banuelos2020#Thm5.17` (Marcinkiewicz, `T` sublinear on `L¹ + L^r`, weak `(1,1)`
constant `A₁`, weak `(r,r)` constant `A_r`; for `1 < p < r`,
`‖Tf‖_p ≤ A(p) ‖f‖_p`, `A(p)^p = p (2A₁/(p-1) + 2^r A_r^r/(r-p))`).

Formalization decisions.

* `T : (X → ℝ) → Y → ℝ` acts on real-valued functions (the manuscript's kernels and functions are
  real). Sublinearity is the a.e. pointwise inequality `|T(f₁+f₂)| ≤ |Tf₁| + |Tf₂|` for
  `f₁ ∈ L¹`, `f₂ ∈ L^r`; the weak-type hypotheses are exactly
  `ν{|Tf| > α} ≤ (A₁/α) ‖f‖₁` and `ν{|Tf| > α} ≤ (A_r/α)^r ‖f‖_r^r`.
* `f` is measurable and `Tf` is a.e.-measurable (needed for the layer-cake formula).
* The constant is `A(p) = (p (2A₁/(p-1) + (2A_r)^r/(r-p)))^{1/p}`, i.e. `2^r A_r^r` for `(2A_r)^r`.
* **Recorded SOURCE_GAP (r = 2).** The factor `1/(r-p)` blows up as `p → r`; with `r = 2` (weak
  `(2,2)` from Plancherel) this constant is not uniform as `p → 2`. This theorem states the bound
  exactly for `1 < p < r`; uniformity near `p = r` is neither claimed nor available from this route.
-/

namespace TerminalFieldCoulomb.Banuelos

open MeasureTheory Set Filter
open scoped ENNReal

section Split
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem memLp_split_high (f : X → ℝ) (hf : Measurable f) (p : ℝ) (hp : 1 < p)
    (hfp : MemLp f (ENNReal.ofReal p) μ) (t : ℝ) (ht : 0 < t) :
    MemLp (fun x => if t < |f x| then f x else 0) 1 μ := by
  have hint : Integrable (fun x => ‖f x‖ ^ p) μ := by
    have := hfp.integrable_norm_rpow (by simp; linarith) (by simp)
    simpa [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ p)] using this
  rw [memLp_one_iff_integrable]
  refine Integrable.mono' (hint.const_mul ((t ^ (p - 1))⁻¹)) ?_ ?_
  · exact (hf.ite (measurableSet_lt measurable_const hf.abs) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    by_cases h : t < |f x|
    · simp only [h, ite_true, Real.norm_eq_abs]
      have h1 : t ^ (p - 1) ≤ |f x| ^ (p - 1) := Real.rpow_le_rpow ht.le h.le (by linarith)
      have hfx : 0 < |f x| := ht.trans h
      have h2 : |f x| ^ p = |f x| * |f x| ^ (p - 1) := by
        rw [← Real.rpow_one_add' hfx.le (by linarith)]; congr 1; ring
      have hpos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
      rw [h2, ← div_eq_inv_mul, le_div_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left h1 hfx.le
    · simp [h]; positivity

theorem memLp_split_low (f : X → ℝ) (hf : Measurable f) (p r : ℝ) (hp : 1 < p) (hpr : p < r)
    (hfp : MemLp f (ENNReal.ofReal p) μ) (t : ℝ) (ht : 0 < t) :
    MemLp (fun x => if t < |f x| then 0 else f x) (ENNReal.ofReal r) μ := by
  have hint : Integrable (fun x => ‖f x‖ ^ p) μ := by
    have := hfp.integrable_norm_rpow (by simp; linarith) (by simp)
    simpa [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ p)] using this
  have hmm : Measurable (fun x => if t < |f x| then (0:ℝ) else f x) :=
    Measurable.ite (measurableSet_lt measurable_const hf.abs) measurable_const hf
  rw [← integrable_norm_rpow_iff hmm.aestronglyMeasurable (by simp; linarith) (by simp)]
  rw [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ r)]
  refine Integrable.mono' (hint.const_mul (t ^ (r - p))) (hmm.norm.pow_const _).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  by_cases h : t < |f x|
  · simp only [h, ite_true, norm_zero]
    rw [Real.zero_rpow (by linarith)]; simp only [norm_zero]; positivity
  · simp only [h, ite_false, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have h' : |f x| ≤ t := not_lt.1 h
    have h1 : |f x| ^ (r - p) ≤ t ^ (r - p) := Real.rpow_le_rpow (abs_nonneg _) h' (by linarith)
    have h2 : |f x| ^ r = |f x| ^ p * |f x| ^ (r - p) := by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]; congr 1; ring
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

end Split

theorem eLpNorm_real_eq_lintegral {Z : Type*} [MeasurableSpace Z] {p : ℝ} (hp : 1 < p)
    (m : Measure Z) (h : Z → ℝ) (hh : AEStronglyMeasurable h m) :
    eLpNorm h (ENNReal.ofReal p) m = (∫⁻ z, ENNReal.ofReal (|h z| ^ p) ∂m) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have e : ∀ z, ‖h z‖ₑ ^ p = ENNReal.ofReal (|h z| ^ p) := fun z => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) (by simp) hh, ENNReal.toReal_ofReal hp0.le]
  simp_rw [e]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Marcinkiewicz interpolation (Bañuelos Thm 5.17) with explicit constant.**
`‖Tf‖_p ≤ (p (2A₁/(p-1) + (2A_r)^r/(r-p)))^{1/p} ‖f‖_p` for `1 < p < r`. -/
theorem marcinkiewicz_interpolation (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (T : (X → ℝ) → Y → ℝ) (A₁ Ar p r : ℝ) (hA₁ : 0 ≤ A₁) (hAr : 0 ≤ Ar) (hp : 1 < p) (hpr : p < r)
    (hsub : ∀ f f₁ f₂ : X → ℝ, (∀ x, f x = f₁ x + f₂ x) → MemLp f₁ 1 μ → MemLp f₂ (ENNReal.ofReal r) μ →
      ∀ᵐ y ∂ν, |T f y| ≤ |T f₁ y| + |T f₂ y|)
    (hw1 : ∀ f : X → ℝ, MemLp f 1 μ → ∀ α > 0,
      ν {y | α < |T f y|} ≤ ENNReal.ofReal (A₁ / α) * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hwr : ∀ f : X → ℝ, MemLp f (ENNReal.ofReal r) μ → ∀ α > 0,
      ν {y | α < |T f y|} ≤ ENNReal.ofReal ((Ar / α) ^ r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ)
    (f : X → ℝ) (hf : Measurable f) (hfp : MemLp f (ENNReal.ofReal p) μ) (hTf : AEMeasurable (T f) ν) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal ((p * (2 * A₁ / (p - 1) + (2 * Ar) ^ r / (r - p))) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hrp : 0 < r - p := by linarith
  set g : X → ℝ := fun x => |f x| with hg
  have hgm : Measurable g := hf.abs
  have hg0 : ∀ x, 0 ≤ g x := fun x => abs_nonneg _
  set C : ℝ := 2 * A₁ / (p - 1) + (2 * Ar) ^ r / (r - p) with hCdef
  have hC : 0 ≤ C := by positivity
  have hM : ∀ t > 0, ν {y | t < |T f y|} ≤ ENNReal.ofReal (2 * A₁ * t⁻¹) *
        (∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ) +
      ENNReal.ofReal ((2 * Ar) ^ r * t ^ (-r)) *
        (∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ r)) t ∂μ) := by
    intro t ht
    set f1 : X → ℝ := fun x => if t < |f x| then f x else 0 with hf1
    set f2 : X → ℝ := fun x => if t < |f x| then 0 else f x with hf2
    have h1 : MemLp f1 1 μ := memLp_split_high μ f hf p hp hfp t ht
    have h2 : MemLp f2 (ENNReal.ofReal r) μ := memLp_split_low μ f hf p r hp hpr hfp t ht
    have hsplit : ∀ x, f x = f1 x + f2 x := by
      intro x; by_cases h : t < |f x| <;> simp [hf1, hf2, h]
    have hsub' := hsub f f1 f2 hsplit h1 h2
    have hmono : ν {y | t < |T f y|} ≤ ν {y | t / 2 < |T f1 y|} + ν {y | t / 2 < |T f2 y|} := by
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [hsub'] with y hy hty
      by_contra hc
      simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hc hty
      linarith [hc.1, hc.2]
    have hq1 := hw1 f1 h1 (t / 2) (half_pos ht)
    have hqr := hwr f2 h2 (t / 2) (half_pos ht)
    have eL : ∫⁻ x, ‖f1 x‖ₑ ∂μ = ∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ := by
      refine lintegral_congr fun x => ?_
      by_cases h : t < |f x| <;> simp [hf1, hg, indicator, h, Real.enorm_eq_ofReal_abs]
    have eH : ∫⁻ x, ‖f2 x‖ₑ ^ r ∂μ = ∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ r)) t ∂μ := by
      refine lintegral_congr fun x => ?_
      by_cases h : t < |f x|
      · have h' : ¬ (|f x| ≤ t) := not_le.2 h
        simp [hf2, hg, indicator, h, h', ENNReal.zero_rpow_of_pos hr0]
      · have h' : |f x| ≤ t := not_lt.1 h
        simp [hf2, hg, indicator, h, h', Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
    have c1 : A₁ / (t / 2) = 2 * A₁ * t⁻¹ := by field_simp
    have c2 : (Ar / (t / 2)) ^ r = (2 * Ar) ^ r * t ^ (-r) := by
      have : Ar / (t / 2) = (2 * Ar) * t⁻¹ := by field_simp
      rw [this, Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg ht.le, Real.inv_rpow ht.le]
    rw [c1, eL] at hq1
    rw [c2, eH] at hqr
    exact hmono.trans (add_le_add hq1 hqr)
  have hcore := marcinkiewicz_integrate μ g hgm hg0 A₁ Ar p r hA₁ hAr hp hpr (fun t => ν {y | t < |T f y|}) hM
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul ν (f := fun y => |T f y|)
    (Eventually.of_forall fun y => abs_nonneg _) (by simpa [← Real.norm_eq_abs] using hTf.norm) hp0
  have hle : ∫⁻ y, ENNReal.ofReal (|T f y| ^ p) ∂ν ≤
      ENNReal.ofReal (p * C) * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ := by
    rw [hlc, ENNReal.ofReal_mul hp0.le, mul_assoc]
    exact mul_le_mul' le_rfl hcore
  rw [eLpNorm_real_eq_lintegral hp ν (T f) hTf.aestronglyMeasurable,
    eLpNorm_real_eq_lintegral hp μ f hf.aestronglyMeasurable]
  calc (∫⁻ y, ENNReal.ofReal (|T f y| ^ p) ∂ν) ^ (1 / p)
      ≤ (ENNReal.ofReal (p * C) * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = ENNReal.ofReal (p * C) ^ (1 / p) * (∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

end TerminalFieldCoulomb.Banuelos
