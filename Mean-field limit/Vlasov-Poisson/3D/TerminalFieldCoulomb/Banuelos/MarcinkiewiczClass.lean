import TerminalFieldCoulomb.Banuelos.Marcinkiewicz

/-!
# Marcinkiewicz interpolation on a truncation-closed class (variant of `b_marcinkiewicz_interp`)

Same statement and proof as `marcinkiewicz_interpolation` (Bañuelos Thm 5.17, explicit constant),
but `T`'s sublinearity and weak-type hypotheses only range over functions `f` satisfying a
predicate `P` that is closed under the truncation split `f ↦ (f 1_{|f|>t}, f 1_{|f|≤t})`.
Needed because for a kernel `K ∈ L²` only, `K * f` need not exist for `f ∈ L^r`, `r > 2`.
The predicate is a hypothesis of the *interpolation lemma*, instantiated later by a concrete class
(e.g. `f ∈ L¹ ∩ L²`); no result is replaced by a hypothesis.
-/

namespace TerminalFieldCoulomb.Banuelos

open MeasureTheory Set Filter
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Marcinkiewicz interpolation (Bañuelos Thm 5.17) with explicit constant.**
`‖Tf‖_p ≤ (p (2A₁/(p-1) + (2A_r)^r/(r-p)))^{1/p} ‖f‖_p` for `1 < p < r`. -/
theorem marcinkiewicz_interpolation_class (P : (X → ℝ) → Prop)
    (hP : ∀ f, P f → ∀ t : ℝ, 0 < t →
      P (fun x => if t < |f x| then f x else 0) ∧ P (fun x => if t < |f x| then 0 else f x))
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (T : (X → ℝ) → Y → ℝ) (A₁ Ar p r : ℝ) (hA₁ : 0 ≤ A₁) (hAr : 0 ≤ Ar) (hp : 1 < p) (hpr : p < r)
    (hsub : ∀ f f₁ f₂ : X → ℝ, P f → P f₁ → P f₂ → (∀ x, f x = f₁ x + f₂ x) → MemLp f₁ 1 μ → MemLp f₂ (ENNReal.ofReal r) μ →
      ∀ᵐ y ∂ν, |T f y| ≤ |T f₁ y| + |T f₂ y|)
    (hw1 : ∀ f : X → ℝ, P f → MemLp f 1 μ → ∀ α > 0,
      ν {y | α < |T f y|} ≤ ENNReal.ofReal (A₁ / α) * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hwr : ∀ f : X → ℝ, P f → MemLp f (ENNReal.ofReal r) μ → ∀ α > 0,
      ν {y | α < |T f y|} ≤ ENNReal.ofReal ((Ar / α) ^ r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ)
    (f : X → ℝ) (hPf : P f) (hf : Measurable f) (hfp : MemLp f (ENNReal.ofReal p) μ) (hTf : AEMeasurable (T f) ν) :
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
    have hsub' := hsub f f1 f2 hPf (hP f hPf t ht).1 (hP f hPf t ht).2 hsplit h1 h2
    have hmono : ν {y | t < |T f y|} ≤ ν {y | t / 2 < |T f1 y|} + ν {y | t / 2 < |T f2 y|} := by
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [hsub'] with y hy hty
      by_contra hc
      simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hc hty
      linarith [hc.1, hc.2]
    have hq1 := hw1 f1 (hP f hPf t ht).1 h1 (t / 2) (half_pos ht)
    have hqr := hwr f2 (hP f hPf t ht).2 h2 (t / 2) (half_pos ht)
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
