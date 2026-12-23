module

public import KineticRiesz.Shared.Vlasov
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Prod

/-!
# A:kernelGradBound (S3.A.kernelGradBound; source l.3244-3252 with `ε = 1`)

Route: split `K` at the unit ball; near part via `integrableOn_ball_of_norm_le_rpow` (`1 + s < d`
from eq:range), far part via `‖K‖ ≤ C_K` and `‖w‖₁`; the velocity integral of the sheared weight is
bounded uniformly using `w(y,v) ≤ e^{C} w(y',v)` for `|y - y'| ≤ 1` (eq:weight, l.8642).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- `1 + s < d` under eq:range. -/
theorem one_add_lt_of_eqRange {d : ℕ} {s : ℝ} (hr : EqRange d s) : 1 + s < (d : ℝ) := by
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h5, h⟩
  · have h22 := Real.sq_sqrt (show (0 : ℝ) ≤ 22 by norm_num)
    have : (4 : ℝ) < Real.sqrt 22 := by nlinarith [Real.sqrt_nonneg 22]
    push_cast; linarith
  · push_cast; norm_num at h ⊢; linarith
  · push_cast; norm_num at h ⊢; linarith
  · have : (5 : ℝ) ≤ d := by exact_mod_cast h5
    linarith

/-- eq:weight gives `w(y,v) ≤ e^{C} w(y',v)` when `‖y - y'‖ ≤ 1` (l.8642). -/
theorem weight_le_exp_mul {d : ℕ} {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ, ∀ y y' v : Pos d, ‖y - y'‖ ≤ 1 → w (y, v) ≤ Real.exp C * w (y', v) := by
  obtain ⟨hpos, hC2, ⟨C, hC⟩, -⟩ := hw
  have hdiff : Differentiable ℝ w := hC2.differentiable (by norm_num)
  have hg : ∀ z, DifferentiableAt ℝ (fun z => Real.log (w z)) z := fun z =>
    (hdiff z).log (hpos z).ne'
  have hgb : ∀ z, ‖fderiv ℝ (fun z => Real.log (w z)) z‖ ≤ C := by
    intro z
    have h1 : fderiv ℝ (fun z => Real.log (w z)) z = (w z)⁻¹ • fderiv ℝ w z :=
      ((hdiff z).hasFDerivAt.log (hpos z).ne').fderiv
    rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos z)]
    have h2 : ‖fderiv ℝ w z‖ ≤ C * w z :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC z)
    rw [inv_mul_le_iff₀ (hpos z)]
    linarith
  refine ⟨C, fun y y' v hyy => ?_⟩
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg z) (fun z _ => hgb z)
    (mem_univ ((y', v) : Phase d)) (mem_univ ((y, v) : Phase d))
  have hn : ‖((y, v) : Phase d) - (y', v)‖ = ‖y - y'‖ := by
    simp [Prod.norm_def]
  rw [hn] at hmv
  have hC0 : 0 ≤ C := by
    have := hgb (y, v); exact le_trans (norm_nonneg _) this
  have hlog : Real.log (w (y, v)) ≤ Real.log (w (y', v)) + C := by
    have := le_abs_self (Real.log (w (y, v)) - Real.log (w (y', v)))
    rw [← Real.norm_eq_abs] at this
    nlinarith
  calc w (y, v) = Real.exp (Real.log (w (y, v))) := (Real.exp_log (hpos _)).symm
    _ ≤ Real.exp (Real.log (w (y', v)) + C) := Real.exp_le_exp.mpr hlog
    _ = Real.exp C * w (y', v) := by rw [Real.exp_add, Real.exp_log (hpos _), mul_comm]

/-- Uniform bound on the velocity integral of the sheared weight: for every `a` and `x'`,
`∫ w(x' - a v, v) dv ≤ e^C |B_1|⁻¹ ∫∫ w`. -/
theorem lintegral_shear_le {d : ℕ} (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (a : ℝ) (x' : Pos d),
      ∫⁻ v : Pos d, ENNReal.ofReal (w (x' - a • v, v)) ≤ M := by
  obtain ⟨C, hC⟩ := weight_le_exp_mul hw
  obtain ⟨hpos, hC2, -, hint⟩ := hw
  have hcont : Continuous w := hC2.continuous
  set β : ℝ≥0∞ := volume (ball (0 : Pos d) 1)
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hβ0 : β ≠ 0 := (measure_ball_pos volume (0 : Pos d) one_pos).ne'
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  set I : Pos d → ℝ≥0∞ := fun v => ∫⁻ y : Pos d, ENNReal.ofReal (w (y, v))
  -- total mass
  have hwint : Integrable w := by
    refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
    nlinarith [hpos z, sq_nonneg ‖z.2‖]
  have htot : ∫⁻ v, I v ≠ ∞ := by
    have hmeas : Measurable fun z : Phase d => ENNReal.ofReal (w z) :=
      ENNReal.measurable_ofReal.comp hcont.measurable
    have h1 : ∫⁻ z : Phase d, ENNReal.ofReal (w z) = ∫⁻ v, I v := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_symm' _ hmeas
    rw [← h1]
    have := hwint.2
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) this)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (hpos z)]
  refine ⟨ENNReal.ofReal (Real.exp C) * β⁻¹ * ∫⁻ v, I v,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hβ0)) htot,
    fun a x' => ?_⟩
  have hpt : ∀ y0 v : Pos d, ENNReal.ofReal (w (y0, v)) ≤ ENNReal.ofReal (Real.exp C) * β⁻¹ * I v := by
    intro y0 v
    have hball : ENNReal.ofReal (w (y0, v)) * β ≤ ENNReal.ofReal (Real.exp C) * I v := by
      calc ENNReal.ofReal (w (y0, v)) * β
          = ∫⁻ _ in ball y0 1, ENNReal.ofReal (w (y0, v)) := by
            rw [setLIntegral_const, Measure.addHaar_ball_center]
        _ ≤ ∫⁻ y in ball y0 1, ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (w (y, v)) := by
            refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
            refine ENNReal.ofReal_le_ofReal (hC y0 y v ?_)
            rw [mem_ball, dist_eq_norm] at hy
            rw [norm_sub_rev]; exact hy.le
        _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (w (y, v)) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (Real.exp C) * I v := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc ENNReal.ofReal (w (y0, v)) ≤ ENNReal.ofReal (Real.exp C) * I v / β :=
          (ENNReal.le_div_iff_mul_le (Or.inl hβ0) (Or.inl hβt)).mpr hball
      _ = ENNReal.ofReal (Real.exp C) * β⁻¹ * I v := by rw [div_eq_mul_inv, mul_right_comm]
  calc ∫⁻ v, ENNReal.ofReal (w (x' - a • v, v))
      ≤ ∫⁻ v, ENNReal.ofReal (Real.exp C) * β⁻¹ * I v := lintegral_mono fun v => hpt _ v
    _ = ENNReal.ofReal (Real.exp C) * β⁻¹ * ∫⁻ v, I v :=
        lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hβ0))

/-- Near part of the kernel: `∫_{B_1} ‖K‖ < ∞` (eq:K with `j = 0`, `1 + s < d`). -/
theorem lintegral_ball_kernel_lt_top {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K) (hr : EqRange d s) :
    ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ < ∞ := by
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hmeas : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfin : Module.finrank ℝ (Pos d) = d := finrank_euclideanSpace_fin
  have hint : IntegrableOn K (ball (0 : Pos d) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := CK) (α := 1 + s) (by rw [hfin]; omega)
      (by rw [hfin]; exact one_add_lt_of_eqRange hr) ?_ hmeas.aestronglyMeasurable
    have hne : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball] with y hy0 hy
    have h0 := (hKb 0 (by norm_num)).1 y (norm_pos_iff.mpr hy0)
      (by rw [mem_ball_zero_iff] at hy; exact hy.le)
    rw [norm_iteratedFDeriv_zero] at h0
    simpa using h0
  exact hint.2

/-- Near part of the kernel under `s < d - 1` (the binder of `vlasovSolOn_existsUnique`): `∫_{B_1} ‖K‖ < ∞` (eq:K with `j = 0`, `1 + s < d`). -/
theorem lintegral_ball_kernel_lt_top_of_lt {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) :
    ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ < ∞ := by
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hmeas : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfin : Module.finrank ℝ (Pos d) = d := finrank_euclideanSpace_fin
  have hint : IntegrableOn K (ball (0 : Pos d) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := CK) (α := 1 + s) (by rw [hfin]; omega)
      (by rw [hfin]; linarith) ?_ hmeas.aestronglyMeasurable
    have hne : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball] with y hy0 hy
    have h0 := (hKb 0 (by norm_num)).1 y (norm_pos_iff.mpr hy0)
      (by rw [mem_ball_zero_iff] at hy; exact hy.le)
    rw [norm_iteratedFDeriv_zero] at h0
    simpa using h0
  exact hint.2

/-- `∫∫ w < ∞` in the order `v` outer, `y` inner (eq:weight). -/
theorem lintegral_weight_ne_top {d : ℕ} {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∫⁻ v : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal (w (y, v)) ≠ ∞ := by
  obtain ⟨hpos, hC2, -, hint⟩ := hw
  have hcont : Continuous w := hC2.continuous
  have hwint : Integrable w := by
    refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
    nlinarith [hpos z, sq_nonneg ‖z.2‖]
  have hmeas : Measurable fun z : Phase d => ENNReal.ofReal (w z) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have h1 : ∫⁻ z : Phase d, ENNReal.ofReal (w z) =
      ∫⁻ v : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal (w (y, v)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_symm' _ hmeas
  rw [← h1]
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) hwint.2)
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (hpos z)]

/-- Core estimate: `sup_{a, x} ∫ |K(x' - x)| w_a(x', v) dx' dv < ∞`. -/
theorem kernel_weight_bound {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (a : ℝ) (x : Pos d),
      ∫⁻ z : Phase d, ‖K (z.1 - x)‖ₑ * ENNReal.ofReal (w (z.1 - a • z.2, z.2)) ≤ B := by
  obtain ⟨M, hMt, hM⟩ := lintegral_shear_le hd hw
  have hA := lintegral_ball_kernel_lt_top hd hK2 hKb hr
  have hWt := lintegral_weight_ne_top hw
  obtain ⟨hpos, hC2, -, -⟩ := hw
  have hcont : Continuous w := hC2.continuous
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  set A : ℝ≥0∞ := ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ
  set Wt : ℝ≥0∞ := ∫⁻ v : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal (w (y, v))
  set CK' : ℝ≥0∞ := ENNReal.ofReal CK
  set ind : Pos d → ℝ≥0∞ := (ball (0 : Pos d) 1).indicator fun y => ‖K y‖ₑ
  have hind : Measurable ind := (hKm.enorm).indicator measurableSet_ball
  refine ⟨A * M + CK' * Wt, ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hA.ne hMt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt⟩, fun a x => ?_⟩
  set W : Pos d → Pos d → ℝ≥0∞ := fun x' v => ENNReal.ofReal (w (x' - a • v, v))
  have hWm : Measurable (Function.uncurry W) :=
    ENNReal.measurable_ofReal.comp (hcont.comp (by fun_prop)).measurable
  have hWm' : ∀ x', Measurable (W x') := fun x' => hWm.comp measurable_prodMk_left
  have hk : ∀ y : Pos d, ‖K y‖ₑ ≤ ind y + CK' := by
    intro y
    by_cases hy : y ∈ ball (0 : Pos d) 1
    · rw [show ind y = ‖K y‖ₑ from indicator_of_mem hy _]; exact le_self_add
    · rw [show ind y = 0 from indicator_of_notMem hy _, zero_add]
      have h1 : 1 ≤ ‖y‖ := by rw [mem_ball_zero_iff, not_lt] at hy; exact hy
      have h0 := (hKb 0 (by norm_num)).2 y h1
      rw [norm_iteratedFDeriv_zero] at h0
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h0
  calc ∫⁻ z : Phase d, ‖K (z.1 - x)‖ₑ * ENNReal.ofReal (w (z.1 - a • z.2, z.2))
      ≤ ∫⁻ z : Phase d, (ind (z.1 - x) + CK') * W z.1 z.2 :=
        lintegral_mono fun z => mul_le_mul' (hk _) le_rfl
    _ ≤ ∫⁻ x' : Pos d, ∫⁻ v : Pos d, (ind (x' - x) + CK') * W x' v := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_le (fun z : Pos d × Pos d => (ind (z.1 - x) + CK') * W z.1 z.2)
    _ = ∫⁻ x' : Pos d, (ind (x' - x) + CK') * ∫⁻ v, W x' v := by
        refine lintegral_congr fun x' => ?_
        rw [lintegral_const_mul _ (hWm' x')]
    _ = (∫⁻ x' : Pos d, ind (x' - x) * ∫⁻ v, W x' v) +
          ∫⁻ x' : Pos d, CK' * ∫⁻ v, W x' v := by
        have hm : Measurable fun x' : Pos d => ind (x' - x) * ∫⁻ v, W x' v :=
          (hind.comp (measurable_id.sub_const x)).mul
            (Measurable.lintegral_prod_right' (ν := (volume : Measure (Pos d))) hWm)
        simp_rw [add_mul]
        exact lintegral_add_left hm _
    _ ≤ (∫⁻ x' : Pos d, ind (x' - x) * M) + CK' * Wt := by
        refine add_le_add ?_ ?_
        · exact lintegral_mono fun x' => mul_le_mul_right (hM a x') _
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          rw [lintegral_lintegral_swap hWm.aemeasurable]
          exact le_of_eq (lintegral_congr fun v =>
            lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (w (y, v))) (a • v))
    _ = A * M + CK' * Wt := by
        rw [lintegral_mul_const' _ _ hMt, lintegral_sub_right_eq_self ind x,
          lintegral_indicator measurableSet_ball]

/-- From a (possibly a.e.) pointwise bound `g ≤ C₀ w_a`, the kernel integral of `g` is bounded
uniformly in `a ∈ [0,T]` and `x`. -/
theorem kernel_bound_of_ae_le {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ}
    (g : ℝ → Phase d → ℝ≥0∞) (C0 : ℝ)
    (hg : ∀ a ∈ Icc (0 : ℝ) T, ∀ᵐ z : Phase d, g a z ≤ ENNReal.ofReal (C0 * shearWeight w a z)) :
    ∃ C : ℝ≥0, ∀ a ∈ Icc (0 : ℝ) T, ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * g a z' ≤ C := by
  obtain ⟨B, hB, hKW⟩ := kernel_weight_bound hd hK2 hKb hr hw
  have hpos := hw.1
  have hcB : ENNReal.ofReal C0 * B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  refine ⟨(ENNReal.ofReal C0 * B).toNNReal, fun a ha x => ?_⟩
  rw [ENNReal.coe_toNNReal hcB]
  calc ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * g a z'
      ≤ ∫⁻ z' : Phase d, ENNReal.ofReal C0 *
          (‖K (z'.1 - x)‖ₑ * ENNReal.ofReal (w (z'.1 - a • z'.2, z'.2))) := by
        refine lintegral_mono_ae ((hg a ha).mono fun z hz => ?_)
        have h1 : ENNReal.ofReal (C0 * shearWeight w a z) =
            ENNReal.ofReal C0 * ENNReal.ofReal (w (z.1 - a • z.2, z.2)) :=
          ENNReal.ofReal_mul' (hpos _).le
        calc ‖K (z.1 - x)‖ₑ * g a z ≤ ‖K (z.1 - x)‖ₑ * ENNReal.ofReal (C0 * shearWeight w a z) :=
              mul_le_mul' le_rfl hz
          _ = _ := by rw [h1]; ring
    _ = ENNReal.ofReal C0 * ∫⁻ z' : Phase d,
          ‖K (z'.1 - x)‖ₑ * ENNReal.ofReal (w (z'.1 - a • z'.2, z'.2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C0 * B := mul_le_mul' le_rfl (hKW a x)

/-- A:kernelGradBound (S3.A.kernelGradBound; l.3244-3252 with `ε = 1`, `G = ∇_v f_a`, here with
the full phase gradient, which dominates `∇_v f_a`). Lower integral, so no Bochner junk (R-4). -/
theorem kernelGradBound {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ≥0, ∀ a ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (f a) z'‖ₑ ≤ C := by
  obtain ⟨C0, hC0⟩ := hsol.weighted
  exact kernel_bound_of_ae_le hd hK2 hKb hr hw (fun a z => ‖fderiv ℝ (f a) z‖ₑ) C0
    fun a ha => Filter.Eventually.of_forall fun z => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ((hC0 a ha).2.1 z)

/-- A:kernelHessBound (third candidate, G note (1)): l.3244-3252 with `ε = 1` and
`G = ∂_{x_i}(g ∇_v f_a)`, second-derivative part: the a.e. Hessian of the class (l.3231-3236). -/
theorem kernelHessBound {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ≥0, ∀ a ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ (f a)) z'‖ₑ ≤ C := by
  obtain ⟨C0, hC0⟩ := hsol.weighted
  exact kernel_bound_of_ae_le hd hK2 hKb hr hw (fun a z => ‖fderiv ℝ (fderiv ℝ (f a)) z‖ₑ) C0
    fun a ha => ((hC0 a ha).2.2).mono fun z hz => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hz

/-- `kernel_weight_bound` with only the properties of `K` the proof uses. -/
theorem kernel_weight_bound_gen {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d} (hKm : Measurable K)
    (hA : ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ < ∞) {CK : ℝ}
    (hfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K y‖ ≤ CK) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (a : ℝ) (x : Pos d),
      ∫⁻ z : Phase d, ‖K (z.1 - x)‖ₑ * ENNReal.ofReal (w (z.1 - a • z.2, z.2)) ≤ B := by
  obtain ⟨M, hMt, hM⟩ := lintegral_shear_le hd hw
  have hWt := lintegral_weight_ne_top hw
  obtain ⟨hpos, hC2, -, -⟩ := hw
  have hcont : Continuous w := hC2.continuous
  set A : ℝ≥0∞ := ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ
  set Wt : ℝ≥0∞ := ∫⁻ v : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal (w (y, v))
  set CK' : ℝ≥0∞ := ENNReal.ofReal CK
  set ind : Pos d → ℝ≥0∞ := (ball (0 : Pos d) 1).indicator fun y => ‖K y‖ₑ
  have hind : Measurable ind := (hKm.enorm).indicator measurableSet_ball
  refine ⟨A * M + CK' * Wt, ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hA.ne hMt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt⟩, fun a x => ?_⟩
  set W : Pos d → Pos d → ℝ≥0∞ := fun x' v => ENNReal.ofReal (w (x' - a • v, v))
  have hWm : Measurable (Function.uncurry W) :=
    ENNReal.measurable_ofReal.comp (hcont.comp (by fun_prop)).measurable
  have hWm' : ∀ x', Measurable (W x') := fun x' => hWm.comp measurable_prodMk_left
  have hk : ∀ y : Pos d, ‖K y‖ₑ ≤ ind y + CK' := by
    intro y
    by_cases hy : y ∈ ball (0 : Pos d) 1
    · rw [show ind y = ‖K y‖ₑ from indicator_of_mem hy _]; exact le_self_add
    · rw [show ind y = 0 from indicator_of_notMem hy _, zero_add]
      have h1 : 1 ≤ ‖y‖ := by rw [mem_ball_zero_iff, not_lt] at hy; exact hy
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfar y h1)
  calc ∫⁻ z : Phase d, ‖K (z.1 - x)‖ₑ * ENNReal.ofReal (w (z.1 - a • z.2, z.2))
      ≤ ∫⁻ z : Phase d, (ind (z.1 - x) + CK') * W z.1 z.2 :=
        lintegral_mono fun z => mul_le_mul' (hk _) le_rfl
    _ ≤ ∫⁻ x' : Pos d, ∫⁻ v : Pos d, (ind (x' - x) + CK') * W x' v := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_le (fun z : Pos d × Pos d => (ind (z.1 - x) + CK') * W z.1 z.2)
    _ = ∫⁻ x' : Pos d, (ind (x' - x) + CK') * ∫⁻ v, W x' v := by
        refine lintegral_congr fun x' => ?_
        rw [lintegral_const_mul _ (hWm' x')]
    _ = (∫⁻ x' : Pos d, ind (x' - x) * ∫⁻ v, W x' v) +
          ∫⁻ x' : Pos d, CK' * ∫⁻ v, W x' v := by
        have hm : Measurable fun x' : Pos d => ind (x' - x) * ∫⁻ v, W x' v :=
          (hind.comp (measurable_id.sub_const x)).mul
            (Measurable.lintegral_prod_right' (ν := (volume : Measure (Pos d))) hWm)
        simp_rw [add_mul]
        exact lintegral_add_left hm _
    _ ≤ (∫⁻ x' : Pos d, ind (x' - x) * M) + CK' * Wt := by
        refine add_le_add ?_ ?_
        · exact lintegral_mono fun x' => mul_le_mul_right (hM a x') _
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          rw [lintegral_lintegral_swap hWm.aemeasurable]
          exact le_of_eq (lintegral_congr fun v =>
            lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (w (y, v))) (a • v))
    _ = A * M + CK' * Wt := by
        rw [lintegral_mul_const' _ _ hMt, lintegral_sub_right_eq_self ind x,
          lintegral_indicator measurableSet_ball]

/-- ext:local-comparison-weight (A.B.wcomp; used at l.8642-8644 and l.842-845, unproved in the
source): from eq:weight, `w(z) ≤ e^C w(z')` whenever `‖z - z'‖ ≤ 1` (phase max norm). -/
theorem weight_local_comparison {d : ℕ} {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ, ∀ z z' : Phase d, ‖z - z'‖ ≤ 1 → w z ≤ Real.exp C * w z' := by
  obtain ⟨hpos, hC2, ⟨C, hC⟩, -⟩ := hw
  have hdiff : Differentiable ℝ w := hC2.differentiable (by norm_num)
  have hg : ∀ z, DifferentiableAt ℝ (fun z => Real.log (w z)) z := fun z =>
    (hdiff z).log (hpos z).ne'
  have hgb : ∀ z, ‖fderiv ℝ (fun z => Real.log (w z)) z‖ ≤ C := by
    intro z
    have h1 : fderiv ℝ (fun z => Real.log (w z)) z = (w z)⁻¹ • fderiv ℝ w z :=
      ((hdiff z).hasFDerivAt.log (hpos z).ne').fderiv
    rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos z)]
    have h2 : ‖fderiv ℝ w z‖ ≤ C * w z :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC z)
    rw [inv_mul_le_iff₀ (hpos z)]
    linarith
  refine ⟨C, fun z z' hzz => ?_⟩
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg z) (fun z _ => hgb z)
    (mem_univ z') (mem_univ z)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hgb z)
  have hlog : Real.log (w z) ≤ Real.log (w z') + C := by
    have := le_abs_self (Real.log (w z) - Real.log (w z'))
    rw [← Real.norm_eq_abs] at this
    nlinarith
  calc w z = Real.exp (Real.log (w z)) := (Real.exp_log (hpos _)).symm
    _ ≤ Real.exp (Real.log (w z') + C) := Real.exp_le_exp.mpr hlog
    _ = Real.exp C * w z' := by rw [Real.exp_add, Real.exp_log (hpos _), mul_comm]

/-- appB#conv (A.B.conv; eq:conv, l.8630-8644): for `g` bounded by `M w_t`,
`|K * ρ_g| ≤ C' M`, uniformly in `t` and `x`. The Bochner form is stated together with the
integrability of its integrand (R-4); the lintegral form needs no measurability. Derivative
versions ("spatial derivatives transferred to `g`", l.8643-8644) are instances with `g = ∂f`. -/
theorem conv_bound {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ≥0, ∀ (t : ℝ) (g : Phase d → ℝ) (M : ℝ),
      (∀ z, |g z| ≤ M * shearWeight w t z) → ∀ x : Pos d,
        ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ ≤ C * ENNReal.ofReal M ∧
        (AEStronglyMeasurable g volume →
          Integrable (fun p : Phase d => g p • K (x - p.1)) ∧ ‖vlasovForce K g x‖ ≤ C * M) := by
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  set K' : Pos d → Pos d := fun y => K (-y)
  have hK'm : Measurable K' := hKm.comp measurable_neg
  have hA := lintegral_ball_kernel_lt_top hd hK2 hKb hr
  have hA' : ∫⁻ y in ball (0 : Pos d) 1, ‖K' y‖ₑ < ∞ := by
    have hmp := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
    have hemb : MeasurableEmbedding (LinearIsometryEquiv.neg ℝ (E := Pos d)) :=
      (LinearIsometryEquiv.neg ℝ (E := Pos d)).toHomeomorph.measurableEmbedding
    rw [← lintegral_indicator measurableSet_ball] at hA ⊢
    have := hmp.lintegral_comp_emb hemb ((ball (0 : Pos d) 1).indicator fun y => ‖K y‖ₑ)
    rw [← this] at hA
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hA
    simp only [LinearIsometryEquiv.coe_neg, Pi.neg_apply, K']
    by_cases hy : y ∈ ball (0 : Pos d) 1
    · have hy' : -y ∈ ball (0 : Pos d) 1 := by simpa using hy
      rw [indicator_of_mem hy, indicator_of_mem hy']
    · have hy' : -y ∉ ball (0 : Pos d) 1 := by simpa using hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  have hfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K' y‖ ≤ CK := by
    intro y hy
    have h0 := (hKb 0 (by norm_num)).2 (-y) (by rwa [norm_neg])
    rwa [norm_iteratedFDeriv_zero] at h0
  obtain ⟨B, hB, hKW⟩ := kernel_weight_bound_gen hd hK'm hA' hfar hw
  have hpos := hw.1
  refine ⟨B.toNNReal, fun t g M hg x => ?_⟩
  have hM : 0 ≤ M := by
    have h := hg 0
    have hw0 : 0 < shearWeight w t 0 := hpos _
    by_contra hneg
    push_neg at hneg
    nlinarith [abs_nonneg (g 0)]
  have hlint : ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ ≤ B.toNNReal * ENNReal.ofReal M := by
    rw [ENNReal.coe_toNNReal hB]
    calc ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ
        ≤ ∫⁻ p : Phase d, ENNReal.ofReal M *
            (‖K' (p.1 - x)‖ₑ * ENNReal.ofReal (w (p.1 - t • p.2, p.2))) := by
          refine lintegral_mono fun p => ?_
          have h1 : ‖g p‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) := by
            rw [← ENNReal.ofReal_mul hM, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hg p)
          have h2 : K' (p.1 - x) = K (x - p.1) := by simp [K', neg_sub]
          rw [h2]
          calc ‖g p‖ₑ * ‖K (x - p.1)‖ₑ
              ≤ ENNReal.ofReal M * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) * ‖K (x - p.1)‖ₑ :=
                mul_le_mul' h1 le_rfl
            _ = _ := by ring
      _ = ENNReal.ofReal M * ∫⁻ p : Phase d,
            ‖K' (p.1 - x)‖ₑ * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * B := mul_le_mul' le_rfl (hKW t x)
      _ = B * ENNReal.ofReal M := mul_comm _ _
  refine ⟨hlint, fun hgm => ?_⟩
  have hmeas : AEStronglyMeasurable (fun p : Phase d => g p • K (x - p.1)) volume :=
    hgm.smul (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
  have hfin : ∫⁻ p : Phase d, ‖g p • K (x - p.1)‖ₑ ≤ B.toNNReal * ENNReal.ofReal M := by
    simpa only [enorm_smul] using hlint
  have hint : Integrable (fun p : Phase d => g p • K (x - p.1)) :=
    ⟨hmeas, lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  calc ‖vlasovForce K g x‖ ≤ ENNReal.toReal (∫⁻ p : Phase d, ENNReal.ofReal ‖g p • K (x - p.1)‖) :=
        norm_integral_le_lintegral_norm _
    _ ≤ ENNReal.toReal (B.toNNReal * ENNReal.ofReal M) := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) ?_
        simpa only [ofReal_norm] using hfin
    _ = B.toNNReal * M := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hM]

/-- appB#conv under `s < d - 1` instead of eq:range (strictly more general; the binder used by
`vlasovSolOn_existsUnique`). (A.B.conv; eq:conv, l.8630-8644): for `g` bounded by `M w_t`,
`|K * ρ_g| ≤ C' M`, uniformly in `t` and `x`. The Bochner form is stated together with the
integrability of its integrand (R-4); the lintegral form needs no measurability. Derivative
versions ("spatial derivatives transferred to `g`", l.8643-8644) are instances with `g = ∂f`. -/
theorem conv_bound_of_lt {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ≥0, ∀ (t : ℝ) (g : Phase d → ℝ) (M : ℝ),
      (∀ z, |g z| ≤ M * shearWeight w t z) → ∀ x : Pos d,
        ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ ≤ C * ENNReal.ofReal M ∧
        (AEStronglyMeasurable g volume →
          Integrable (fun p : Phase d => g p • K (x - p.1)) ∧ ‖vlasovForce K g x‖ ≤ C * M) := by
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  set K' : Pos d → Pos d := fun y => K (-y)
  have hK'm : Measurable K' := hKm.comp measurable_neg
  have hA := lintegral_ball_kernel_lt_top_of_lt hd hK2 hKb hsd
  have hA' : ∫⁻ y in ball (0 : Pos d) 1, ‖K' y‖ₑ < ∞ := by
    have hmp := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
    have hemb : MeasurableEmbedding (LinearIsometryEquiv.neg ℝ (E := Pos d)) :=
      (LinearIsometryEquiv.neg ℝ (E := Pos d)).toHomeomorph.measurableEmbedding
    rw [← lintegral_indicator measurableSet_ball] at hA ⊢
    have := hmp.lintegral_comp_emb hemb ((ball (0 : Pos d) 1).indicator fun y => ‖K y‖ₑ)
    rw [← this] at hA
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hA
    simp only [LinearIsometryEquiv.coe_neg, Pi.neg_apply, K']
    by_cases hy : y ∈ ball (0 : Pos d) 1
    · have hy' : -y ∈ ball (0 : Pos d) 1 := by simpa using hy
      rw [indicator_of_mem hy, indicator_of_mem hy']
    · have hy' : -y ∉ ball (0 : Pos d) 1 := by simpa using hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  have hfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K' y‖ ≤ CK := by
    intro y hy
    have h0 := (hKb 0 (by norm_num)).2 (-y) (by rwa [norm_neg])
    rwa [norm_iteratedFDeriv_zero] at h0
  obtain ⟨B, hB, hKW⟩ := kernel_weight_bound_gen hd hK'm hA' hfar hw
  have hpos := hw.1
  refine ⟨B.toNNReal, fun t g M hg x => ?_⟩
  have hM : 0 ≤ M := by
    have h := hg 0
    have hw0 : 0 < shearWeight w t 0 := hpos _
    by_contra hneg
    push_neg at hneg
    nlinarith [abs_nonneg (g 0)]
  have hlint : ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ ≤ B.toNNReal * ENNReal.ofReal M := by
    rw [ENNReal.coe_toNNReal hB]
    calc ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ
        ≤ ∫⁻ p : Phase d, ENNReal.ofReal M *
            (‖K' (p.1 - x)‖ₑ * ENNReal.ofReal (w (p.1 - t • p.2, p.2))) := by
          refine lintegral_mono fun p => ?_
          have h1 : ‖g p‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) := by
            rw [← ENNReal.ofReal_mul hM, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hg p)
          have h2 : K' (p.1 - x) = K (x - p.1) := by simp [K', neg_sub]
          rw [h2]
          calc ‖g p‖ₑ * ‖K (x - p.1)‖ₑ
              ≤ ENNReal.ofReal M * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) * ‖K (x - p.1)‖ₑ :=
                mul_le_mul' h1 le_rfl
            _ = _ := by ring
      _ = ENNReal.ofReal M * ∫⁻ p : Phase d,
            ‖K' (p.1 - x)‖ₑ * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * B := mul_le_mul' le_rfl (hKW t x)
      _ = B * ENNReal.ofReal M := mul_comm _ _
  refine ⟨hlint, fun hgm => ?_⟩
  have hmeas : AEStronglyMeasurable (fun p : Phase d => g p • K (x - p.1)) volume :=
    hgm.smul (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
  have hfin : ∫⁻ p : Phase d, ‖g p • K (x - p.1)‖ₑ ≤ B.toNNReal * ENNReal.ofReal M := by
    simpa only [enorm_smul] using hlint
  have hint : Integrable (fun p : Phase d => g p • K (x - p.1)) :=
    ⟨hmeas, lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  calc ‖vlasovForce K g x‖ ≤ ENNReal.toReal (∫⁻ p : Phase d, ENNReal.ofReal ‖g p • K (x - p.1)‖) :=
        norm_integral_le_lintegral_norm _
    _ ≤ ENNReal.toReal (B.toNNReal * ENNReal.ofReal M) := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) ?_
        simpa only [ofReal_norm] using hfin
    _ = B.toNNReal * M := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hM]

/-- `conv_bound_of_lt` with an a.e. domination hypothesis (G's C-2; the l.8719 instance is a
second derivative with only an a.e. bound). appB#conv under `s < d - 1` instead of eq:range (strictly more general; the binder used by
`vlasovSolOn_existsUnique`). (A.B.conv; eq:conv, l.8630-8644): for `g` bounded by `M w_t`,
`|K * ρ_g| ≤ C' M`, uniformly in `t` and `x`. The Bochner form is stated together with the
integrability of its integrand (R-4); the lintegral form needs no measurability. Derivative
versions ("spatial derivatives transferred to `g`", l.8643-8644) are instances with `g = ∂f`. -/
theorem conv_bound_of_lt_ae {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ≥0, ∀ (t : ℝ) (g : Phase d → ℝ) (M : ℝ),
      (∀ᵐ z, |g z| ≤ M * shearWeight w t z) → ∀ x : Pos d,
        ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ ≤ C * ENNReal.ofReal M ∧
        (AEStronglyMeasurable g volume →
          Integrable (fun p : Phase d => g p • K (x - p.1)) ∧ ‖vlasovForce K g x‖ ≤ C * M) := by
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  set K' : Pos d → Pos d := fun y => K (-y)
  have hK'm : Measurable K' := hKm.comp measurable_neg
  have hA := lintegral_ball_kernel_lt_top_of_lt hd hK2 hKb hsd
  have hA' : ∫⁻ y in ball (0 : Pos d) 1, ‖K' y‖ₑ < ∞ := by
    have hmp := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
    have hemb : MeasurableEmbedding (LinearIsometryEquiv.neg ℝ (E := Pos d)) :=
      (LinearIsometryEquiv.neg ℝ (E := Pos d)).toHomeomorph.measurableEmbedding
    rw [← lintegral_indicator measurableSet_ball] at hA ⊢
    have := hmp.lintegral_comp_emb hemb ((ball (0 : Pos d) 1).indicator fun y => ‖K y‖ₑ)
    rw [← this] at hA
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hA
    simp only [LinearIsometryEquiv.coe_neg, Pi.neg_apply, K']
    by_cases hy : y ∈ ball (0 : Pos d) 1
    · have hy' : -y ∈ ball (0 : Pos d) 1 := by simpa using hy
      rw [indicator_of_mem hy, indicator_of_mem hy']
    · have hy' : -y ∉ ball (0 : Pos d) 1 := by simpa using hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  have hfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K' y‖ ≤ CK := by
    intro y hy
    have h0 := (hKb 0 (by norm_num)).2 (-y) (by rwa [norm_neg])
    rwa [norm_iteratedFDeriv_zero] at h0
  obtain ⟨B, hB, hKW⟩ := kernel_weight_bound_gen hd hK'm hA' hfar hw
  have hpos := hw.1
  refine ⟨B.toNNReal, fun t g M hg x => ?_⟩
  have hM : 0 ≤ M := by
    have hvol : (volume : Measure (Phase d)) ≠ 0 := NeZero.ne _
    obtain ⟨z, hz⟩ := (hg.and (Filter.Eventually.of_forall fun z => hpos (z.1 - t • z.2, z.2))).exists
    by_contra hneg
    push_neg at hneg
    have : 0 < shearWeight w t z := hz.2
    nlinarith [abs_nonneg (g z), hz.1]
  have hlint : ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ ≤ B.toNNReal * ENNReal.ofReal M := by
    rw [ENNReal.coe_toNNReal hB]
    calc ∫⁻ p : Phase d, ‖g p‖ₑ * ‖K (x - p.1)‖ₑ
        ≤ ∫⁻ p : Phase d, ENNReal.ofReal M *
            (‖K' (p.1 - x)‖ₑ * ENNReal.ofReal (w (p.1 - t • p.2, p.2))) := by
          refine lintegral_mono_ae (hg.mono fun p hgp => ?_)
          have h1 : ‖g p‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) := by
            rw [← ENNReal.ofReal_mul hM, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal hgp
          have h2 : K' (p.1 - x) = K (x - p.1) := by simp [K', neg_sub]
          rw [h2]
          calc ‖g p‖ₑ * ‖K (x - p.1)‖ₑ
              ≤ ENNReal.ofReal M * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) * ‖K (x - p.1)‖ₑ :=
                mul_le_mul' h1 le_rfl
            _ = _ := by ring
      _ = ENNReal.ofReal M * ∫⁻ p : Phase d,
            ‖K' (p.1 - x)‖ₑ * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * B := mul_le_mul' le_rfl (hKW t x)
      _ = B * ENNReal.ofReal M := mul_comm _ _
  refine ⟨hlint, fun hgm => ?_⟩
  have hmeas : AEStronglyMeasurable (fun p : Phase d => g p • K (x - p.1)) volume :=
    hgm.smul (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
  have hfin : ∫⁻ p : Phase d, ‖g p • K (x - p.1)‖ₑ ≤ B.toNNReal * ENNReal.ofReal M := by
    simpa only [enorm_smul] using hlint
  have hint : Integrable (fun p : Phase d => g p • K (x - p.1)) :=
    ⟨hmeas, lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  calc ‖vlasovForce K g x‖ ≤ ENNReal.toReal (∫⁻ p : Phase d, ENNReal.ofReal ‖g p • K (x - p.1)‖) :=
        norm_integral_le_lintegral_norm _
    _ ≤ ENNReal.toReal (B.toNNReal * ENNReal.ofReal M) := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) ?_
        simpa only [ofReal_norm] using hfin
    _ = B.toNNReal * M := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hM]


/-! ### Discharge of the transport-node hypotheses `hLip`, `hB` for the class -/

/-- Lebesgue measure on phase space is translation invariant (not found by instance search, since
`volume` on the product is not unfolded; used as a local instance only). -/
theorem phase_isAddRightInvariant {d : ℕ} : (volume : Measure (Phase d)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

attribute [local instance] phase_isAddRightInvariant

/-- Translation in `x` of the Vlasov force. -/
theorem vlasovForce_translate {d : ℕ} (K : Pos d → Pos d) (g : Phase d → ℝ) (x x' : Pos d) :
    vlasovForce K g x = vlasovForce K (fun q => g (q + (x - x', 0))) x' := by
  unfold vlasovForce
  rw [← integral_add_right_eq_self (fun p : Phase d => g p • K (x - p.1)) ((x - x', 0) : Phase d)]
  congr 1; funext q
  congr 2
  simp only [Prod.fst_add]
  abel

/-- Mean value along an `x`-translation, with the sheared-weight gradient bound. -/
theorem sub_translate_le {d : ℕ} {w : Phase d → ℝ} (hwpos : ∀ z, 0 < w z) {c : ℝ}
    (hc : ∀ y y' v : Pos d, ‖y - y'‖ ≤ 1 → w (y, v) ≤ Real.exp c * w (y', v))
    {g : Phase d → ℝ} (hg : Differentiable ℝ g) {C t : ℝ}
    (hgrad : ∀ z, ‖fderiv ℝ g z‖ ≤ C * shearWeight w t z) {a : Pos d} (ha : ‖a‖ ≤ 1)
    (q : Phase d) :
    |g (q + (a, 0)) - g q| ≤ C * Real.exp c * ‖a‖ * shearWeight w t q := by
  have hseg : ∀ z ∈ segment ℝ q (q + (a, 0)), ‖fderiv ℝ g z‖ ≤
      C * Real.exp c * shearWeight w t q := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    refine (hgrad _).trans ?_
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hgrad q)
      have hw : 0 < shearWeight w t q := hwpos _
      by_contra hneg
      push Not at hneg
      nlinarith
    unfold shearWeight
    have hsimp : (q + θ • (q + (a, 0) - q)).1 - t • (q + θ • (q + (a, 0) - q)).2
        = (q.1 - t • q.2) + θ • a ∧ (q + θ • (q + (a, 0) - q)).2 = q.2 := by
      constructor <;> simp [add_sub_cancel_left]; abel
    rw [hsimp.1, hsimp.2, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hc _ _ _ ?_) hC
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ha
  have := (convex_segment q (q + (a, 0))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg z) hseg (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  have hn : ‖((a, 0) : Phase d)‖ = ‖a‖ := by simp [Prod.norm_def]
  rw [hn] at this
  linarith

/-- The class's force fields satisfy the transport-node hypotheses `hLip` and `hB`. -/
theorem weightedCharSol_force_lip_bdd {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ L B : ℝ≥0, (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f t))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f t) x‖ ≤ B) := by
  obtain ⟨C, hC⟩ := h.weighted
  obtain ⟨Cc, hCc⟩ := conv_bound_of_lt hd hK2 hKb hsd hw
  obtain ⟨c, hc⟩ := weight_le_exp_mul hw
  have hbd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f t) x‖ ≤ Cc * C := by
    intro t ht x
    have hg : ∀ z, |f t z| ≤ C * shearWeight w t z := fun z => by
      rw [abs_of_nonneg (h.nonneg t ht z)]; exact (hC t ht).1 z
    exact ((hCc t (f t) C hg x).2 ((h.regular t ht).1.continuous.aestronglyMeasurable)).2
  refine ⟨Real.toNNReal (max (Cc * (C * Real.exp c)) (2 * (Cc * C))), Real.toNNReal (Cc * C),
    fun t ht => ?_, fun t ht x => (hbd t ht x).trans (Real.le_coe_toNNReal _)⟩
  have hCC : 0 ≤ (Cc : ℝ) * C := (norm_nonneg _).trans (hbd t ht 0)
  refine LipschitzWith.of_dist_le' fun x x' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hxx : ‖x - x'‖ ≤ 1
  · have hdiff : Differentiable ℝ (f t) := (h.regular t ht).1.differentiable one_ne_zero
    set g : Phase d → ℝ := fun q => f t (q + (x - x', 0)) - f t q with hgdef
    have hgb : ∀ q, |g q| ≤ (C * Real.exp c * ‖x - x'‖) * shearWeight w t q := fun q =>
      sub_translate_le hw.1 hc hdiff (hC t ht).2.1 hxx q
    have hgm : AEStronglyMeasurable g volume :=
      (((h.regular t ht).1.continuous.comp (continuous_id.add continuous_const)).sub
        (h.regular t ht).1.continuous).aestronglyMeasurable
    have hg := ((hCc t g _ hgb x').2 hgm).2
    have i1 : Integrable (fun q : Phase d => f t (q + (x - x', 0)) • K (x' - q.1)) := by
      have := Integrable.comp_add_right (h.force_integrable t ht x) ((x - x', 0) : Phase d)
      refine this.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Prod.fst_add]
      congr 2; abel
    have i2 := h.force_integrable t ht x'
    have e : vlasovForce K (f t) x - vlasovForce K (f t) x' = vlasovForce K g x' := by
      rw [vlasovForce_translate K (f t) x x']
      unfold vlasovForce
      rw [← integral_sub i1 i2]
      congr 1; funext q
      simp only [hgdef, sub_smul]
    rw [e]
    refine hg.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _)))
  · push Not at hxx
    calc ‖vlasovForce K (f t) x - vlasovForce K (f t) x'‖
        ≤ ‖vlasovForce K (f t) x‖ + ‖vlasovForce K (f t) x'‖ := norm_sub_le _ _
      _ ≤ 2 * (Cc * C) := by linarith [hbd t ht x, hbd t ht x']
      _ ≤ 2 * (Cc * C) * ‖x - x'‖ := le_mul_of_one_le_right (by positivity) hxx.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end KineticRiesz.LaneA
