module

public import KineticRiesz.LaneE.LinBackward
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lane E checked helper: node linBackward#BC1 (l.3237-3251)

`B_a` maps `C_b^1` to `C_b^1` uniformly in `a`. Route:
* translate `x' = x + y`; along each line `s ↦ x + s e` the integrand is Lipschitz, hence
  absolutely continuous, and its a.e. derivative is identified wherever `Df_a` is differentiable
  (Rademacher for the locally Lipschitz `Df_a`; a null set meets a.e. translated line in a null set);
* Fubini gives `Ψ(x+e) - Ψ(x) = ∫₀¹ L(x+se) e ds` with
  `L(x) e = -∫ (h D²f_a(e,0)(0,K(x'-x)) + Df_a(0,K(x'-x)) Dh(e,0))`;
* `‖L x‖ ≤ M (C_H + C_G)` by A's `kernelHessBound`/`kernelGradBound` (imported, not re-proved);
* `L` is continuous as a uniform limit of continuous truncations `cut_n K` (the ε-split; the near
  part is controlled by `∫_{|y|<2/(n+2)} |K| → 0` and A's `lintegral_shear_le`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Interval

namespace KineticRiesz.LaneE.BC1

open KineticRiesz.Fluct

theorem phase_isAddHaarMeasure (d : ℕ) : (volume : Measure (Phase d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Rademacher for a locally Lipschitz map on phase space. -/
theorem ae_differentiableAt_of_locallyLipschitz {d : ℕ} {g : Phase d → (Phase d →L[ℝ] ℝ)}
    (hg : LocallyLipschitz g) : ∀ᵐ z : Phase d, DifferentiableAt ℝ g z := by
  have := phase_isAddHaarMeasure d
  have hn : ∀ n : ℕ, ∀ᵐ z : Phase d, z ∈ ball (0 : Phase d) n → DifferentiableAt ℝ g z := by
    intro n
    obtain ⟨C, hC⟩ := (hg.locallyLipschitzOn (s := closedBall (0 : Phase d) n)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall _ _)
    have h1 := (hC.mono ball_subset_closedBall).ae_differentiableWithinAt_of_mem (μ := volume)
    filter_upwards [h1] with z hz hzb
    exact (hz hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
  rw [← ae_all_iff] at hn
  filter_upwards [hn] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact hz n (mem_ball_zero_iff.2 hn)

/-- A null set meets almost every translated line in a null set. -/
theorem ae_ae_notMem_line {d : ℕ} {N : Set (Phase d)} (hN : volume N = 0) (c : ℝ → Phase d)
    (hc : Measurable c) : ∀ᵐ ζ : Phase d, ∀ᵐ s : ℝ, ζ + c s ∉ N := by
  have := phase_isAddHaarMeasure d
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  set S : Set (Phase d × ℝ) := {p | p.1 + c p.2 ∈ N'} with hS
  have hSm : MeasurableSet S := hN'm.preimage (measurable_fst.add (hc.comp measurable_snd))
  have hS0 : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have hsec : ∀ s : ℝ, volume ((fun ζ : Phase d => (ζ, s)) ⁻¹' S) = 0 := fun s => by
      have : (fun ζ : Phase d => (ζ, s)) ⁻¹' S = (fun ζ => ζ + c s) ⁻¹' N' := rfl
      rw [this, measure_preimage_add_right]; exact hN'0
    simp [hsec]
  have h2 := (Measure.measure_prod_null hSm).1 hS0
  filter_upwards [h2] with ζ hζ
  rw [ae_iff]
  refine measure_mono_null (fun s hs => ?_) hζ
  simp only [mem_ofPred_eq, not_not] at hs
  exact hNN' hs

/-- Line FTC for `s ↦ Dfa(p s)(0,κ) h(p s)`, `p s = ζ + (x + s e, 0)`, when `Dfa` is locally
Lipschitz and differentiable at `p s` for a.e. `s`. -/
theorem line_ftc {d : ℕ} {Dfa : Phase d → (Phase d →L[ℝ] ℝ)} (hDL : LocallyLipschitz Dfa)
    {h : Phase d → ℝ} (hh : ContDiff ℝ 1 h) (ζ : Phase d) (x e κ : Pos d)
    (hgood : ∀ᵐ s : ℝ, DifferentiableAt ℝ Dfa (ζ + (x + s • e, 0))) :
    Dfa (ζ + (x + e, 0)) (0, κ) * h (ζ + (x + e, 0)) - Dfa (ζ + (x, 0)) (0, κ) * h (ζ + (x, 0)) =
      ∫ s in (0 : ℝ)..1, (h (ζ + (x + s • e, 0)) * fderiv ℝ Dfa (ζ + (x + s • e, 0)) (e, 0) (0, κ) +
        Dfa (ζ + (x + s • e, 0)) (0, κ) * fderiv ℝ h (ζ + (x + s • e, 0)) (e, 0)) := by
  set p : ℝ → Phase d := fun s => ζ + (x + s • e, 0) with hpdef
  have hpc : ContDiff ℝ 1 p :=
    contDiff_const.add ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const)
  have hp : ∀ s, HasDerivAt p (e, 0) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s • ((e, 0) : Phase d)) (e, 0) s := by
      simpa using (hasDerivAt_id s).smul_const ((e, 0) : Phase d)
    have h2 := (h1.const_add ((x, 0) : Phase d)).const_add ζ
    convert h2 using 1
    funext r
    simp [hpdef]
  set q1 : ℝ → ℝ := fun s => Dfa (p s) (0, κ) with hq1
  set q2 : ℝ → ℝ := fun s => h (p s) with hq2
  have hpL : LocallyLipschitz p := hpc.locallyLipschitz
  have hq1L : LocallyLipschitz q1 :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), κ)).lipschitzWith.locallyLipschitz.comp
      (hDL.comp hpL)
  have hq2L : LocallyLipschitz q2 := hh.locallyLipschitz.comp hpL
  obtain ⟨C1, hC1⟩ := (hq1L.locallyLipschitzOn (s := uIcc (0 : ℝ) 1)).exists_lipschitzOnWith_of_compact
    isCompact_uIcc
  obtain ⟨C2, hC2⟩ := (hq2L.locallyLipschitzOn (s := uIcc (0 : ℝ) 1)).exists_lipschitzOnWith_of_compact
    isCompact_uIcc
  have hac := hC1.absolutelyContinuousOnInterval.mul hC2.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hend : Dfa (ζ + (x + e, 0)) (0, κ) * h (ζ + (x + e, 0)) -
      Dfa (ζ + (x, 0)) (0, κ) * h (ζ + (x, 0)) = (q1 * q2) 1 - (q1 * q2) 0 := by
    simp [hq1, hq2, hpdef]
  rw [hend, ← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hgood] with s hs _
  have hd1 : HasDerivAt q1 (fderiv ℝ Dfa (p s) (e, 0) (0, κ)) s :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), κ)).hasFDerivAt.comp_hasDerivAt s
      (hs.hasFDerivAt.comp_hasDerivAt s (hp s))
  have hd2 : HasDerivAt q2 (fderiv ℝ h (p s) (e, 0)) s :=
    ((hh.differentiable one_ne_zero (p s)).hasFDerivAt.comp_hasDerivAt s (hp s))
  rw [(hd1.mul hd2).deriv]
  simp only [hq1, hq2]
  ring

/-- The `x`-derivative integrand: `e ↦ h D²f_a(e,0)(0,κ) + D f_a(0,κ) Dh(e,0)` at `z'`. -/
def lam {d : ℕ} (fa h : Phase d → ℝ) (κ : Pos d) (z' : Phase d) : Pos d →L[ℝ] ℝ :=
  h z' • (ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), κ)).comp
      ((fderiv ℝ (fderiv ℝ fa) z').comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))) +
    (fderiv ℝ fa z' (0, κ)) • (fderiv ℝ h z').comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))

theorem lam_apply {d : ℕ} (fa h : Phase d → ℝ) (κ : Pos d) (z' : Phase d) (e : Pos d) :
    lam fa h κ z' e = h z' * fderiv ℝ (fderiv ℝ fa) z' (e, 0) (0, κ) +
      fderiv ℝ fa z' (0, κ) * fderiv ℝ h z' (e, 0) := by
  simp [lam]

theorem norm_inl_phase {d : ℕ} (e : Pos d) : ‖((e, 0) : Phase d)‖ = ‖e‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

theorem norm_inr_phase {d : ℕ} (κ : Pos d) : ‖((0, κ) : Phase d)‖ = ‖κ‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

theorem norm_lam_le {d : ℕ} (fa h : Phase d → ℝ) (κ : Pos d) (z' : Phase d) {M : ℝ}
    (hM0 : 0 ≤ M) (hh : |h z'| ≤ M) (hDh : ‖fderiv ℝ h z'‖ ≤ M) :
    ‖lam fa h κ z'‖ ≤ M * (‖κ‖ * ‖fderiv ℝ (fderiv ℝ fa) z'‖) + M * (‖κ‖ * ‖fderiv ℝ fa z'‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [lam_apply]
  have h1 : |fderiv ℝ (fderiv ℝ fa) z' (e, 0) (0, κ)| ≤ ‖fderiv ℝ (fderiv ℝ fa) z'‖ * ‖e‖ * ‖κ‖ := by
    rw [← Real.norm_eq_abs, ← norm_inl_phase e, ← norm_inr_phase κ]
    exact ((fderiv ℝ (fderiv ℝ fa) z' (e, 0)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ fa) z').le_opNorm _) (norm_nonneg _))
  have h2 : |fderiv ℝ fa z' (0, κ)| ≤ ‖fderiv ℝ fa z'‖ * ‖κ‖ := by
    rw [← Real.norm_eq_abs, ← norm_inr_phase κ]; exact (fderiv ℝ fa z').le_opNorm _
  have h3 : |fderiv ℝ h z' (e, 0)| ≤ ‖fderiv ℝ h z'‖ * ‖e‖ := by
    rw [← Real.norm_eq_abs, ← norm_inl_phase e]; exact (fderiv ℝ h z').le_opNorm _
  rw [Real.norm_eq_abs]
  calc |h z' * fderiv ℝ (fderiv ℝ fa) z' (e, 0) (0, κ) + fderiv ℝ fa z' (0, κ) * fderiv ℝ h z' (e, 0)|
      ≤ |h z'| * |fderiv ℝ (fderiv ℝ fa) z' (e, 0) (0, κ)| +
          |fderiv ℝ fa z' (0, κ)| * |fderiv ℝ h z' (e, 0)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ M * (‖fderiv ℝ (fderiv ℝ fa) z'‖ * ‖e‖ * ‖κ‖) +
          (‖fderiv ℝ fa z'‖ * ‖κ‖) * (M * ‖e‖) := by
        gcongr
        · exact h3.trans (mul_le_mul_of_nonneg_right hDh (norm_nonneg _))
    _ = (M * (‖κ‖ * ‖fderiv ℝ (fderiv ℝ fa) z'‖) + M * (‖κ‖ * ‖fderiv ℝ fa z'‖)) * ‖e‖ := by ring

theorem lam_stronglyMeasurable {d : ℕ} {fa h : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa)
    (hh : ContDiff ℝ 1 h) {α : Type*} [MeasurableSpace α] {k : α → Pos d} {P : α → Phase d}
    (hk : Measurable k) (hP : Measurable P) :
    StronglyMeasurable fun p => lam fa h (k p) (P p) := by
  have hD2 : StronglyMeasurable fun p => fderiv ℝ (fderiv ℝ fa) (P p) :=
    ((measurable_fderiv ℝ (fderiv ℝ fa)).comp hP).stronglyMeasurable
  have hDf : Continuous (fderiv ℝ fa) := hfa.continuous_fderiv one_ne_zero
  have hDh : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  set Φ : ℝ × (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) × Pos d × (Phase d →L[ℝ] ℝ) × (Phase d →L[ℝ] ℝ) →
      (Pos d →L[ℝ] ℝ) := fun q =>
    q.1 • (ContinuousLinearMap.apply ℝ ℝ ((0 : Pos d), q.2.2.1)).comp
        (q.2.1.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))) +
      (q.2.2.2.1 (0, q.2.2.1)) • q.2.2.2.2.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
    with hΦ
  have hΦc : Continuous Φ := by
    have hκ : Continuous fun q : ℝ × (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) × Pos d ×
        (Phase d →L[ℝ] ℝ) × (Phase d →L[ℝ] ℝ) => ((0 : Pos d), q.2.2.1) :=
      continuous_const.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
    refine (continuous_fst.smul (Continuous.clm_comp
      ((ContinuousLinearMap.apply ℝ ℝ).continuous.comp hκ)
      (Continuous.clm_comp (continuous_fst.comp continuous_snd) continuous_const))).add
      ((Continuous.clm_apply (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        continuous_snd))) hκ).smul (Continuous.clm_comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))) continuous_const))
  have hpieces : StronglyMeasurable fun p =>
      (h (P p), fderiv ℝ (fderiv ℝ fa) (P p), k p, fderiv ℝ fa (P p), fderiv ℝ h (P p)) :=
    ((hh.continuous.measurable.comp hP).stronglyMeasurable).prodMk (hD2.prodMk
      (hk.stronglyMeasurable.prodMk (((hDf.measurable.comp hP).stronglyMeasurable).prodMk
        ((hDh.measurable.comp hP).stronglyMeasurable))))
  exact hΦc.comp_stronglyMeasurable hpieces

theorem lam_lintegral_le {d : ℕ} {fa h : Phase d → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) {K : Pos d → Pos d} (hKm : Measurable K)
    {CG CH : ℝ≥0} (hG : ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ ≤ CG)
    (hH : ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ ≤ CH) (x : Pos d) :
    ∫⁻ z', ‖lam fa h (K (z'.1 - x)) z'‖ₑ ≤ ENNReal.ofReal M * ((CH : ℝ≥0∞) + CG) := by
  have hKx : Measurable fun z' : Phase d => K (z'.1 - x) := hKm.comp (measurable_fst.sub_const x)
  calc ∫⁻ z', ‖lam fa h (K (z'.1 - x)) z'‖ₑ
      ≤ ∫⁻ z', (ENNReal.ofReal M * (‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ) +
          ENNReal.ofReal M * (‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ)) := by
        refine lintegral_mono fun z' => ?_
        have h1 := norm_lam_le fa h (K (z'.1 - x)) z' hM0 (hM z').1 (hM z').2
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul hM0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal M * (∫⁻ z', ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ) +
          ENNReal.ofReal M * (∫⁻ z', ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ) := by
        rw [lintegral_add_left' (f := fun z' => ENNReal.ofReal M *
            (‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ))
          ((Measurable.const_mul (hKx.enorm.mul
            (measurable_fderiv ℝ (fderiv ℝ fa)).enorm) _).aemeasurable),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal M * CH + ENNReal.ofReal M * CG :=
        add_le_add (by gcongr; exact hH x) (by gcongr; exact hG x)
    _ = ENNReal.ofReal M * ((CH : ℝ≥0∞) + CG) := by rw [mul_add]

theorem lam_integrable {d : ℕ} {fa h : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa) (hh : ContDiff ℝ 1 h)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) {K : Pos d → Pos d}
    (hKm : Measurable K) {CG CH : ℝ≥0}
    (hG : ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ ≤ CG)
    (hH : ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ ≤ CH) (x : Pos d) :
    Integrable fun z' => lam fa h (K (z'.1 - x)) z' :=
  ⟨(lam_stronglyMeasurable hfa hh (hKm.comp (measurable_fst.sub_const x))
      measurable_id).aestronglyMeasurable,
    (lam_lintegral_le hM0 hM hKm hG hH x).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))⟩

/-- The candidate derivative of `x ↦ B_a h(x, ·)`. -/
def Lop {d : ℕ} (fa h : Phase d → ℝ) (K : Pos d → Pos d) (x : Pos d) : Pos d →L[ℝ] ℝ :=
  -∫ z', lam fa h (K (z'.1 - x)) z'

theorem norm_Lop_le {d : ℕ} {fa h : Phase d → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) {K : Pos d → Pos d} (hKm : Measurable K)
    {CG CH : ℝ≥0} (hG : ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ ≤ CG)
    (hH : ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ ≤ CH) (x : Pos d) :
    ‖Lop fa h K x‖ ≤ M * ((CH : ℝ) + CG) := by
  rw [Lop, norm_neg]
  refine (norm_integral_le_lintegral_norm (μ := volume) _).trans ?_
  have h1 := lam_lintegral_le hM0 hM hKm hG hH x
  have h2 : (ENNReal.ofReal M * ((CH : ℝ≥0∞) + CG)).toReal = M * ((CH : ℝ) + CG) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0, ← ENNReal.coe_add, ENNReal.coe_toReal,
      NNReal.coe_add]
  rw [← h2]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) ?_
  simpa only [ofReal_norm] using h1

theorem Lop_apply {d : ℕ} {fa h : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa) (hh : ContDiff ℝ 1 h)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) {K : Pos d → Pos d}
    (hKm : Measurable K) {CG CH : ℝ≥0}
    (hG : ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ ≤ CG)
    (hH : ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ ≤ CH) (x e : Pos d) :
    Lop fa h K x e = -∫ z', lam fa h (K (z'.1 - x)) z' e := by
  rw [Lop, neg_apply,
    ContinuousLinearMap.integral_apply (lam_integrable hfa hh hM0 hM hKm hG hH x)]

/-- Key identity: `Ψ(x+e) - Ψ(x) = ∫₀¹ L(x+se) e ds`, `Ψ(x) = -∫ D f_a(z')(0,K(x'-x)) h(z')`. -/
theorem diff_eq_integral_Lop {d : ℕ} {fa h : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa)
    (hDL : LocallyLipschitz (fderiv ℝ fa)) (hh : ContDiff ℝ 1 h) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) {K : Pos d → Pos d} (hKm : Measurable K)
    {CG CH : ℝ≥0} (hG : ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ ≤ CG)
    (hH : ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ ≤ CH)
    (hint : ∀ x : Pos d, Integrable fun z' : Phase d => fderiv ℝ fa z' (0, K (z'.1 - x)) * h z')
    (x e : Pos d) :
    (-∫ z', fderiv ℝ fa z' (0, K (z'.1 - (x + e))) * h z') -
        (-∫ z', fderiv ℝ fa z' (0, K (z'.1 - x)) * h z') =
      ∫ s in (0 : ℝ)..1, Lop fa h K (x + s • e) e := by
  have := KineticRiesz.LaneA.phase_isAddRightInvariant (d := d)
  set Q : Pos d → Phase d → ℝ := fun x' ζ => fderiv ℝ fa (ζ + (x', 0)) (0, K ζ.1) * h (ζ + (x', 0))
    with hQ
  have htr : ∀ x' : Pos d, ∫ z', fderiv ℝ fa z' (0, K (z'.1 - x')) * h z' = ∫ ζ, Q x' ζ := by
    intro x'
    rw [← integral_add_right_eq_self (fun z' => fderiv ℝ fa z' (0, K (z'.1 - x')) * h z')
      ((x', 0) : Phase d)]
    simp only [hQ, Prod.fst_add, add_sub_cancel_right]
  have hQi : ∀ x', Integrable (Q x') := by
    intro x'
    refine ((hint x').comp_add_right ((x', 0) : Phase d)).congr (Eventually.of_forall fun ζ => ?_)
    simp only [hQ, Prod.fst_add, add_sub_cancel_right]
  have hae := ae_differentiableAt_of_locallyLipschitz hDL
  set N : Set (Phase d) := {z | ¬ DifferentiableAt ℝ (fderiv ℝ fa) z} with hN
  have hN0 : volume N = 0 := by rw [ae_iff] at hae; exact hae
  set c : ℝ → Phase d := fun s => ((x + s • e, 0) : Phase d) with hc
  have hcm : Measurable c :=
    ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const).measurable
  have hgood := ae_ae_notMem_line hN0 c hcm
  set F : Phase d → ℝ → ℝ := fun ζ s => lam fa h (K ζ.1) (ζ + c s) e with hF
  have hFsm : StronglyMeasurable (Function.uncurry F) := by
    have h1 := lam_stronglyMeasurable hfa hh (k := fun p : Phase d × ℝ => K p.1.1)
      (P := fun p : Phase d × ℝ => p.1 + c p.2) (hKm.comp (measurable_fst.comp measurable_fst))
      (measurable_fst.add (hcm.comp measurable_snd))
    exact (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_stronglyMeasurable h1
  have hFint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine ⟨hFsm.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖Function.uncurry F p‖ₑ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) < ⊤
    rw [lintegral_prod_symm _ hFsm.measurable.enorm.aemeasurable]
    have hin : ∀ s : ℝ, ∫⁻ ζ, ‖Function.uncurry F (ζ, s)‖ₑ ≤
        ENNReal.ofReal M * ((CH : ℝ≥0∞) + CG) * ‖e‖ₑ := by
      intro s
      calc ∫⁻ ζ, ‖Function.uncurry F (ζ, s)‖ₑ
          ≤ ∫⁻ ζ, ‖lam fa h (K ζ.1) (ζ + c s)‖ₑ * ‖e‖ₑ :=
            lintegral_mono fun ζ => (lam fa h (K ζ.1) (ζ + c s)).le_opENorm e
        _ = (∫⁻ ζ, ‖lam fa h (K ζ.1) (ζ + c s)‖ₑ) * ‖e‖ₑ :=
            lintegral_mul_const' _ _ enorm_ne_top
        _ = (∫⁻ z', ‖lam fa h (K (z'.1 - (x + s • e))) z'‖ₑ) * ‖e‖ₑ := by
            rw [← lintegral_add_right_eq_self
              (fun z' => ‖lam fa h (K (z'.1 - (x + s • e))) z'‖ₑ) (c s)]
            simp only [hc, Prod.fst_add, add_sub_cancel_right]
        _ ≤ ENNReal.ofReal M * ((CH : ℝ≥0∞) + CG) * ‖e‖ₑ := by
            gcongr; exact lam_lintegral_le hM0 hM hKm hG hH _
    calc ∫⁻ s, ∫⁻ ζ, ‖Function.uncurry F (ζ, s)‖ₑ ∂volume ∂(volume.restrict (Ioc (0 : ℝ) 1))
        ≤ ∫⁻ _s, ENNReal.ofReal M * ((CH : ℝ≥0∞) + CG) * ‖e‖ₑ ∂(volume.restrict (Ioc (0 : ℝ) 1)) :=
          lintegral_mono hin
      _ < ⊤ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by simp)) (by simp)) ENNReal.ofReal_lt_top
  have hkey : ∫ ζ, (Q (x + e) ζ - Q x ζ) = -∫ s in (0 : ℝ)..1, Lop fa h K (x + s • e) e := by
    calc ∫ ζ, (Q (x + e) ζ - Q x ζ) = ∫ ζ, ∫ s in (0 : ℝ)..1, F ζ s := by
          refine integral_congr_ae (hgood.mono fun ζ hζ => ?_)
          have hgd : ∀ᵐ s : ℝ, DifferentiableAt ℝ (fderiv ℝ fa) (ζ + (x + s • e, 0)) :=
            hζ.mono fun s hs => by simpa [hN] using hs
          simp only [hQ, hF, hc, lam_apply]
          exact line_ftc hDL hh ζ x e (K ζ.1) hgd
      _ = ∫ s in (0 : ℝ)..1, ∫ ζ, F ζ s := by
          simp only [intervalIntegral.integral_of_le zero_le_one]
          exact integral_integral_swap hFint
      _ = ∫ s in (0 : ℝ)..1, -(Lop fa h K (x + s • e) e) := by
          congr 1; funext s
          rw [Lop_apply hfa hh hM0 hM hKm hG hH, neg_neg,
            ← integral_add_right_eq_self (fun z' => lam fa h (K (z'.1 - (x + s • e))) z' e) (c s)]
          simp only [hF, hc, Prod.fst_add, add_sub_cancel_right]
      _ = -∫ s in (0 : ℝ)..1, Lop fa h K (x + s • e) e := intervalIntegral.integral_neg
  have hsub := integral_sub (hQi (x + e)) (hQi x)
  rw [htr (x + e), htr x]
  linarith [hkey, hsub]

/-! ### Continuity of `Lop`: continuous truncation near the singularity, uniform limit -/

/-- Continuous cutoff: zero on `‖y‖ ≤ 1/(n+2)`, one on `‖y‖ ≥ 2/(n+2)`, values in `[0,1]`. -/
def cut {d : ℕ} (n : ℕ) (y : Pos d) : ℝ := Real.smoothTransition (((n : ℝ) + 2) * ‖y‖ - 1)

theorem cut_continuous {d : ℕ} (n : ℕ) : Continuous (cut (d := d) n) :=
  Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_norm).sub continuous_const)

theorem cut_mem {d : ℕ} (n : ℕ) (y : Pos d) : 0 ≤ cut n y ∧ cut n y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutK_continuous {d : ℕ} {K : Pos d → Pos d} (hKc : ContinuousOn K {0}ᶜ) (n : ℕ) :
    Continuous fun y => cut n y • K y := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = 0
  · subst hy
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hev : (fun _ : Pos d => (0 : Pos d)) =ᶠ[𝓝 0] fun y => cut n y • K y := by
      filter_upwards [ball_mem_nhds (0 : Pos d) hr] with y hy
      rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hy
      have : cut n y = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])
      simp [this]
    exact continuousAt_const.congr hev
  · exact ((cut_continuous n).continuousAt).smul
      (hKc.continuousAt (isOpen_compl_singleton.mem_nhds hy))

theorem cutK_bounded {d : ℕ} {K : Pos d → Pos d} (hKc : ContinuousOn K {0}ᶜ) {CK : ℝ}
    (hKfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K y‖ ≤ CK) (n : ℕ) : ∃ B, ∀ y, ‖cut n y • K y‖ ≤ B := by
  obtain ⟨B1, hB1⟩ := (isCompact_closedBall (0 : Pos d) 1).exists_bound_of_continuousOn
    (cutK_continuous hKc n).continuousOn
  refine ⟨max B1 CK, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 1
  · exact (hB1 y (mem_closedBall_zero_iff.2 hy)).trans (le_max_left _ _)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_mem n y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_mem n y).2).trans
      ((hKfar y (not_le.1 hy).le).trans (le_max_right _ _))

theorem lam_continuous_kappa {d : ℕ} (fa h : Phase d → ℝ) (z' : Phase d) :
    Continuous fun κ : Pos d => lam fa h κ z' := by
  have hv : Continuous fun κ : Pos d => ((0 : Pos d), κ) := continuous_const.prodMk continuous_id
  unfold lam
  refine Continuous.add ((continuous_const_smul (h z')).comp ?_) (Continuous.smul (f := fun κ : Pos d => fderiv ℝ fa z' (0, κ)) ?_ continuous_const)
  · exact Continuous.clm_comp ((ContinuousLinearMap.apply ℝ ℝ :
      Phase d →L[ℝ] (Phase d →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.comp hv) continuous_const
  · exact (continuous_const (y := fderiv ℝ fa z')).clm_apply hv

theorem lam_sub {d : ℕ} (fa h : Phase d → ℝ) (κ₁ κ₂ : Pos d) (z' : Phase d) :
    lam fa h (κ₁ - κ₂) z' = lam fa h κ₁ z' - lam fa h κ₂ z' := by
  ext e
  have : ((0 : Pos d), κ₁ - κ₂) = ((0 : Pos d), κ₁) - (0, κ₂) := by simp
  simp only [sub_apply, lam_apply, this, map_sub]
  ring

/-- `∫ (‖D²f_a‖ + ‖Df_a‖) < ∞` from an integrable a.e. majorant. -/
theorem integrable_derivs {d : ℕ} {fa : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa) {g : Phase d → ℝ≥0∞}
    (hg : ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ fa) z‖ₑ + ‖fderiv ℝ fa z‖ₑ ≤ g z) (hgint : ∫⁻ z, g z ≠ ⊤) :
    Integrable fun z => ‖fderiv ℝ (fderiv ℝ fa) z‖ + ‖fderiv ℝ fa z‖ := by
  refine ⟨((measurable_fderiv ℝ (fderiv ℝ fa)).norm.add
    (hfa.continuous_fderiv one_ne_zero).measurable.norm).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖‖fderiv ℝ (fderiv ℝ fa) z‖ + ‖fderiv ℝ fa z‖‖ₑ < ⊤
  refine lt_of_le_of_lt (lintegral_mono_ae (hg.mono fun z hz => ?_)) hgint.lt_top
  have h1 := ENNReal.ofReal_add (norm_nonneg (fderiv ℝ (fderiv ℝ fa) z)) (norm_nonneg (fderiv ℝ fa z))
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity), h1, ofReal_norm, ofReal_norm]
  exact hz

/-- Truncated operator. -/
def LopN {d : ℕ} (fa h : Phase d → ℝ) (K : Pos d → Pos d) (n : ℕ) (x : Pos d) : Pos d →L[ℝ] ℝ :=
  -∫ z', lam fa h (cut n (z'.1 - x) • K (z'.1 - x)) z'

theorem lamN_bound {d : ℕ} {fa h : Phase d → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) {K : Pos d → Pos d} {n : ℕ} {B : ℝ}
    (hB : ∀ y, ‖cut n y • K y‖ ≤ B) (x : Pos d) (z' : Phase d) :
    ‖lam fa h (cut n (z'.1 - x) • K (z'.1 - x)) z'‖ ≤
      M * B * (‖fderiv ℝ (fderiv ℝ fa) z'‖ + ‖fderiv ℝ fa z'‖) := by
  refine (norm_lam_le fa h _ z' hM0 (hM z').1 (hM z').2).trans ?_
  have := hB (z'.1 - x)
  calc M * (‖cut n (z'.1 - x) • K (z'.1 - x)‖ * ‖fderiv ℝ (fderiv ℝ fa) z'‖) +
        M * (‖cut n (z'.1 - x) • K (z'.1 - x)‖ * ‖fderiv ℝ fa z'‖)
      = M * ‖cut n (z'.1 - x) • K (z'.1 - x)‖ *
          (‖fderiv ℝ (fderiv ℝ fa) z'‖ + ‖fderiv ℝ fa z'‖) := by ring
    _ ≤ M * B * (‖fderiv ℝ (fderiv ℝ fa) z'‖ + ‖fderiv ℝ fa z'‖) := by gcongr

theorem LopN_continuous {d : ℕ} {fa h : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa)
    (hh : ContDiff ℝ 1 h) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M)
    {K : Pos d → Pos d} (hKc : ContinuousOn K {0}ᶜ) {CK : ℝ}
    (hKfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K y‖ ≤ CK) {g : Phase d → ℝ≥0∞}
    (hg : ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ fa) z‖ₑ + ‖fderiv ℝ fa z‖ₑ ≤ g z) (hgint : ∫⁻ z, g z ≠ ⊤)
    (n : ℕ) : Continuous (LopN fa h K n) := by
  obtain ⟨B, hB⟩ := cutK_bounded hKc hKfar n
  unfold LopN
  refine (continuous_of_dominated
    (bound := fun z' => M * B * (‖fderiv ℝ (fderiv ℝ fa) z'‖ + ‖fderiv ℝ fa z'‖))
    (fun x => (lam_stronglyMeasurable hfa hh ((cutK_continuous hKc n).measurable.comp
      (measurable_fst.sub_const x)) measurable_id).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun z' => lamN_bound hM0 hM hB x z')
    ((integrable_derivs hfa hg hgint).const_mul _)
    (Eventually.of_forall fun z' => (lam_continuous_kappa fa h z').comp
      ((cutK_continuous hKc n).comp (continuous_const.sub continuous_id)))).neg

theorem kappa_bound {d : ℕ} (K : Pos d → Pos d) (n : ℕ) (y : Pos d) :
    ‖(1 - cut n y) • K y‖ₑ ≤ (ball (0 : Pos d) (2 / ((n : ℝ) + 2))).indicator (fun y => ‖K y‖ₑ) y := by
  by_cases hy : y ∈ ball (0 : Pos d) (2 / ((n : ℝ) + 2))
  · rw [indicator_of_mem hy, enorm_smul]
    have h1 : ‖(1 : ℝ) - cut n y‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by linarith [(cut_mem n y).2])]
      exact ENNReal.ofReal_le_one.2 (by linarith [(cut_mem n y).1])
    calc ‖(1 : ℝ) - cut n y‖ₑ * ‖K y‖ₑ ≤ 1 * ‖K y‖ₑ := by gcongr
      _ = ‖K y‖ₑ := one_mul _
  · rw [mem_ball_zero_iff, not_lt, div_le_iff₀ (by positivity)] at hy
    have : cut n y = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
    simp [this]

theorem lintegral_shift_le {d : ℕ} {φ : Pos d → ℝ≥0∞} (hφm : Measurable φ) {g : Phase d → ℝ≥0∞}
    (hgm : Measurable g) {Gv : ℝ≥0∞} (hgv : ∀ y : Pos d, ∫⁻ v : Pos d, g (y, v) ≤ Gv) (x : Pos d) :
    ∫⁻ z' : Phase d, φ (z'.1 - x) * g z' ≤ Gv * ∫⁻ y, φ y := by
  have := KineticRiesz.LaneA.phase_isAddRightInvariant (d := d)
  rw [← lintegral_add_right_eq_self (fun z' : Phase d => φ (z'.1 - x) * g z') ((x, 0) : Phase d)]
  simp only [Prod.fst_add, add_sub_cancel_right]
  rw [Measure.volume_eq_prod, lintegral_prod (fun p : Phase d => φ p.1 * g (p + ((x, 0) : Phase d)))
    ((hφm.comp measurable_fst).mul (hgm.comp (measurable_id.add_const _))).aemeasurable]
  calc ∫⁻ y, ∫⁻ v, φ (y, v).1 * g ((y, v) + ((x, 0) : Phase d))
      = ∫⁻ y, φ y * ∫⁻ v, g ((y, v) + ((x, 0) : Phase d)) := by
        congr 1; funext y
        have hm : Measurable fun v : Pos d => g ((y, v) + ((x, 0) : Phase d)) :=
          hgm.comp (measurable_prodMk_left.add_const _)
        exact lintegral_const_mul (φ y) hm
    _ ≤ ∫⁻ y, φ y * Gv := lintegral_mono fun y => by
        gcongr
        have := hgv (y + x)
        simpa [Prod.mk_add_mk] using this
    _ = Gv * ∫⁻ y, φ y := by rw [lintegral_mul_const _ hφm, mul_comm]

theorem Lop_sub_LopN_le {d : ℕ} {fa h : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa)
    (hh : ContDiff ℝ 1 h) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M)
    {K : Pos d → Pos d} (hKm : Measurable K) (hKc : ContinuousOn K {0}ᶜ) {CK : ℝ}
    (hKfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K y‖ ≤ CK)
    (hKnear : ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ < ⊤) {CG CH : ℝ≥0}
    (hG : ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ ≤ CG)
    (hH : ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ ≤ CH)
    {g : Phase d → ℝ≥0∞} (hgm : Measurable g)
    (hg : ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ fa) z‖ₑ + ‖fderiv ℝ fa z‖ₑ ≤ g z) (hgint : ∫⁻ z, g z ≠ ⊤)
    {Gv : ℝ≥0∞} (hgv : ∀ y : Pos d, ∫⁻ v : Pos d, g (y, v) ≤ Gv) (hGv : Gv ≠ ⊤) (n : ℕ)
    (x : Pos d) :
    ‖Lop fa h K x - LopN fa h K n x‖ ≤ (ENNReal.ofReal M * Gv *
      ∫⁻ y, (ball (0 : Pos d) (2 / ((n : ℝ) + 2))).indicator (fun y => ‖K y‖ₑ) y).toReal := by
  set φ : Pos d → ℝ≥0∞ := (ball (0 : Pos d) (2 / ((n : ℝ) + 2))).indicator (fun y => ‖K y‖ₑ)
    with hφ
  have hφm : Measurable φ := hKm.enorm.indicator measurableSet_ball
  obtain ⟨B, hB⟩ := cutK_bounded hKc hKfar n
  have hI1 := lam_integrable hfa hh hM0 hM hKm hG hH x
  have hI2 : Integrable fun z' => lam fa h (cut n (z'.1 - x) • K (z'.1 - x)) z' :=
    ((integrable_derivs hfa hg hgint).const_mul (M * B)).mono'
      (lam_stronglyMeasurable hfa hh ((cutK_continuous hKc n).measurable.comp
        (measurable_fst.sub_const x)) measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun z' => lamN_bound hM0 hM hB x z')
  have hsplit : ∀ z' : Phase d, lam fa h ((1 - cut n (z'.1 - x)) • K (z'.1 - x)) z' =
      lam fa h (K (z'.1 - x)) z' - lam fa h (cut n (z'.1 - x) • K (z'.1 - x)) z' := fun z' => by
    rw [← lam_sub, sub_smul, one_smul]
  have heq : Lop fa h K x - LopN fa h K n x =
      -∫ z', lam fa h ((1 - cut n (z'.1 - x)) • K (z'.1 - x)) z' := by
    simp_rw [hsplit]
    rw [integral_sub hI1 hI2, Lop, LopN]
    abel
  rw [heq, norm_neg]
  refine (norm_integral_le_lintegral_norm (μ := volume) _).trans (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGv) ?_) ?_)
  · refine ne_top_of_le_ne_top hKnear.ne ?_
    rw [← lintegral_indicator measurableSet_ball]
    have hr1 : 2 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact lintegral_mono (indicator_le_indicator_of_subset (ball_subset_ball hr1)
      (fun _ => zero_le))
  · calc ∫⁻ z', ENNReal.ofReal ‖lam fa h ((1 - cut n (z'.1 - x)) • K (z'.1 - x)) z'‖
        ≤ ∫⁻ z', ENNReal.ofReal M * (φ (z'.1 - x) * g z') := by
          refine lintegral_mono_ae (hg.mono fun z' hz' => ?_)
          have h1 := norm_lam_le fa h ((1 - cut n (z'.1 - x)) • K (z'.1 - x)) z' hM0 (hM z').1
            (hM z').2
          have h2 : ENNReal.ofReal ‖lam fa h ((1 - cut n (z'.1 - x)) • K (z'.1 - x)) z'‖ ≤
              ENNReal.ofReal M * (‖(1 - cut n (z'.1 - x)) • K (z'.1 - x)‖ₑ *
                (‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ + ‖fderiv ℝ fa z'‖ₑ)) := by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
              ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hM0]
            exact ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq (by ring)))
          exact h2.trans (by gcongr; exact kappa_bound K n _)
      _ = ENNReal.ofReal M * ∫⁻ z', φ (z'.1 - x) * g z' :=
          lintegral_const_mul _ ((hφm.comp (measurable_fst.sub_const x)).mul hgm)
      _ ≤ ENNReal.ofReal M * (Gv * ∫⁻ y, φ y) := by
          gcongr; exact lintegral_shift_le hφm hgm hgv x
      _ = ENNReal.ofReal M * Gv * ∫⁻ y, φ y := (mul_assoc _ _ _).symm

theorem tendsto_ball_kernel {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d} (hKm : Measurable K)
    (hKnear : ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ < ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ y, (ball (0 : Pos d) (2 / ((n : ℝ) + 2))).indicator
      (fun y => ‖K y‖ₑ) y) atTop (𝓝 0) := by
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have h0 : ∫⁻ _y : Pos d, (0 : ℝ≥0∞) = 0 := lintegral_zero
  rw [← h0]
  refine tendsto_lintegral_of_dominated_convergence ((ball (0 : Pos d) 1).indicator fun y => ‖K y‖ₑ)
    (fun n => hKm.enorm.indicator measurableSet_ball) (fun n => Eventually.of_forall fun y => ?_)
    ?_ ?_
  · have hr1 : 2 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact indicator_le_indicator_of_subset (ball_subset_ball hr1) (fun _ => zero_le) y
  · rw [lintegral_indicator measurableSet_ball]; exact hKnear.ne
  · have hne : ∀ᵐ y : Pos d, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with y hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖y‖)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hlt : 2 / ((n : ℝ) + 2) ≤ ‖y‖ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hN
      nlinarith
    have hy' : y ∉ ball (0 : Pos d) (2 / ((n : ℝ) + 2)) := by
      rw [mem_ball_zero_iff, not_lt]; exact hlt
    dsimp only
    rw [indicator_of_notMem hy']

theorem Lop_continuous {d : ℕ} (hd : 2 ≤ d) {fa h : Phase d → ℝ} (hfa : ContDiff ℝ 1 fa)
    (hh : ContDiff ℝ 1 h) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M)
    {K : Pos d → Pos d} (hKm : Measurable K) (hKc : ContinuousOn K {0}ᶜ) {CK : ℝ}
    (hKfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K y‖ ≤ CK)
    (hKnear : ∫⁻ y in ball (0 : Pos d) 1, ‖K y‖ₑ < ⊤) {CG CH : ℝ≥0}
    (hG : ∀ x : Pos d, ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ fa z'‖ₑ ≤ CG)
    (hH : ∀ x : Pos d,
      ∫⁻ z' : Phase d, ‖K (z'.1 - x)‖ₑ * ‖fderiv ℝ (fderiv ℝ fa) z'‖ₑ ≤ CH)
    {g : Phase d → ℝ≥0∞} (hgm : Measurable g)
    (hg : ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ fa) z‖ₑ + ‖fderiv ℝ fa z‖ₑ ≤ g z) (hgint : ∫⁻ z, g z ≠ ⊤)
    {Gv : ℝ≥0∞} (hgv : ∀ y : Pos d, ∫⁻ v : Pos d, g (y, v) ≤ Gv) (hGv : Gv ≠ ⊤) :
    Continuous (Lop fa h K) := by
  have hT : TendstoUniformly (fun n => LopN fa h K n) (Lop fa h K) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => (ENNReal.ofReal M * Gv * ∫⁻ y, (ball (0 : Pos d)
        (2 / ((n : ℝ) + 2))).indicator (fun y => ‖K y‖ₑ) y).toReal) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M * Gv) (tendsto_ball_kernel hd hKm hKnear)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGv))
      rw [mul_zero] at h2
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
      rw [ENNReal.toReal_zero] at h3
      exact h3
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_eq_norm]
    exact (Lop_sub_LopN_le hfa hh hM0 hM hKm hKc hKfar hKnear hG hH hgm hg hgint hgv hGv n x).trans_lt
      hn
  exact hT.continuous (Eventually.of_forall fun n =>
    LopN_continuous hfa hh hM0 hM hKc hKfar hg hgint n).frequently

/-- `C¹` from the integral form of the increment with a continuous candidate derivative. -/
theorem hasFDerivAt_of_increment {d : ℕ} {Ψ : Pos d → ℝ} {L : Pos d → (Pos d →L[ℝ] ℝ)}
    (hL : Continuous L) (hdiff : ∀ x e, Ψ (x + e) - Ψ x = ∫ s in (0 : ℝ)..1, L (x + s • e) e)
    (x : Pos d) : HasFDerivAt Ψ (L x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδL⟩ := Metric.continuousAt_iff.1 hL.continuousAt ε hε
  filter_upwards [ball_mem_nhds (0 : Pos d) hδ] with e he
  rw [mem_ball_zero_iff] at he
  have hcont : Continuous fun s : ℝ => L (x + s • e) e :=
    (hL.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hrw : Ψ (x + e) - Ψ x - L x e = ∫ s in (0 : ℝ)..1, (L (x + s • e) e - L x e) := by
    rw [hdiff x e, intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp
  rw [hrw]
  have hb : ∀ s ∈ Ι (0 : ℝ) 1, ‖L (x + s • e) e - L x e‖ ≤ ε * ‖e‖ := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hd : dist (x + s • e) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) he
    have := hδL hd
    rw [dist_eq_norm] at this
    rw [← sub_apply]
    exact ((L (x + s • e) - L x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right this.le (norm_nonneg _))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using this

end KineticRiesz.LaneE.BC1

namespace KineticRiesz.LaneE

open KineticRiesz.Fluct

/-- linBackward#BC1 (l.3237-3251, `ε = 1`): `B_a` maps `C_b^1` to `C_b^1`, uniformly in
`a ∈ [0,T]`: `B_a h` is `C¹` and `sup|B_a h| + sup|D B_a h| ≤ C ‖h‖_{C_b^1}`. -/
theorem linBackward_BC1 {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, ∀ a ∈ Icc (0 : ℝ) T, ∀ h : Phase d → ℝ, ContDiff ℝ 1 h → ∀ M : ℝ,
      (∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) →
        ContDiff ℝ 1 (linSource K (f a) h) ∧
        ∀ z, |linSource K (f a) h z| ≤ C * M ∧ ‖fderiv ℝ (linSource K (f a) h) z‖ ≤ C * M := by
  obtain ⟨C0B, hC0B⟩ := linBackward_B0 hd hK2 hs hKb hr hw hf hT hsol
  obtain ⟨CG, hCG⟩ := KineticRiesz.LaneA.kernelGradBound hd hK2 hs hKb hr hw hsol
  obtain ⟨CH, hCH⟩ := KineticRiesz.LaneA.kernelHessBound hd hK2 hs hKb hr hw hsol
  obtain ⟨Cw, hCw⟩ := hsol.weighted
  obtain ⟨Msh, hMsh, hMshle⟩ := KineticRiesz.LaneA.lintegral_shear_le hd hw
  have hWt := KineticRiesz.LaneA.lintegral_weight_ne_top hw
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hKc : ContinuousOn K {0}ᶜ := hK2.continuousOn
  have hKfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖K y‖ ≤ CK := fun y hy => by
    have h0 := (hKb 0 (by norm_num)).2 y hy
    rwa [norm_iteratedFDeriv_zero] at h0
  have hKnear := KineticRiesz.LaneA.lintegral_ball_kernel_lt_top hd hK2 hKb hr
  have hwc : Continuous w := hw.2.1.continuous
  refine ⟨max C0B ((CH : ℝ) + CG), fun a ha h hh M hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  obtain ⟨hfa, hDL⟩ := hsol.regular a ha
  set C' : ℝ := max Cw 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hwm : Measurable fun z : Phase d => ENNReal.ofReal (w (z.1 - a • z.2, z.2)) :=
    ENNReal.measurable_ofReal.comp (hwc.measurable.comp
      ((measurable_fst.sub (measurable_snd.const_smul a)).prodMk measurable_snd))
  set g : Phase d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (2 * C') * ENNReal.ofReal (w (z.1 - a • z.2, z.2)) with hgdef
  have hgm : Measurable g := hwm.const_mul _
  have hg : ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ (f a)) z‖ₑ + ‖fderiv ℝ (f a) z‖ₑ ≤ g z := by
    filter_upwards [(hCw a ha).2.2] with z hz
    have hwz : 0 < w (z.1 - a • z.2, z.2) := hw.1 _
    have e1 : ‖fderiv ℝ (fderiv ℝ (f a)) z‖ ≤ C' * w (z.1 - a • z.2, z.2) :=
      hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwz.le)
    have e2 : ‖fderiv ℝ (f a) z‖ ≤ C' * w (z.1 - a • z.2, z.2) :=
      ((hCw a ha).2.1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwz.le)
    rw [hgdef]
    dsimp only
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hgint : ∫⁻ z, g z ≠ ⊤ := by
    rw [hgdef, lintegral_const_mul _ hwm]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hwm.aemeasurable]
    have htr : ∀ v : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal (w (y - a • v, v)) =
        ∫⁻ y : Pos d, ENNReal.ofReal (w (y, v)) := fun v =>
      lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (w (y, v))) (a • v)
    simp only [htr]
    exact hWt
  have hgv : ∀ y : Pos d, ∫⁻ v : Pos d, g (y, v) ≤ ENNReal.ofReal (2 * C') * Msh := by
    intro y
    have hm : Measurable fun v : Pos d => ENNReal.ofReal (w (y - a • v, v)) :=
      hwm.comp measurable_prodMk_left
    show ∫⁻ v, ENNReal.ofReal (2 * C') * ENNReal.ofReal (w (y - a • v, v)) ≤ _
    rw [lintegral_const_mul _ hm]
    gcongr
    exact hMshle a y
  have hGv : ENNReal.ofReal (2 * C') * Msh ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMsh
  have hint : ∀ x' : Pos d, Integrable fun z' : Phase d =>
      fderiv ℝ (f a) z' (0, K (z'.1 - x')) * h z' := fun x' =>
    (hC0B a ha h hh.continuous.measurable M (fun z => (hM z).1) ((x', 0) : Phase d)).1
  have hLc := BC1.Lop_continuous hd hfa hh hM0 hM hKm hKc hKfar hKnear (hCG a ha) (hCH a ha) hgm
    hg hgint hgv hGv
  set Ψ : Pos d → ℝ := fun x' => -∫ z', fderiv ℝ (f a) z' (0, K (z'.1 - x')) * h z' with hΨdef
  have hΨ : ∀ x, HasFDerivAt Ψ (BC1.Lop (f a) h K x) x :=
    BC1.hasFDerivAt_of_increment hLc fun x e =>
      BC1.diff_eq_integral_Lop hfa hDL hh hM0 hM hKm (hCG a ha) (hCH a ha) hint x e
  have hψ : linSource K (f a) h = fun z => Ψ z.1 := rfl
  have hψd : ∀ z, HasFDerivAt (linSource K (f a) h)
      ((BC1.Lop (f a) h K z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) z := fun z => by
    rw [hψ]; exact (hΨ z.1).comp z hasFDerivAt_fst
  have hfd : fderiv ℝ (linSource K (f a) h) =
      fun z => (BC1.Lop (f a) h K z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) :=
    funext fun z => (hψd z).fderiv
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun z => (hψd z).differentiableAt, ?_⟩, fun z => ⟨?_, ?_⟩⟩
  · rw [hfd]; exact (hLc.comp continuous_fst).clm_comp continuous_const
  · exact (hC0B a ha h hh.continuous.measurable M (fun z => (hM z).1) z).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)
  · rw [hfd]
    calc ‖(BC1.Lop (f a) h K z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))‖
        ≤ ‖BC1.Lop (f a) h K z.1‖ * ‖ContinuousLinearMap.fst ℝ (Pos d) (Pos d)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖BC1.Lop (f a) h K z.1‖ * 1 := by
          gcongr; exact ContinuousLinearMap.norm_fst_le _ _ _
      _ ≤ M * ((CH : ℝ) + CG) := by
          rw [mul_one]; exact BC1.norm_Lop_le hM0 hM hKm (hCG a ha) (hCH a ha) z.1
      _ ≤ max C0B ((CH : ℝ) + CG) * M := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM0

end KineticRiesz.LaneE
