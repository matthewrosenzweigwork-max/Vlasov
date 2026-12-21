module

public import KineticRiesz.Shared.Basic
public import KineticRiesz.Shared.Vlasov
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.LaneE.Duhamel

/-!
# Lane E checked helpers: nodes linBackward#B0 and linBackward#unique

Consumes `KineticRiesz.LaneA.kernelGradBound` (A, 0beb0a1d…) and the Lane E Duhamel helpers. The
gate cannot import Workers modules, so this block is replayed in the development workspace
(A's block, then Duhamel.lean's block, then this block, each byte-identical after its imports).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.LaneE

open KineticRiesz.Fluct

/-- linBackward#B0 (l.3244-3252, `ε = 1`, zero order): `|B_a h| ≤ C sup|h|` uniformly in
`a ∈ [0,T]`, with the integrand integrable. Depends on A:kernelGradBound. -/
theorem linBackward_B0 {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, ∀ a ∈ Icc (0 : ℝ) T, ∀ h : Phase d → ℝ, Measurable h → ∀ M : ℝ, (∀ z, |h z| ≤ M) →
      ∀ z : Phase d,
        Integrable (fun z' => fderiv ℝ (f a) z' (0, K (z'.1 - z.1)) * h z') ∧
        |linSource K (f a) h z| ≤ C * M := by
  obtain ⟨C, hC⟩ := KineticRiesz.LaneA.kernelGradBound hd hK2 hs hKb hr hw hsol
  refine ⟨C, fun a ha h hh M hM z => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfd : Continuous (fderiv ℝ (f a)) :=
    (hsol.regular a ha).1.continuous_fderiv one_ne_zero
  set F : Phase d → ℝ := fun z' => fderiv ℝ (f a) z' (0, K (z'.1 - z.1)) * h z' with hF
  have hFm : AEStronglyMeasurable F volume := by
    have h1 : StronglyMeasurable fun z' => fderiv ℝ (f a) z' := hfd.stronglyMeasurable
    have h2 : StronglyMeasurable fun z' : Phase d => ((0 : Pos d), K (z'.1 - z.1)) :=
      (measurable_const.prodMk (hKm.comp (measurable_fst.sub_const _))).stronglyMeasurable
    have h3 := (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (h1.prodMk h2)
    exact h3.aestronglyMeasurable.mul hh.aestronglyMeasurable
  have hpt : ∀ z', ‖F z'‖ₑ ≤ ENNReal.ofReal M * (‖K (z'.1 - z.1)‖ₑ * ‖fderiv ℝ (f a) z'‖ₑ) := by
    intro z'
    have h1 : ‖fderiv ℝ (f a) z' (0, K (z'.1 - z.1))‖ ≤
        ‖fderiv ℝ (f a) z'‖ * ‖K (z'.1 - z.1)‖ := by
      refine ((fderiv ℝ (f a) z').le_opNorm _).trans (le_of_eq ?_)
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have h2 : ‖F z'‖ ≤ M * (‖K (z'.1 - z.1)‖ * ‖fderiv ℝ (f a) z'‖) := by
      rw [hF, norm_mul]
      calc ‖fderiv ℝ (f a) z' (0, K (z'.1 - z.1))‖ * ‖h z'‖
          ≤ (‖fderiv ℝ (f a) z'‖ * ‖K (z'.1 - z.1)‖) * M :=
            mul_le_mul h1 (by simpa using hM z') (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = M * (‖K (z'.1 - z.1)‖ * ‖fderiv ℝ (f a) z'‖) := by ring
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul hM0]
    exact ENNReal.ofReal_le_ofReal h2
  have hlint : ∫⁻ z', ‖F z'‖ₑ ≤ ENNReal.ofReal M * C := by
    calc ∫⁻ z', ‖F z'‖ₑ
        ≤ ∫⁻ z', ENNReal.ofReal M * (‖K (z'.1 - z.1)‖ₑ * ‖fderiv ℝ (f a) z'‖ₑ) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal M * ∫⁻ z', ‖K (z'.1 - z.1)‖ₑ * ‖fderiv ℝ (f a) z'‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * C := mul_le_mul' le_rfl (hC a ha z.1)
  have hfin : ∫⁻ z', ‖F z'‖ₑ < ∞ :=
    hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  refine ⟨⟨hFm, hfin⟩, ?_⟩
  have hint : |∫ z', F z'| ≤ M * C := by
    have := norm_integral_le_lintegral_norm (μ := (volume : Measure (Phase d))) F
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have hle : ∫⁻ z', ENNReal.ofReal ‖F z'‖ ≤ ENNReal.ofReal (M * C) := by
      simp_rw [ofReal_norm]
      rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_coe_nnreal]
      exact hlint
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 C.2) hle
  rw [linSource, abs_neg]
  calc |∫ z', fderiv ℝ (f a) z' (0, K (z'.1 - z.1)) * h z'| = |∫ z', F z'| := rfl
    _ ≤ M * C := hint
    _ = (C : ℝ) * M := mul_comm _ _

/-- linBackward#unique (l.3265, "uniqueness"): two Duhamel solutions in the `C_b^1`-bounded class
coincide. Depends on linBackward#B0 only. -/
theorem linBackward_unique {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) (t : Icc (0 : ℝ) T) (g : Phase d → ℝ)
    {G G' : Icc (0 : ℝ) t → Phase d → ℝ} (hG : BackwardSolves K T (fun t => f t) Zf t g G)
    (hG' : BackwardSolves K T (fun t => f t) Zf t g G') : G = G' :=
  unique_of_B0 (linBackward_B0 hd hK2 hs hKb hr hw hf hT hsol) t g hG hG'

end KineticRiesz.LaneE
