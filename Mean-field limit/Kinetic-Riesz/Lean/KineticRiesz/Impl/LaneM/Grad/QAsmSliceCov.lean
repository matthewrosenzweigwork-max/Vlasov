module

public import KineticRiesz.Impl.LaneC.PropGradientFineDual
public import KineticRiesz.Impl.LaneC.PropGradientFineCov
public import KineticRiesz.Frozen.Shared.Phase

/-!
# prop:gradient G8, node B2a: change of variables for a velocity-slice shift of phase space

Author M (Lane M); reuse of E's generic `exists_eps_cov`, `exists_eps_lintegral`, `ae_abs_jac_sub_one_le`
(`PropGradientFineCov`, `PropGradientFineJac`, staged), no new carrier.

`Φ(x, v) = (x, v + e(x, v))` with `v ↦ e(x, v)` `ε`-Lipschitz for every `x` (`ε ≤ ε₀`) and `e` jointly continuous. The velocity
shift `U` of the source is only Lipschitz per slice (the `x`-Lipschitz constant is `≲ N^{-δ/4}/H`, not small), so the change of
variables is done on every slice `{x} × ℝ^d` and integrated in `x` (Fubini):
`∫ g = ∫ J · g ∘ Φ`, `J(x, v) = |det ∂_v(v + e(x, v))|`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov

open MeasureTheory Set KineticRiesz KineticRiesz.Impl.LaneC.PropGradientAux
open scoped NNReal ENNReal

variable {d : ℕ}

/-- `Φ(x, v) = (x, v + e x v)`. -/
@[expose] def slicePhi (e : Pos d → Pos d → Pos d) (z : Phase d) : Phase d := (z.1, z.2 + e z.1 z.2)

/-- `J(x, v) = |det ∂_v (v + e x v)|`. -/
@[expose] def sliceJac (e : Pos d → Pos d → Pos d) (z : Phase d) : ℝ :=
  |(fderiv ℝ (fun v => v + e z.1 v) z.2).det|

theorem measurable_slicePhi {e : Pos d → Pos d → Pos d} (hc : Continuous (Function.uncurry e)) :
    Measurable (slicePhi e) :=
  (continuous_fst.prodMk (continuous_snd.add hc)).measurable

theorem measurable_sliceJac {e : Pos d → Pos d → Pos d} (hc : Continuous (Function.uncurry e)) :
    Measurable (sliceJac e) := by
  have hf : Continuous (Function.uncurry fun (x : Pos d) (v : Pos d) => v + e x v) :=
    continuous_snd.add hc
  exact continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv_with_param ℝ hf))

/-- **B2a.** Slice-wise change of variables with the a.e. Jacobian, integrated in `x`. -/
theorem slice_cov :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : Pos d → Pos d → Pos d) (ε : ℝ≥0),
      Continuous (Function.uncurry e) → (∀ x, LipschitzWith ε (e x)) → ε ≤ ε₀ →
      ∀ g : Phase d → ℝ, Measurable g → Integrable g →
        Integrable (fun z => sliceJac e z * g (slicePhi e z)) ∧
        ∫ z, g z = ∫ z, sliceJac e z * g (slicePhi e z) := by
  obtain ⟨ε₁, h01, h11, hcov⟩ := exists_eps_cov (volume : Measure (Pos d)) (E := Pos d)
  obtain ⟨ε₂, h02, h12, hlint⟩ := exists_eps_lintegral (volume : Measure (Pos d)) (E := Pos d)
  refine ⟨min ε₁ ε₂, lt_min h01 h02, (min_le_left _ _).trans_lt h11,
    fun e ε hc he hε g hgm hgi => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := hε.trans (min_le_right _ _)
  have hlt : ε < 1 := hε1.trans_lt h11
  have hJm := measurable_sliceJac hc
  have hΦm := measurable_slicePhi hc
  set Jb : ℝ := 1 + jacConst (Pos d) with hJb
  have hjc := jacConst_nonneg (E := Pos d)
  have hJbd : ∀ x : Pos d, ∀ᵐ v ∂(volume : Measure (Pos d)), sliceJac e (x, v) ≤ Jb := fun x => by
    filter_upwards [ae_abs_jac_sub_one_le (volume : Measure (Pos d)) (he x) hlt] with v hv
    have h1 : sliceJac e (x, v) - 1 ≤ jacConst (Pos d) * ‖fderiv ℝ (e x) v‖ := (abs_le.1 hv.1).2
    have h2 : jacConst (Pos d) * ‖fderiv ℝ (e x) v‖ ≤ jacConst (Pos d) * 1 :=
      mul_le_mul_of_nonneg_left (hv.2.trans (by exact_mod_cast hlt.le)) hjc
    simp only [hJb]; linarith
  have hhm : Measurable (fun z => sliceJac e z * g (slicePhi e z)) :=
    hJm.mul (hgm.comp hΦm)
  have hvol : (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume :=
    Measure.volume_eq_prod _ _
  have hint : Integrable (fun z => sliceJac e z * g (slicePhi e z)) := by
    refine ⟨hhm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hgfin : ∫⁻ z, ‖g z‖ₑ < ⊤ := hgi.2
    have hG : Measurable fun z => ‖g z‖ₑ := hgm.enorm
    calc ∫⁻ z, ‖sliceJac e z * g (slicePhi e z)‖ₑ
        = ∫⁻ x, ∫⁻ v, ‖sliceJac e (x, v) * g (x, v + e x v)‖ₑ := by
          rw [hvol, lintegral_prod _ (hhm.enorm.aemeasurable)]
          rfl
      _ ≤ ∫⁻ x, ENNReal.ofReal Jb * (2 * ∫⁻ v, ‖g (x, v)‖ₑ) := by
          refine lintegral_mono fun x => ?_
          have hGx : Measurable fun v : Pos d => ‖g (x, v)‖ₑ := hG.comp measurable_prodMk_left
          calc ∫⁻ v, ‖sliceJac e (x, v) * g (x, v + e x v)‖ₑ
              ≤ ∫⁻ v, ENNReal.ofReal Jb * ‖g (x, v + e x v)‖ₑ := by
                refine lintegral_mono_ae ?_
                filter_upwards [hJbd x] with v hv
                rw [enorm_mul]
                refine mul_le_mul' ?_ le_rfl
                rw [Real.enorm_eq_ofReal (show 0 ≤ sliceJac e (x, v) from abs_nonneg _)]
                exact ENNReal.ofReal_le_ofReal hv
            _ = ENNReal.ofReal Jb * ∫⁻ v, ‖g (x, v + e x v)‖ₑ :=
                lintegral_const_mul _ (hGx.comp (continuous_id.add (he x).continuous).measurable)
            _ ≤ ENNReal.ofReal Jb * (2 * ∫⁻ v, ‖g (x, v)‖ₑ) :=
                mul_le_mul' le_rfl (hlint (e x) ε (he x) hε2 _ hGx).1
      _ = ENNReal.ofReal Jb * (2 * ∫⁻ z, ‖g z‖ₑ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), hvol,
            lintegral_prod _ hG.aemeasurable]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (by norm_num) hgfin)
  refine ⟨hint, ?_⟩
  rw [hvol, integral_prod _ (hvol ▸ hgi), integral_prod _ (hvol ▸ hint)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact hcov (e x) ε (he x) hε1 (fun v => g (x, v))

end KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
