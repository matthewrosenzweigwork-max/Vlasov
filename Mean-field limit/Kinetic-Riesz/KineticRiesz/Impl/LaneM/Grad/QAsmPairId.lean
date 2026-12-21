module

public import KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov

/-!
# prop:gradient G8, node B2c: the exact shift identity `∫ kernel∘Φ - ∫ kernel = ∫ kernel∘Φ · (β - J β∘Φ)`

Author M (Lane M). Generic. For a bilinear pairing `Θ : F →L E₂ →L (E₁ →L ℝ)`, a kernel `κ`, a position map `X` and a density `β`:
`∫ Θ(κ(y - X(Φ c)))(β c) α₀ dc - ∫ Θ(κ(y - X c))(β c) α₀ dc = ∫ Θ(κ(y - X(Φ c)))(β c - J(c) • β(Φ c)) α₀ dc`,
by the slice change of variables `slice_cov` applied to the scalar `g(c) = Θ(κ(y - X c))(β c) α₀` (so the vector defect
`D = β - J β∘Φ` appears only after linearity of `Θ`). This is the exact form behind the source's `p̃ - p` (R) term without Young.
Also: `integrable_jac_smul_comp`, integrability of `J • h∘Φ` for vector-valued `h` (needed to split the integral).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmPairId

open MeasureTheory Set KineticRiesz KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
open scoped NNReal ENNReal

variable {d : ℕ}

/-- `J • h ∘ Φ` is integrable for integrable `h` (vector-valued; slice-wise `exists_eps_lintegral` and Tonelli). -/
theorem integrable_jac_smul_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : Pos d → Pos d → Pos d) (ε : ℝ≥0),
      Continuous (Function.uncurry e) → (∀ x, LipschitzWith ε (e x)) → ε ≤ ε₀ →
      ∀ h : Phase d → E, Measurable h → Integrable h →
        Integrable (fun z => sliceJac e z • h (slicePhi e z)) := by
  obtain ⟨ε₂, h02, h12, hlint⟩ := exists_eps_lintegral (volume : Measure (Pos d)) (E := Pos d)
  refine ⟨ε₂, h02, h12, fun e ε hc he hε h hhm hhi => ?_⟩
  have hlt : ε < 1 := hε.trans_lt h12
  have hJm := measurable_sliceJac hc
  have hΦm := measurable_slicePhi hc
  have hjc := jacConst_nonneg (E := Pos d)
  set Jb : ℝ := 1 + jacConst (Pos d) with hJb
  have hJbd : ∀ x : Pos d, ∀ᵐ v ∂(volume : Measure (Pos d)), sliceJac e (x, v) ≤ Jb := fun x => by
    filter_upwards [ae_abs_jac_sub_one_le (volume : Measure (Pos d)) (he x) hlt] with v hv
    have h1 : sliceJac e (x, v) - 1 ≤ jacConst (Pos d) * ‖fderiv ℝ (e x) v‖ := (abs_le.1 hv.1).2
    have h2 : jacConst (Pos d) * ‖fderiv ℝ (e x) v‖ ≤ jacConst (Pos d) * 1 :=
      mul_le_mul_of_nonneg_left (hv.2.trans (by exact_mod_cast hlt.le)) hjc
    simp only [hJb]; linarith
  have hkm : Measurable fun z => sliceJac e z • h (slicePhi e z) := hJm.smul (hhm.comp hΦm)
  have hvol : (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume :=
    Measure.volume_eq_prod _ _
  refine ⟨hkm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hgfin : ∫⁻ z, ‖h z‖ₑ < ⊤ := hhi.2
  have hG : Measurable fun z => ‖h z‖ₑ := hhm.enorm
  calc ∫⁻ z, ‖sliceJac e z • h (slicePhi e z)‖ₑ
      = ∫⁻ x, ∫⁻ v, ‖sliceJac e (x, v) • h (x, v + e x v)‖ₑ := by
        rw [hvol, lintegral_prod _ (hkm.enorm.aemeasurable)]
        rfl
    _ ≤ ∫⁻ x, ENNReal.ofReal Jb * (2 * ∫⁻ v, ‖h (x, v)‖ₑ) := by
        refine lintegral_mono fun x => ?_
        have hGx : Measurable fun v : Pos d => ‖h (x, v)‖ₑ := hG.comp measurable_prodMk_left
        calc ∫⁻ v, ‖sliceJac e (x, v) • h (x, v + e x v)‖ₑ
            ≤ ∫⁻ v, ENNReal.ofReal Jb * ‖h (x, v + e x v)‖ₑ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hJbd x] with v hv
              rw [enorm_smul]
              refine mul_le_mul' ?_ le_rfl
              rw [Real.enorm_eq_ofReal (show 0 ≤ sliceJac e (x, v) from abs_nonneg _)]
              exact ENNReal.ofReal_le_ofReal hv
          _ = ENNReal.ofReal Jb * ∫⁻ v, ‖h (x, v + e x v)‖ₑ :=
              lintegral_const_mul _ (hGx.comp (continuous_id.add (he x).continuous).measurable)
          _ ≤ ENNReal.ofReal Jb * (2 * ∫⁻ v, ‖h (x, v)‖ₑ) :=
              mul_le_mul' le_rfl (hlint (e x) ε (he x) hε _ hGx).1
    _ = ENNReal.ofReal Jb * (2 * ∫⁻ z, ‖h z‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), hvol,
          lintegral_prod _ hG.aemeasurable]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hgfin)

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]

-- Register the existing dual norm once for the triple map.
local instance : NormedAddCommGroup (E₁ →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E₁ →L[ℝ] ℝ) := inferInstance

/-- The scalar kernel `c ↦ Θ(κ(y - X c))(β c) α₀` is measurable. -/
theorem measurable_pairKernel (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ) {κ : Pos d → F} (hκ : Measurable κ)
    {X : Phase d → Pos d} (hX : Measurable X) {β : Phase d → E₂} (hβ : Measurable β) (α₀ : E₁)
    (y : Pos d) : Measurable fun c => Θ (κ (y - X c)) (β c) α₀ := by
  have hc : Continuous fun p : F × E₂ => Θ p.1 p.2 α₀ :=
    (ContinuousLinearMap.apply ℝ ℝ α₀).continuous.comp Θ.continuous₂
  have h2 : Measurable fun c => ((κ (y - X c), β c) : F × E₂) :=
    (hκ.comp (measurable_const.sub hX)).prodMk hβ
  exact hc.measurable.comp h2

theorem abs_pairKernel_le (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ) {κ : Pos d → F} {Mκ : ℝ}
    (hκb : ∀ y, ‖κ y‖ ≤ Mκ) (Y : Phase d → Pos d) (β : Phase d → E₂) (α₀ : E₁) (y : Pos d)
    (c : Phase d) : |Θ (κ (y - Y c)) (β c) α₀| ≤ ‖Θ‖ * Mκ * ‖β c‖ * ‖α₀‖ := by
  have h1 : ‖Θ (κ (y - Y c)) (β c) α₀‖ ≤ ‖Θ (κ (y - Y c))‖ * ‖β c‖ * ‖α₀‖ := by
    calc ‖Θ (κ (y - Y c)) (β c) α₀‖ ≤ ‖Θ (κ (y - Y c)) (β c)‖ * ‖α₀‖ :=
          (Θ (κ (y - Y c)) (β c)).le_opNorm α₀
      _ ≤ ‖Θ (κ (y - Y c))‖ * ‖β c‖ * ‖α₀‖ :=
          mul_le_mul_of_nonneg_right ((Θ (κ (y - Y c))).le_opNorm (β c)) (norm_nonneg _)
  have h3 : ‖Θ (κ (y - Y c))‖ ≤ ‖Θ‖ * Mκ :=
    (Θ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hκb _) (norm_nonneg _))
  rw [← Real.norm_eq_abs]
  refine h1.trans ?_
  calc ‖Θ (κ (y - Y c))‖ * ‖β c‖ * ‖α₀‖ ≤ ‖Θ‖ * Mκ * ‖β c‖ * ‖α₀‖ := by gcongr

/-- **B2c.** The exact shift identity (see the file header). -/
theorem shift_identity [MeasurableSpace E₁] :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ (e : Pos d → Pos d → Pos d) (ε : ℝ≥0),
      Continuous (Function.uncurry e) → (∀ x, LipschitzWith ε (e x)) → ε ≤ ε₀ →
      ∀ (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ) (κ : Pos d → F) (Mκ : ℝ), Measurable κ → (∀ y, ‖κ y‖ ≤ Mκ) →
      ∀ (X : Phase d → Pos d), Measurable X → ∀ (β : Phase d → E₂), Measurable β → Integrable β →
      ∀ (α₀ : E₁) (y : Pos d),
        (∫ c, Θ (κ (y - X (slicePhi e c))) (β c) α₀) - ∫ c, Θ (κ (y - X c)) (β c) α₀ =
          ∫ c, Θ (κ (y - X (slicePhi e c))) (β c - sliceJac e c • β (slicePhi e c)) α₀ := by
  obtain ⟨ε₁, h1, -, hcov⟩ := slice_cov (d := d)
  refine ⟨ε₁, h1, fun e ε hc he hε Θ κ Mκ hκ hκb X hX β hβ hβi α₀ y => ?_⟩
  have hΦ := measurable_slicePhi hc
  set g : Phase d → ℝ := fun c => Θ (κ (y - X c)) (β c) α₀ with hg
  have hgm : Measurable g := measurable_pairKernel Θ hκ hX hβ α₀ y
  have hgi : Integrable g := by
    refine Integrable.mono' (hβi.norm.const_mul (‖Θ‖ * Mκ * ‖α₀‖)) hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun c => ?_)
    rw [Real.norm_eq_abs]
    have := abs_pairKernel_le Θ hκb X β α₀ y c
    calc |g c| ≤ ‖Θ‖ * Mκ * ‖β c‖ * ‖α₀‖ := this
      _ = ‖Θ‖ * Mκ * ‖α₀‖ * ‖β c‖ := by ring
  obtain ⟨hJi, hJe⟩ := hcov e ε hc he hε g hgm hgi
  set h1 : Phase d → ℝ := fun c => Θ (κ (y - X (slicePhi e c))) (β c) α₀ with hh1
  have hh1m : Measurable h1 := measurable_pairKernel Θ hκ (hX.comp hΦ) hβ α₀ y
  have hh1i : Integrable h1 := by
    refine Integrable.mono' (hβi.norm.const_mul (‖Θ‖ * Mκ * ‖α₀‖)) hh1m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun c => ?_)
    rw [Real.norm_eq_abs]
    have := abs_pairKernel_le Θ hκb (fun c => X (slicePhi e c)) β α₀ y c
    calc |h1 c| ≤ ‖Θ‖ * Mκ * ‖β c‖ * ‖α₀‖ := this
      _ = ‖Θ‖ * Mκ * ‖α₀‖ * ‖β c‖ := by ring
  have hpt : ∀ c, h1 c - sliceJac e c * g (slicePhi e c) =
      Θ (κ (y - X (slicePhi e c))) (β c - sliceJac e c • β (slicePhi e c)) α₀ := fun c => by
    simp only [hh1, hg, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
  rw [hJe, ← integral_sub hh1i hJi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun c => hpt c)

end KineticRiesz.Impl.LaneM.Grad.QAsmPairId
