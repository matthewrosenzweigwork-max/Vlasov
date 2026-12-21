module

public import KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov

/-!
# prop:gradient G8, node B2b: the pointwise a.e. defect bound `|p - J p∘Φ| ≤ C ω (|e| + |∂_v e|)`

Author M (Lane M); generic. Wraps E's `ae_norm_sub_jac_smul_le` (staged) on every `x`-slice and turns the weighted-Lipschitz
hypothesis on `p` and the weight comparison along `Φ` into the bound that B1 consumes (`D = p - J p∘Φ`, source l.2650-2652).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmDefect

open MeasureTheory Set KineticRiesz KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
open scoped NNReal ENNReal

variable {d : ℕ}

theorem norm_sub_slicePhi (e : Pos d → Pos d → Pos d) (x v : Pos d) :
    ‖((x, v) : Phase d) - slicePhi e (x, v)‖ = ‖e x v‖ := by
  simp only [slicePhi, Prod.mk_sub_mk, sub_self, sub_add_cancel_left, Prod.norm_def, norm_zero,
    norm_neg]
  exact max_eq_right (norm_nonneg _)

/-- **B2b.** For `p` with `‖p c‖ ≤ Cp ω c` and `‖p c - p c'‖ ≤ Cp ω c ‖c - c'‖` (`‖c - c'‖ ≤ R`), the weight comparison
`ω (Φ z) ≤ Cw ω z`, and `e` slice-`ε`-Lipschitz, `ε < 1`, `‖e‖ ≤ R`: for every `x`, a.e. in `v`,
`‖p(x,v) - J(x,v) • p(Φ(x,v))‖ ≤ Cp ω(x,v) (‖e x v‖ + jacConst · Cw · ‖∂_v e x v‖)`. -/
theorem defect_bound_ae {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Phase d → F) (ω : Phase d → ℝ) (Cp Cw R : ℝ) (hCp : 0 ≤ Cp)
    (hp : ∀ c, ‖p c‖ ≤ Cp * ω c)
    (hlip : ∀ c c' : Phase d, ‖c - c'‖ ≤ R → ‖p c - p c'‖ ≤ Cp * ω c * ‖c - c'‖)
    (e : Pos d → Pos d → Pos d) (ε : ℝ≥0) (hε : ε < 1) (he : ∀ x, LipschitzWith ε (e x))
    (hR : ∀ x v, ‖e x v‖ ≤ R) (hω : ∀ z, ω (slicePhi e z) ≤ Cw * ω z) (x : Pos d) :
    ∀ᵐ v ∂(volume : Measure (Pos d)),
      ‖p (x, v) - sliceJac e (x, v) • p (slicePhi e (x, v))‖ ≤
        Cp * ω (x, v) * (‖e x v‖ + jacConst (Pos d) * Cw * ‖fderiv ℝ (e x) v‖) := by
  filter_upwards [ae_norm_sub_jac_smul_le (volume : Measure (Pos d)) (he x) hε
    (fun v => p (x, v))] with v hv
  have hjc := jacConst_nonneg (E := Pos d)
  have h1 : ‖p (x, v) - p (slicePhi e (x, v))‖ ≤ Cp * ω (x, v) * ‖e x v‖ := by
    have := hlip (x, v) (slicePhi e (x, v)) (by rw [norm_sub_slicePhi]; exact hR x v)
    rwa [norm_sub_slicePhi] at this
  have h2 : ‖p (slicePhi e (x, v))‖ ≤ Cp * (Cw * ω (x, v)) :=
    (hp _).trans (mul_le_mul_of_nonneg_left (hω _) hCp)
  have hv' : ‖p (x, v) - sliceJac e (x, v) • p (slicePhi e (x, v))‖ ≤
      ‖p (x, v) - p (x, v + e x v)‖ + jacConst (Pos d) * ‖fderiv ℝ (e x) v‖ *
        ‖p (x, v + e x v)‖ := hv
  have hslice : slicePhi e (x, v) = (x, v + e x v) := rfl
  rw [hslice] at h1 h2
  calc ‖p (x, v) - sliceJac e (x, v) • p (slicePhi e (x, v))‖
      ≤ ‖p (x, v) - p (x, v + e x v)‖ + jacConst (Pos d) * ‖fderiv ℝ (e x) v‖ *
        ‖p (x, v + e x v)‖ := hv'
    _ ≤ Cp * ω (x, v) * ‖e x v‖ + jacConst (Pos d) * ‖fderiv ℝ (e x) v‖ * (Cp * (Cw * ω (x, v))) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = Cp * ω (x, v) * (‖e x v‖ + jacConst (Pos d) * Cw * ‖fderiv ℝ (e x) v‖) := by ring

end KineticRiesz.Impl.LaneM.Grad.QAsmDefect
