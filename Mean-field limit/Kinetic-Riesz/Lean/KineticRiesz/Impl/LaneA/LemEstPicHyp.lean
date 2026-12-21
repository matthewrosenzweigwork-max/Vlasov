module

public import KineticRiesz.Impl.LaneA.LemEstPicMap

/-!
# lem:est LE-8h-2d (author A): class members satisfy the hypotheses of the flow step

For `F` in the class `InPicClass T E σ a₂ a₃ b` with `σ e^{bT} ≤ 1`, reference derivative bound `‖DE‖ ≤ AE` and a
`C¹` cut-off self-force `ζ S_i` with `‖D(ζ S_i)‖ ≤ Cs`, the full field `picG ζ S F` satisfies `PicFlowHyp` with
`C = Cs + AE + 1`. It is `(Cs + AE + 1)`-Lipschitz at every time, and its gap to `E` on `[0,T]` is at most
`(σS + σ) e^{bt}` when `‖ζ S_i‖ ≤ σS`. These are the inputs of 8c (flows), 8f (`pic_close`) and 8g (contraction) in 8h-2.
The constant `Cs + AE + 1` is fixed before `b` (C-2: it depends on the reference data and on the cut-off self-force bounds
only).
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicHyp

open KineticRiesz KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.LemEstPicMap

variable {d n : ℕ} {T σ a₂ a₃ b AE Cs : ℝ} {E : ℝ → Pos d → Pos d} {F : ℝ → Pos d → Pos d}
  {ζ : Pos d → ℝ} {S : Fin n → Pos d → Pos d}

/-- `‖DF_r‖ ≤ AE + 1` at every time `r`, from U1 (Lipschitz gap) and `σ e^{bT} ≤ 1`. -/
theorem class_deriv_bound (hF : InPicClass T E σ a₂ a₃ b F) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hsm : σ * Real.exp (b * T) ≤ 1)
    (hEd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E t) (fderiv ℝ (E t) x) x)
    (hE1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ (E t) x‖ ≤ AE) (r : ℝ) (x : Pos d) :
    ‖fderiv ℝ (F r) x‖ ≤ AE + 1 := by
  rw [hF.clamped r]
  set t := clampT T r with htdef
  have ht : t ∈ Icc (0 : ℝ) T := clampT_mem hT r
  have hσ0 : 0 ≤ σ := by
    by_contra hneg'
    have hneg := not_le.1 hneg'
    have h1 := (norm_nonneg _).trans (hF.gap0 t ht x)
    have h2 : σ * Real.exp (b * t) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    linarith
  have hgap : ‖fderiv ℝ (F t - E t) x‖ ≤ σ * Real.exp (b * t) := by
    refine norm_fderiv_le_of_lip' ℝ (mul_nonneg hσ0 (Real.exp_pos _).le) (Eventually.of_forall fun y => ?_)
    exact hF.gap1 t ht y x
  have hsplit : fderiv ℝ (F t) x = fderiv ℝ (E t) x + fderiv ℝ (F t - E t) x := by
    have h := ((hF.diff t) x).hasFDerivAt.sub (hEd t ht x)
    rw [h.fderiv]
    abel
  have hle1 : σ * Real.exp (b * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hb)) hσ0).trans hsm
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hE1 t ht x) (hgap.trans hle1))

/-- **LE-8h-2d.** Class members give the hypotheses of 8c, a global Lipschitz bound, and the input gap of 8f. -/
theorem class_flowHyp (hF : InPicClass T E σ a₂ a₃ b F) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hsm : σ * Real.exp (b * T) ≤ 1) (hAE : 0 ≤ AE) (hCs : 0 ≤ Cs)
    (hEd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E t) (fderiv ℝ (E t) x) x)
    (hE1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ (E t) x‖ ≤ AE)
    (hS1 : ∀ i, ContDiff ℝ 1 (fun x => ζ x • S i x)) (hSd : ∀ i x, ‖fderiv ℝ (fun x => ζ x • S i x) x‖ ≤ Cs) :
    PicFlowHyp T (picG ζ S F) ⟨Cs + AE + 1, by positivity⟩ ∧
      ∀ i r x x', ‖picG ζ S F i r x - picG ζ S F i r x'‖ ≤ (Cs + AE + 1) * ‖x - x'‖ := by
  have hd : ∀ i r x, HasFDerivAt (picG ζ S F i r)
      (fderiv ℝ (fun x => ζ x • S i x) x + fderiv ℝ (F r) x) x := fun i r x =>
    ((hS1 i).differentiable (by norm_num) x).hasFDerivAt.add ((hF.diff r) x).hasFDerivAt
  have hbd : ∀ i r x, ‖fderiv ℝ (fun x => ζ x • S i x) x + fderiv ℝ (F r) x‖ ≤ Cs + AE + 1 := fun i r x =>
    (norm_add_le _ _).trans (by linarith [hSd i x, class_deriv_bound hF hT hb hsm hEd hE1 r x])
  refine ⟨⟨hT, fun i r => (hS1 i).add ((hF.c2 r).of_le (by norm_num)), fun i r x => ?_, fun i x => ?_⟩,
    fun i r x x' => LemEstC1Gap.lip_of_deriv_bound (hd i r) (hbd i r) x x'⟩
  · rw [(hd i r x).fderiv]; exact hbd i r x
  · have hc : ContinuousOn (fun r => F r x) (Icc 0 T) :=
      hF.cont0.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => mem_prod.2 ⟨hr, mem_univ x⟩
    exact continuousOn_const.add hc

end KineticRiesz.Impl.LaneA.LemEstPicHyp
