module

public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneF.EstBasic

/-!
# lem:est LE-17b-score (helper S2, author T; reviewer QB): the cut score and its velocity derivative

`compFlow_score_bounds` is the statement `Workers/T/notes/LE17bscore_STATEMENT.lean.txt` (sha256
888f01a69042b4d50ea857b2c7c6a58878c5984baa7d64ccbc6287eb8244d350, fit confirmed by A).  At every positivity point `w` of
`μ_{i,τ}` it gives, in the weight form `c (h⁻¹)^2`, `c ((h⁻¹)^2 + (h⁻¹)^3)` (pointwise, independent of `H`, `n`) and in the
`C_n` form `c (2 H log n)^2`, `c ((2 H log n)^2 + (2 H log n)^3)`, the bound of the cut-score value
`|χ(H log n h_{i,τ})| ‖∇_v log μ_{i,τ}‖` and the existence and bound of the derivative `DA` of the cut-off score field
(the exact field of `pairKernel_fderiv_bound`, LE-17b).

Content: `chi_facts` (bounds of `χ`, `χ'`; `χ'` supported in `[1/2, 1]`, `χ` in `(1/2, ∞)`), `score_eq_of_bump`
(`∇_v log μ = h⁻² ∇_v h` on `{h > 0}`, from `μ = c e^{-1/h}`), `score_core` (derivative of `y ↦ χ(ℓ h) h⁻² ∇_v h` by the
product and chain rules, from TC-2 (H): `h_τ` is `C²` on `{h_τ > 0}` with `‖D h_τ‖, ‖D² h_τ‖ ≤ B`), `score_real_bounds`
(weight and `C_n` forms: where `χ' ≠ 0`, `ℓ ≤ h⁻¹`; where `χ ≠ 0` or `χ' ≠ 0`, `h⁻¹ ≤ 2 ℓ`).
Provenance: A `LemEstTC2.compFlow_tc2` (H), F `EstBasic.{bump_c_pos, bump_contDiff}`; Mathlib calculus.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneT.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA

variable {d : ℕ}

theorem chi_facts {χ : ℝ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0)
    (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ B0 B1 : ℝ, 0 ≤ B0 ∧ 0 ≤ B1 ∧ (∀ r, |χ r| ≤ B0) ∧ (∀ r, |deriv χ r| ≤ B1) ∧
      (∀ r, deriv χ r ≠ 0 → 1 / 2 ≤ r ∧ r ≤ 1) ∧ (∀ r, χ r ≠ 0 → 1 / 2 < r) := by
  have hn : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hcont : Continuous χ := hχ.continuous
  have hdc : Continuous (deriv χ) := hχ.continuous_deriv hn
  have hder0 : ∀ r, r < 1 / 2 ∨ 1 < r → deriv χ r = 0 := by
    intro r hr
    rcases hr with hr | hr
    · have : χ =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hr) (fun x hx => h0 x (le_of_lt hx))
      rw [this.deriv_eq, deriv_const]
    · have : χ =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) (fun x hx => h1 x (le_of_lt hx))
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := χ) (s := Icc (1 / 2 : ℝ) 1)
    hcont.continuousOn
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv χ) (s := Icc (1 / 2 : ℝ) 1)
    hdc.continuousOn
  refine ⟨max C0 1, max C1 0, le_max_of_le_right zero_le_one, le_max_right _ _, fun r => ?_, fun r => ?_,
    fun r hr => ?_, fun r hr => ?_⟩
  · rcases lt_or_ge r (1 / 2) with hr1 | hr1
    · rw [h0 r hr1.le, abs_zero]; exact le_max_of_le_right zero_le_one
    · rcases le_or_gt r 1 with hr2 | hr2
      · have := hC0 r ⟨hr1, hr2⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      · rw [h1 r hr2.le, abs_one]; exact le_max_right _ _
  · rcases lt_or_ge r (1 / 2) with hr1 | hr1
    · rw [hder0 r (Or.inl hr1), abs_zero]; exact le_max_right _ _
    · rcases le_or_gt r 1 with hr2 | hr2
      · have := hC1 r ⟨hr1, hr2⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      · rw [hder0 r (Or.inr hr2), abs_zero]; exact le_max_right _ _
  · by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    exact hr (hder0 r (by rcases hcon with h | h; exact Or.inl h; exact Or.inr h))
  · by_contra hcon
    exact hr (h0 r (not_lt.1 hcon))

theorem score_eq_of_bump {g μ : Phase d → ℝ} {c : ℝ} (hc : 0 < c)
    (hμ : ∀ y, μ y = if 0 < g y then c * Real.exp (-1 / g y) else 0) (hgc : Continuous g)
    {y : Phase d} (hy : 0 < g y) (hdiff : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun v => Real.log (μ (y.1, v))) y.2 =
      ((g y)⁻¹ * (g y)⁻¹) • (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := by
  obtain ⟨G, hG⟩ : ∃ G : Pos d → ℝ, G = fun v => g (y.1, v) := ⟨_, rfl⟩
  have hGc : Continuous G := by
    rw [hG]; exact hgc.comp (Continuous.prodMk continuous_const continuous_id)
  have hGy : 0 < G y.2 := by rw [hG]; exact hy
  have hev : (fun v => Real.log (μ (y.1, v))) =ᶠ[𝓝 y.2] fun v => Real.log c + -(G v)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const hGc).mem_nhds hGy] with v hv
    have hv' : 0 < g (y.1, v) := by rw [hG] at hv; exact hv
    simp only [hG]
    rw [hμ]
    simp only [hv', ↓reduceIte]
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div, one_div]
  have hGd : HasFDerivAt G ((fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) y.2 := by
    rw [hG]
    exact hdiff.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
  have hinv : HasFDerivAt (fun v => (G v)⁻¹)
      ((-(G y.2 ^ 2)⁻¹) • (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) y.2 :=
    (hasDerivAt_inv hGy.ne').comp_hasFDerivAt y.2 hGd
  have hall : HasFDerivAt (fun v => Real.log c + -(G v)⁻¹)
      (0 + -((-(G y.2 ^ 2)⁻¹) • (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))) y.2 :=
    (hasFDerivAt_const (Real.log c) y.2).add hinv.neg
  rw [hev.fderiv_eq, hall.fderiv]
  have e : G y.2 = g y := by rw [hG]
  rw [e, zero_add, neg_smul, neg_neg, sq, mul_inv]

theorem score_core {g : Phase d → ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (ℓ : ℝ) {w : Phase d} {B : ℝ}
    (hw : 0 < g w) (hg : ContDiffAt ℝ 2 g w) (hB1 : ‖fderiv ℝ g w‖ ≤ B)
    (hB2 : ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ B) :
    ∃ DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ),
      HasFDerivAt (fun y => (χ (ℓ * g y) * ((g y)⁻¹ * (g y)⁻¹)) •
        (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) DA w ∧
      ‖DA‖ ≤ abs (χ (ℓ * g w)) * ((g w)⁻¹) ^ 2 * B +
        (abs (deriv χ (ℓ * g w)) * abs ℓ * ((g w)⁻¹) ^ 2 + 2 * abs (χ (ℓ * g w)) * ((g w)⁻¹) ^ 3) * B * B := by
  have hn : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB1
  have hdiff : DifferentiableAt ℝ g w := hg.differentiableAt (by norm_num)
  have hDh : HasFDerivAt g (fderiv ℝ g w) w := hdiff.hasFDerivAt
  have hD2 : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD2' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) w) w := hD2.hasFDerivAt
  have hι : HasFDerivAt (fun y => (g y)⁻¹) ((-(g w ^ 2)⁻¹) • fderiv ℝ g w) w :=
    (hasDerivAt_inv hw.ne').comp_hasFDerivAt w hDh
  have hι2 := hι.mul hι
  have hχd : HasDerivAt χ (deriv χ (ℓ * g w)) (ℓ * g w) :=
    ((hχ.differentiable (lt_of_lt_of_le zero_lt_one hn).ne') _).hasDerivAt
  have hχℓ : HasFDerivAt (fun y => χ (ℓ * g y)) (deriv χ (ℓ * g w) • (ℓ • fderiv ℝ g w)) w :=
    hχd.comp_hasFDerivAt w (hDh.const_mul ℓ)
  have hσ := hχℓ.mul hι2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Phase d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] ℝ),
      Φ = (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) :=
    ⟨_, rfl⟩
  have hΦa : ∀ ℓ' : Phase d →L[ℝ] ℝ, Φ ℓ' = ℓ'.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := fun ℓ' => by
    rw [hΦ]; rfl
  have hinr : ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ _ _
  have hΦn : ‖Φ‖ ≤ 1 := by
    rw [hΦ]
    refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ℓ' => ?_)
    rw [one_mul]
    have : ‖((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) ℓ'‖ =
        ‖ℓ'.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ := rfl
    rw [this]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg ℓ', norm_nonneg (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))])
  have hV : HasFDerivAt (fun y => (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))
      (Φ.comp (fderiv ℝ (fderiv ℝ g) w)) w := by
    have := Φ.hasFDerivAt.comp w hD2'
    refine this.congr_fderiv rfl |>.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => (hΦa _).symm
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Phase d →L[ℝ] ℝ, σ' = χ (ℓ * g w) • ((g w)⁻¹ • (-(g w ^ 2)⁻¹ • fderiv ℝ g w) +
      (g w)⁻¹ • (-(g w ^ 2)⁻¹ • fderiv ℝ g w)) +
      ((g w)⁻¹ * (g w)⁻¹) • (deriv χ (ℓ * g w) • (ℓ • fderiv ℝ g w)) := ⟨_, rfl⟩
  have hσ2 : HasFDerivAt (fun y => χ (ℓ * g y) * ((g y)⁻¹ * (g y)⁻¹)) σ' w := by rw [hσ']; exact hσ
  have hι0 : 0 < (g w)⁻¹ := inv_pos.2 hw
  have hι' : ‖(-(g w ^ 2)⁻¹) • fderiv ℝ g w‖ ≤ ((g w)⁻¹) ^ 2 * B := by
    calc ‖(-(g w ^ 2)⁻¹) • fderiv ℝ g w‖ = abs (-(g w ^ 2)⁻¹) * ‖fderiv ℝ g w‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ = ((g w)⁻¹) ^ 2 * ‖fderiv ℝ g w‖ := by rw [abs_neg, abs_of_pos (by positivity), inv_pow]
      _ ≤ ((g w)⁻¹) ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (by positivity)
  have hVw : ‖(fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤ B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (fderiv ℝ g w)])
  have hDV : ‖Φ.comp (fderiv ℝ (fderiv ℝ g) w)‖ ≤ B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ g) w)])
  have hχℓn : ‖deriv χ (ℓ * g w) • (ℓ • fderiv ℝ g w)‖ ≤ abs (deriv χ (ℓ * g w)) * abs ℓ * B := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hB1 (by positivity)
  have h1 : ‖(g w)⁻¹ • (-(g w ^ 2)⁻¹ • fderiv ℝ g w)‖ ≤ ((g w)⁻¹) ^ 3 * B := by
    calc ‖(g w)⁻¹ • (-(g w ^ 2)⁻¹ • fderiv ℝ g w)‖ = abs ((g w)⁻¹) * ‖(-(g w ^ 2)⁻¹) • fderiv ℝ g w‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (g w)⁻¹ * (((g w)⁻¹) ^ 2 * B) := by
          rw [abs_of_pos hι0]; exact mul_le_mul_of_nonneg_left hι' hι0.le
      _ = ((g w)⁻¹) ^ 3 * B := by ring
  have hι2n : ‖(g w)⁻¹ • (-(g w ^ 2)⁻¹ • fderiv ℝ g w) + (g w)⁻¹ • (-(g w ^ 2)⁻¹ • fderiv ℝ g w)‖ ≤
      2 * ((g w)⁻¹) ^ 3 * B := by
    refine (norm_add_le _ _).trans ?_
    linarith
  have hσn : ‖σ'‖ ≤ abs (χ (ℓ * g w)) * (2 * ((g w)⁻¹) ^ 3 * B) +
      ((g w)⁻¹) ^ 2 * (abs (deriv χ (ℓ * g w)) * abs ℓ * B) := by
    rw [hσ']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hι2n (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← sq]
      exact mul_le_mul_of_nonneg_left hχℓn (by positivity)
  refine ⟨_, hσ2.smul hV, ?_⟩
  show ‖(χ (ℓ * g w) * ((g w)⁻¹ * (g w)⁻¹)) • Φ.comp (fderiv ℝ (fderiv ℝ g) w) +
    σ'.smulRight ((fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))‖ ≤ _
  refine le_trans (norm_add_le ((χ (ℓ * g w) * ((g w)⁻¹ * (g w)⁻¹)) • Φ.comp (fderiv ℝ (fderiv ℝ g) w))
    (σ'.smulRight ((fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))))) ?_
  have t1 : ‖(χ (ℓ * g w) * ((g w)⁻¹ * (g w)⁻¹)) • Φ.comp (fderiv ℝ (fderiv ℝ g) w)‖ ≤
      abs (χ (ℓ * g w)) * ((g w)⁻¹ ^ 2) * B := by
    refine le_trans (ContinuousLinearMap.opNorm_smul_le _ _) ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (g w)⁻¹ * (g w)⁻¹), ← sq]
    exact mul_le_mul_of_nonneg_left hDV (by positivity)
  have t2 := (ContinuousLinearMap.norm_smulRight_apply σ'
      ((fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))).le.trans
    (mul_le_mul hσn hVw (norm_nonneg _) (by positivity))
  exact (add_le_add t1 t2).trans (le_of_eq (by ring))

theorem score_real_bounds {a a' ℓ ι B B0 B1 : ℝ} (ha0 : 0 ≤ a) (ha'0 : 0 ≤ a') (hℓ : 0 ≤ ℓ) (hι : 0 < ι)
    (hB : 0 ≤ B) (haB : a ≤ B0) (ha'B : a' ≤ B1) (hB1 : 0 ≤ B1)
    (hsupp' : a' ≠ 0 → ℓ ≤ ι) (hsupp : a ≠ 0 ∨ a' ≠ 0 → ι ≤ 2 * ℓ) :
    a * ι ^ 2 * B ≤ B0 * B * ι ^ 2 ∧ a * ι ^ 2 * B ≤ B0 * B * (2 * ℓ) ^ 2 ∧
    a * ι ^ 2 * B + (a' * ℓ * ι ^ 2 + 2 * a * ι ^ 3) * B * B ≤
      (B0 * B + (B1 + 2 * B0) * B * B) * (ι ^ 2 + ι ^ 3) ∧
    a * ι ^ 2 * B + (a' * ℓ * ι ^ 2 + 2 * a * ι ^ 3) * B * B ≤
      (B0 * B + (B1 + 2 * B0) * B * B) * ((2 * ℓ) ^ 2 + (2 * ℓ) ^ 3) := by
  have hB0 : 0 ≤ B0 := ha0.trans haB
  have hι2 : 0 ≤ ι ^ 2 := by positivity
  have hι3 : 0 ≤ ι ^ 3 := by positivity
  have hw1 : a * ι ^ 2 * B ≤ B0 * B * ι ^ 2 := by
    have : a * ι ^ 2 * B = a * (ι ^ 2 * B) := by ring
    nlinarith [mul_le_mul_of_nonneg_right haB (mul_nonneg hι2 hB)]
  have hw2 : a' * ℓ * ι ^ 2 ≤ B1 * ι ^ 3 := by
    by_cases h : a' = 0
    · rw [h]; simp; positivity
    · have h1 := hsupp' h
      calc a' * ℓ * ι ^ 2 ≤ a' * ι * ι ^ 2 := by gcongr
        _ = a' * ι ^ 3 := by ring
        _ ≤ B1 * ι ^ 3 := by gcongr
  have hw3 : 2 * a * ι ^ 3 ≤ 2 * B0 * ι ^ 3 := by gcongr
  have hweight : a * ι ^ 2 * B + (a' * ℓ * ι ^ 2 + 2 * a * ι ^ 3) * B * B ≤
      (B0 * B + (B1 + 2 * B0) * B * B) * (ι ^ 2 + ι ^ 3) := by
    have hBB : 0 ≤ B * B := mul_nonneg hB hB
    have h4 : (a' * ℓ * ι ^ 2 + 2 * a * ι ^ 3) * B * B ≤ (B1 + 2 * B0) * ι ^ 3 * B * B := by
      have : a' * ℓ * ι ^ 2 + 2 * a * ι ^ 3 ≤ (B1 + 2 * B0) * ι ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hBB]
    have hc1 : 0 ≤ B0 * B := mul_nonneg hB0 hB
    have hc2 : 0 ≤ (B1 + 2 * B0) * B * B := by positivity
    nlinarith [mul_nonneg hc1 hι3, mul_nonneg hc2 hι2]
  refine ⟨hw1, ?_, hweight, ?_⟩
  · by_cases ha : a = 0
    · rw [ha]; simp; positivity
    · have h1 : ι ≤ 2 * ℓ := hsupp (Or.inl ha)
      calc a * ι ^ 2 * B ≤ B0 * B * ι ^ 2 := hw1
        _ ≤ B0 * B * (2 * ℓ) ^ 2 := by gcongr
  · by_cases hz : a = 0 ∧ a' = 0
    · obtain ⟨rfl, rfl⟩ := hz
      simp only [zero_mul, mul_zero, add_zero]
      positivity
    · have h1 : ι ≤ 2 * ℓ := hsupp (by by_contra hc; push Not at hc; exact hz hc)
      refine hweight.trans ?_
      have hc : 0 ≤ B0 * B + (B1 + 2 * B0) * B * B := by positivity
      gcongr

theorem compFlow_score_bounds (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ cχ cG : ℝ, 0 ≤ cχ ∧ 0 ≤ cG ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N), ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ H : ℝ, 0 ≤ H → ∀ w : Phase d, 0 < compDens f₀ Ψ i τ w →
        -- value of the cut score
        (|χ (H * Real.log (nG N) * h (Ψ i τ 0 w))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
              cχ * ((h (Ψ i τ 0 w))⁻¹) ^ 2 ∧
         |χ (H * Real.log (nG N) * h (Ψ i τ 0 w))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
              cχ * (2 * (H * Real.log (nG N))) ^ 2) ∧
        -- derivative of the cut-off score field
        ∃ DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ),
          HasFDerivAt (fun y : Phase d => χ (H * Real.log (nG N) * h (Ψ i τ 0 y)) •
            (if 0 < compDens f₀ Ψ i τ y then
              fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2
             else (0 : Pos d →L[ℝ] ℝ))) DA w ∧
          ‖DA‖ ≤ cG * (((h (Ψ i τ 0 w))⁻¹) ^ 2 + ((h (Ψ i τ 0 w))⁻¹) ^ 3) ∧
          ‖DA‖ ≤ cG * ((2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3) := by

  intro Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨B0, B1, hB0, hB1, hχB, hχ'B, hsupp', hsupp⟩ := chi_facts hχ h0 h1
  by_cases hT0 : 0 ≤ Tst
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, 0, fun N _ Ψ _ i τ hτ => absurd (hτ.1.trans hτ.2) hT0⟩
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT0⟩
  have hc : 0 < c := bump_c_pos hbump
  have hh : Continuous h := hbump.1.continuous
  obtain ⟨K, δ, Rb, M, B, e, N₁, -, -, -, -, hTC⟩ := LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η
    lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max B 0 := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := by rw [hB']; exact le_max_right _ _
  refine ⟨B0 * B', B0 * B' + (B1 + 2 * B0) * B' * B', by positivity, by positivity, N₁,
    fun N hN Ψ hΨ i τ hτ H hH w hw => ?_⟩
  obtain ⟨-, -, -, -, hCD, hiter, -⟩ := (hTC N hN Ψ hΨ i).1 τ hτ
  obtain ⟨g, hgdef⟩ : ∃ g : Phase d → ℝ, ∀ y, g y = h (Ψ i τ 0 y) := ⟨fun y => h (Ψ i τ 0 y), fun y => rfl⟩
  have hgfun : (fun z => h (Ψ i τ 0 z)) = g := funext fun z => (hgdef z).symm
  rw [hgfun] at hCD hiter
  simp only [← hgdef] at hCD hiter ⊢
  have hgc : Continuous g := by
    have : g = fun y => h (Ψ i τ 0 y) := funext hgdef
    rw [this]; exact hh.comp (hΨ.flow_continuous i τ hτ 0 h0T)
  have hμ : ∀ y, compDens f₀ Ψ i τ y = if 0 < g y then c * Real.exp (-1 / g y) else 0 := fun y => by
    rw [hgdef]; exact hbump.2.2.1 _
  have hwg : 0 < g w := by
    by_contra hneg
    rw [hμ] at hw
    simp only [hneg, ↓reduceIte] at hw
    exact lt_irrefl _ hw
  have hU : IsOpen {z | 0 < g z} := isOpen_lt continuous_const hgc
  have hCDa : ∀ y, 0 < g y → ContDiffAt ℝ 2 g y := fun y hy => hCD.contDiffAt (hU.mem_nhds hy)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = H * Real.log (nG N) := ⟨_, rfl⟩
  simp only [← hℓ]
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]; exact mul_nonneg hH (Real.log_nonneg (Nat.one_le_cast.2 (Fin.pos i)))
  have hscore : ∀ y, 0 < g y → fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2 =
      ((g y)⁻¹ * (g y)⁻¹) • (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := fun y hy =>
    score_eq_of_bump hc hμ hgc hy ((hCDa y hy).differentiableAt (by norm_num))
  have hB1w : ‖fderiv ℝ g w‖ ≤ B' := by
    have := hiter w hwg 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (by rw [hB']; exact le_max_left _ _)
  have hB2w : ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ B' := by
    have := hiter w hwg 2 le_rfl
    calc ‖fderiv ℝ (fderiv ℝ g) w‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ g) w‖ := (norm_iteratedFDeriv_one _).symm
      _ = ‖iteratedFDeriv ℝ (1 + 1) g w‖ := norm_iteratedFDeriv_fderiv
      _ ≤ B' := this.trans (by rw [hB']; exact le_max_left _ _)
  have hιpos : 0 < (g w)⁻¹ := inv_pos.2 hwg
  have ha : |χ (ℓ * g w)| ≤ B0 := hχB _
  have ha' : |deriv χ (ℓ * g w)| ≤ B1 := hχ'B _
  have hsupA' : |deriv χ (ℓ * g w)| ≠ 0 → ℓ ≤ (g w)⁻¹ := fun hne => by
    have hr := hsupp' _ (abs_ne_zero.1 hne)
    calc ℓ = (ℓ * g w) * (g w)⁻¹ := by field_simp
      _ ≤ 1 * (g w)⁻¹ := by gcongr; exact hr.2
      _ = (g w)⁻¹ := one_mul _
  have hsupA : |χ (ℓ * g w)| ≠ 0 ∨ |deriv χ (ℓ * g w)| ≠ 0 → (g w)⁻¹ ≤ 2 * ℓ := fun hne => by
    have hr : 1 / 2 ≤ ℓ * g w := by
      rcases hne with hne | hne
      · exact (hsupp _ (abs_ne_zero.1 hne)).le
      · exact (hsupp' _ (abs_ne_zero.1 hne)).1
    rw [← one_div, div_le_iff₀ hwg]
    linarith
  obtain ⟨b1, b2, b3, b4⟩ := score_real_bounds (abs_nonneg (χ (ℓ * g w))) (abs_nonneg (deriv χ (ℓ * g w)))
    hℓ0 hιpos hB'0 ha ha' hB1 hsupA' hsupA
  -- value of the cut score
  have hval : |χ (ℓ * g w)| * ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
      |χ (ℓ * g w)| * ((g w)⁻¹ ^ 2 * B') := by
    rw [hscore w hwg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (g w)⁻¹ * (g w)⁻¹), ← sq]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [norm_nonneg (fderiv ℝ g w), ContinuousLinearMap.norm_inr_le_one ℝ (Pos d) (Pos d)])) (by positivity)
  have hval' : |χ (ℓ * g w)| * ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
      |χ (ℓ * g w)| * (g w)⁻¹ ^ 2 * B' := hval.trans (le_of_eq (by ring))
  refine ⟨⟨hval'.trans b1, hval'.trans b2⟩, ?_⟩
  obtain ⟨DA, hDA, hDAn⟩ := score_core hχ ℓ hwg (hCDa w hwg) hB1w hB2w
  have hAeq : (fun y : Phase d => χ (ℓ * g y) •
      (if 0 < compDens f₀ Ψ i τ y then
        fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2
       else (0 : Pos d →L[ℝ] ℝ))) =ᶠ[𝓝 w] fun y => (χ (ℓ * g y) * ((g y)⁻¹ * (g y)⁻¹)) •
        (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := by
    filter_upwards [hU.mem_nhds hwg] with y hy
    have hy' : 0 < g y := hy
    have hpos : 0 < compDens f₀ Ψ i τ y := by
      rw [hμ]; simp only [hy', ↓reduceIte]; exact mul_pos hc (Real.exp_pos _)
    simp only [hpos, ↓reduceIte, hscore y hy', smul_smul]
  refine ⟨DA, hDA.congr_of_eventuallyEq hAeq, ?_, ?_⟩
  · rw [abs_of_nonneg hℓ0] at hDAn
    exact hDAn.trans b3
  · rw [abs_of_nonneg hℓ0] at hDAn
    exact hDAn.trans b4

end KineticRiesz.Impl.LaneT.LemEst
