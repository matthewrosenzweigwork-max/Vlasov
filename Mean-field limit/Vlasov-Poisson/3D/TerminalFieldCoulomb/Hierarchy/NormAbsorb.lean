import Mathlib

/-!
# Flux absorption and the division by `M^{q−1}` (`cmp_norm_ineq`, the corresponding source passage)

Deterministic layer of `eq:normineq`, stated for a general measure space and an inner product
space of fluxes, so that it applies to the weighted `L^q` identity on the carrier
`Fin k → Phase1` once that identity is available (`hier_smooth_regularity`):

* `flux_young`: the pointwise Young inequality of the corresponding source passage, with `A = F^{q−2}`.
* `integral_rpow_mul_le`, `integral_rpow_sub_two_mul_sq_le`, `integral_rpow_sub_one_mul_le` (and
  the matching integrability lemmas): the Hölder inequalities `∫F^{q−2}|L|² ≤ M^{q−2}‖L‖_q²` and
  `∫F^{q−1}|S| ≤ M^{q−1}‖S‖_q` of the corresponding source passage.
* `lq_rhs_le`: the right-hand side `R` of the identity is at most
  `(c_β + c_p/2) M^q + ((q−1)/(2ν) + 1/2) M^{q−2} ∑ᵢ ‖Lᵢ‖_q² + M^{q−1} ‖S‖_q`.
* `hasDerivAt_rpow_inv_of_lq`: `(1/q) N' = R`, `N = M^q > 0` gives `M' = R / M^{q−1}`.
* `normineq_algebra`, `norm_ineq_of_lq_identity`: with `‖Lᵢ‖_q ≤ aᵢ + 2bM`, `ν ≤ 1`, `q b² ≤ ν`,
  `M' ≤ (c_β + c_p/2 + 8k) M + 2(q/ν) ∑ aᵢ²/M + σ`; `normineq_diag` inserts the constants of
  `NormWeight` and a uniform `aᵢ ≤ A`.

The hypothesis `hd` of `norm_ineq_of_lq_identity` is the identity of the corresponding source passage in derivative
form at the time `s`; it is not proved here (it is the `hier_smooth_regularity` input).
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory
open scoped RealInnerProductSpace

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem rpow_sub_one_eq {F q : ℝ} (hF : 0 ≤ F) (hq : 2 < q) : F ^ (q - 1) = F ^ (q - 2) * F := by
  rw [← Real.rpow_add_one' hF (by linarith)]; ring_nf

theorem rpow_eq_sub_two_mul {F q : ℝ} (hF : 0 ≤ F) (hq : 2 < q) :
    F ^ q = F ^ (q - 2) * F ^ 2 := by
  rw [← Real.rpow_natCast F 2, ← Real.rpow_add' hF (by norm_num; linarith)]; push_cast; ring_nf

/-- **The flux absorption** (the corresponding source passage), pointwise: with `A = F^{q−2}`,
`(q−1)A ⟪g, L⟫ + F^{q−1} ⟪p, L⟫ ≤ ν(q−1)A|g|²/2 + (q−1)A|L|²/(2ν) + F^q|p|²/2 + A|L|²/2`. -/
theorem flux_young {F q ν : ℝ} (hF : 0 ≤ F) (hq : 2 < q) (hν : 0 < ν) (g p L : V) :
    (q - 1) * F ^ (q - 2) * ⟪g, L⟫ + F ^ (q - 1) * ⟪p, L⟫ ≤
      ν * (q - 1) * F ^ (q - 2) * ‖g‖ ^ 2 / 2 + (q - 1) * F ^ (q - 2) * ‖L‖ ^ 2 / (2 * ν) +
        F ^ q * ‖p‖ ^ 2 / 2 + F ^ (q - 2) * ‖L‖ ^ 2 / 2 := by
  rw [rpow_sub_one_eq hF hq, rpow_eq_sub_two_mul hF hq]
  set A := F ^ (q - 2)
  have hA : 0 ≤ A := Real.rpow_nonneg hF _
  have h1 : ⟪g, L⟫ ≤ ν * ‖g‖ ^ 2 / 2 + ‖L‖ ^ 2 / (2 * ν) := by
    have := real_inner_le_norm g L
    have h : 2 * ν * (‖g‖ * ‖L‖) ≤ ν ^ 2 * ‖g‖ ^ 2 + ‖L‖ ^ 2 := by
      nlinarith [sq_nonneg (ν * ‖g‖ - ‖L‖)]
    have : ‖g‖ * ‖L‖ ≤ ν * ‖g‖ ^ 2 / 2 + ‖L‖ ^ 2 / (2 * ν) := by
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have h2 : F * ⟪p, L⟫ ≤ F ^ 2 * ‖p‖ ^ 2 / 2 + ‖L‖ ^ 2 / 2 := by
    have := real_inner_le_norm p L
    have : F * ⟪p, L⟫ ≤ F * (‖p‖ * ‖L‖) := mul_le_mul_of_nonneg_left this hF
    nlinarith [sq_nonneg (F * ‖p‖ - ‖L‖)]
  have hq1 : 0 ≤ q - 1 := by linarith
  have e1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq1 hA)
  have e2 := mul_le_mul_of_nonneg_left h2 hA
  have : ν * (q - 1) * A * ‖g‖ ^ 2 / 2 + (q - 1) * A * ‖L‖ ^ 2 / (2 * ν) =
      (q - 1) * A * (ν * ‖g‖ ^ 2 / 2 + ‖L‖ ^ 2 / (2 * ν)) := by ring
  nlinarith

end Pointwise

section Holder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem memLp_rpow_of_integrable {F : α → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hFm : AEStronglyMeasurable F μ) {q r : ℝ} (hr : 0 < r) (hrq : r < q)
    (hFq : Integrable (fun x => F x ^ q) μ) :
    MemLp (fun x => F x ^ r) (ENNReal.ofReal (q / r)) μ := by
  have hqr : 0 < q / r := div_pos (hr.trans hrq) hr
  rw [← integrable_norm_rpow_iff (hFm.aemeasurable.pow_const r).aestronglyMeasurable
    (by simpa using hqr) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hqr.le]
  refine hFq.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hF0 x) _)]
  rw [← Real.rpow_mul (hF0 x), mul_div_cancel₀ _ hr.ne']

/-- **Hölder for the absorption** (the corresponding source passage): for `0 < r < q`, nonnegative `F, Y`, with `F^q` and
`Y^s` integrable, `s = q/(q − r)`:
`∫ F^r Y ≤ (∫ F^q)^{r/q} (∫ Y^s)^{1/s}`. -/
theorem integral_rpow_mul_le {F Y : α → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hY0 : ∀ x, 0 ≤ Y x)
    (hFm : AEStronglyMeasurable F μ) (hYm : AEStronglyMeasurable Y μ) {q r : ℝ} (hr : 0 < r)
    (hrq : r < q) (hFq : Integrable (fun x => F x ^ q) μ)
    (hYs : Integrable (fun x => Y x ^ (q / (q - r))) μ) :
    ∫ x, F x ^ r * Y x ∂μ ≤
      (∫ x, F x ^ q ∂μ) ^ (r / q) * (∫ x, Y x ^ (q / (q - r)) ∂μ) ^ ((q - r) / q) := by
  have hq : 0 < q := hr.trans hrq
  have hqr : 0 < q - r := by linarith
  have hpq : (q / r).HolderConjugate (q / (q - r)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hr]; linarith, ?_⟩
    rw [inv_div, inv_div]; field_simp; ring
  have hf := memLp_rpow_of_integrable hF0 hFm hr hrq hFq
  have hg : MemLp Y (ENNReal.ofReal (q / (q - r))) μ := by
    have hs : 0 < q / (q - r) := div_pos hq hqr
    rw [← integrable_norm_rpow_iff hYm (by simpa using hs) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs.le]
    refine hYs.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hY0 x)]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hF0 x) r)
    (Filter.Eventually.of_forall hY0) hf hg
  have e : ∀ x, (F x ^ r) ^ (q / r) = F x ^ q := fun x => by
    rw [← Real.rpow_mul (hF0 x), mul_div_cancel₀ _ hr.ne']
  simp only [e] at h
  convert h using 2 <;> field_simp

theorem integrable_rpow_mul {F Y : α → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hY0 : ∀ x, 0 ≤ Y x)
    (hFm : AEStronglyMeasurable F μ) (hYm : AEStronglyMeasurable Y μ) {q r : ℝ} (hr : 0 < r)
    (hrq : r < q) (hFq : Integrable (fun x => F x ^ q) μ)
    (hYs : Integrable (fun x => Y x ^ (q / (q - r))) μ) :
    Integrable (fun x => F x ^ r * Y x) μ := by
  have hq : 0 < q := hr.trans hrq
  have hqr : 0 < q - r := by linarith
  have hpq : (q / r).HolderConjugate (q / (q - r)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hr]; linarith, ?_⟩
    rw [inv_div, inv_div]; field_simp; ring
  have hf := memLp_rpow_of_integrable hF0 hFm hr hrq hFq
  have hg : MemLp Y (ENNReal.ofReal (q / (q - r))) μ := by
    have hs : 0 < q / (q - r) := div_pos hq hqr
    rw [← integrable_norm_rpow_iff hYm (by simpa using hs) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs.le]
    refine hYs.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hY0 x)]
  have := hpq.ennrealOfReal
  exact hf.integrable_mul hg

/-- `∫ F^{q−2} X² ≤ M^{q−2} ℓ²`, `M = (∫F^q)^{1/q}`, `ℓ = (∫X^q)^{1/q}` (`q > 2`). -/
theorem integral_rpow_sub_two_mul_sq_le {F X : α → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hX0 : ∀ x, 0 ≤ X x) (hFm : AEStronglyMeasurable F μ) (hXm : AEStronglyMeasurable X μ)
    {q : ℝ} (hq : 2 < q) (hFq : Integrable (fun x => F x ^ q) μ)
    (hXq : Integrable (fun x => X x ^ q) μ) :
    ∫ x, F x ^ (q - 2) * X x ^ 2 ∂μ ≤
      ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 2) * ((∫ x, X x ^ q ∂μ) ^ (1 / q)) ^ (2 : ℝ) := by
  have hI0 : 0 ≤ ∫ x, F x ^ q ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hJ0 : 0 ≤ ∫ x, X x ^ q ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (hX0 x) _
  have e2 : ∀ x, (X x ^ 2) ^ (q / (q - (q - 2))) = X x ^ q := fun x => by
    rw [show q - (q - 2) = 2 by ring, ← Real.rpow_natCast, ← Real.rpow_mul (hX0 x)]
    congr 1; push_cast; field_simp
  have h := integral_rpow_mul_le hF0 (fun x => sq_nonneg (X x)) hFm (hXm.pow 2)
    (by linarith : (0 : ℝ) < q - 2) (by linarith : q - 2 < q) hFq
    (by simp only [e2]; exact hXq)
  simp only [e2] at h
  rw [← Real.rpow_mul hI0, ← Real.rpow_mul hJ0]
  convert h using 3 <;> first | (field_simp; done) | ring

/-- `∫ F^{q−1} Y ≤ M^{q−1} ‖Y‖_q` (`q > 1`). -/
theorem integral_rpow_sub_one_mul_le {F Y : α → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hY0 : ∀ x, 0 ≤ Y x) (hFm : AEStronglyMeasurable F μ) (hYm : AEStronglyMeasurable Y μ)
    {q : ℝ} (hq : 1 < q) (hFq : Integrable (fun x => F x ^ q) μ)
    (hYq : Integrable (fun x => Y x ^ q) μ) :
    ∫ x, F x ^ (q - 1) * Y x ∂μ ≤
      ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 1) * (∫ x, Y x ^ q ∂μ) ^ (1 / q) := by
  have hI0 : 0 ≤ ∫ x, F x ^ q ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have es : q / (q - (q - 1)) = q := by ring_nf
  have h := integral_rpow_mul_le hF0 hY0 hFm hYm (by linarith : (0 : ℝ) < q - 1)
    (by linarith : q - 1 < q) hFq (by rw [es]; exact hYq)
  rw [es] at h
  rw [← Real.rpow_mul hI0]
  convert h using 3 <;> first | (field_simp; done) | ring

theorem integrable_rpow_sub_two_mul_sq {F X : α → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hX0 : ∀ x, 0 ≤ X x) (hFm : AEStronglyMeasurable F μ) (hXm : AEStronglyMeasurable X μ)
    {q : ℝ} (hq : 2 < q) (hFq : Integrable (fun x => F x ^ q) μ)
    (hXq : Integrable (fun x => X x ^ q) μ) :
    Integrable (fun x => F x ^ (q - 2) * X x ^ 2) μ := by
  have e2 : ∀ x, (X x ^ 2) ^ (q / (q - (q - 2))) = X x ^ q := fun x => by
    rw [show q - (q - 2) = 2 by ring, ← Real.rpow_natCast, ← Real.rpow_mul (hX0 x)]
    congr 1; push_cast; field_simp
  exact integrable_rpow_mul hF0 (fun x => sq_nonneg (X x)) hFm (hXm.pow 2)
    (by linarith : (0 : ℝ) < q - 2) (by linarith : q - 2 < q) hFq (by simp only [e2]; exact hXq)

theorem integrable_rpow_sub_one_mul {F Y : α → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hY0 : ∀ x, 0 ≤ Y x) (hFm : AEStronglyMeasurable F μ) (hYm : AEStronglyMeasurable Y μ)
    {q : ℝ} (hq : 1 < q) (hFq : Integrable (fun x => F x ^ q) μ)
    (hYq : Integrable (fun x => Y x ^ q) μ) :
    Integrable (fun x => F x ^ (q - 1) * Y x) μ := by
  have es : q / (q - (q - 1)) = q := by ring_nf
  exact integrable_rpow_mul hF0 hY0 hFm hYm (by linarith : (0 : ℝ) < q - 1)
    (by linarith : q - 1 < q) hFq (by rw [es]; exact hYq)

end Holder

section Absorb

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- **The flux absorption of the weighted `L^q` identity** (the corresponding source passage).  For the right-hand side
of the identity at a fixed time,
`R = −ν(q−1)∫F^{q−2}|∇_V F|² + ∫F^q β + ∑ᵢ ∫[(q−1)F^{q−2}∇_{vᵢ}F + ∇_{vᵢ}φ F^{q−1}]·Lᵢ
      + ∫F^{q−1} S`,
with `β ≤ c_β` (the weight bracket), `|∇_V φ|² ≤ c_p`, and `M = ‖F‖_q`, `ℓᵢ = ‖Lᵢ‖_q`,
`σ = ‖S‖_q`:
`R ≤ (c_β + c_p/2) M^q + ((q−1)/(2ν) + 1/2) M^{q−2} ∑ᵢ ℓᵢ² + M^{q−1} σ`. -/
theorem lq_rhs_le {F : α → ℝ} {gF p L : Fin k → α → V} {β S : α → ℝ} {q ν cβ cp : ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFm : AEStronglyMeasurable F μ) (hq : 2 < q) (hν : 0 < ν)
    (hFq : Integrable (fun x => F x ^ q) μ) (hβ : ∀ x, β x ≤ cβ)
    (hcp : ∀ x, ∑ i, ‖p i x‖ ^ 2 ≤ cp)
    (hLm : ∀ i, AEStronglyMeasurable (fun x => ‖L i x‖) μ)
    (hLq : ∀ i, Integrable (fun x => ‖L i x‖ ^ q) μ)
    (hSm : AEStronglyMeasurable (fun x => |S x|) μ) (hSq : Integrable (fun x => |S x| ^ q) μ)
    (hI1 : Integrable (fun x => F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) μ)
    (hI2 : Integrable (fun x => F x ^ q * β x) μ)
    (hI3 : ∀ i, Integrable (fun x => (q - 1) * F x ^ (q - 2) * ⟪gF i x, L i x⟫ +
      F x ^ (q - 1) * ⟪p i x, L i x⟫) μ)
    (hI4 : Integrable (fun x => F x ^ (q - 1) * S x) μ) :
    -(ν * (q - 1)) * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ + ∫ x, F x ^ q * β x ∂μ +
        ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, L i x⟫ +
          F x ^ (q - 1) * ⟪p i x, L i x⟫) ∂μ + ∫ x, F x ^ (q - 1) * S x ∂μ ≤
      (cβ + cp / 2) * ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ q +
        ((q - 1) / (2 * ν) + 1 / 2) * ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 2) *
          ∑ i, ((∫ x, ‖L i x‖ ^ q ∂μ) ^ (1 / q)) ^ 2 +
        ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 1) * (∫ x, |S x| ^ q ∂μ) ^ (1 / q) := by
  set c₁ := (q - 1) / (2 * ν) + 1 / 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by
    have : 0 ≤ (q - 1) / (2 * ν) := div_nonneg (by linarith) (by positivity)
    linarith
  have hI0 : 0 ≤ ∫ x, F x ^ q ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hMq : ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ q = ∫ x, F x ^ q ∂μ := by
    rw [one_div, Real.rpow_inv_rpow hI0 (by linarith)]
  -- the absorbed fluxes
  have hA : ∀ i, Integrable (fun x => F x ^ (q - 2) * ‖L i x‖ ^ 2) μ := fun i =>
    integrable_rpow_sub_two_mul_sq hF0 (fun x => norm_nonneg _) hFm (hLm i) hq hFq (hLq i)
  have hAle : ∀ i, ∫ x, F x ^ (q - 2) * ‖L i x‖ ^ 2 ∂μ ≤
      ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 2) * ((∫ x, ‖L i x‖ ^ q ∂μ) ^ (1 / q)) ^ 2 := by
    intro i
    have := integral_rpow_sub_two_mul_sq_le hF0 (fun x => norm_nonneg _) hFm (hLm i) hq hFq
      (hLq i)
    rwa [Real.rpow_two] at this
  have hRint : Integrable (fun x => ν * (q - 1) / 2 * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) +
      c₁ * ∑ i, F x ^ (q - 2) * ‖L i x‖ ^ 2 + cp / 2 * F x ^ q) μ :=
    ((hI1.const_mul _).add ((integrable_finsetSum _ fun i _ => hA i).const_mul _)).add
      (hFq.const_mul _)
  have h3 : ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, L i x⟫ +
      F x ^ (q - 1) * ⟪p i x, L i x⟫) ∂μ ≤
      ν * (q - 1) / 2 * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ +
        c₁ * ∑ i, ∫ x, F x ^ (q - 2) * ‖L i x‖ ^ 2 ∂μ + cp / 2 * ∫ x, F x ^ q ∂μ := by
    have hX : Integrable (fun x => ν * (q - 1) / 2 * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2)) μ :=
      hI1.const_mul _
    have hY : Integrable (fun x => c₁ * ∑ i, F x ^ (q - 2) * ‖L i x‖ ^ 2) μ :=
      (integrable_finsetSum _ fun i _ => hA i).const_mul _
    have hZ : Integrable (fun x => cp / 2 * F x ^ q) μ := hFq.const_mul _
    have hRe : ∫ x, (ν * (q - 1) / 2 * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) +
        c₁ * ∑ i, F x ^ (q - 2) * ‖L i x‖ ^ 2 + cp / 2 * F x ^ q) ∂μ =
        ν * (q - 1) / 2 * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ +
        c₁ * ∑ i, ∫ x, F x ^ (q - 2) * ‖L i x‖ ^ 2 ∂μ + cp / 2 * ∫ x, F x ^ q ∂μ := by
      rw [integral_add (f := fun x => ν * (q - 1) / 2 * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) +
          c₁ * ∑ i, F x ^ (q - 2) * ‖L i x‖ ^ 2) (g := fun x => cp / 2 * F x ^ q) (hX.add hY) hZ,
        integral_add (f := fun x => ν * (q - 1) / 2 * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2))
          (g := fun x => c₁ * ∑ i, F x ^ (q - 2) * ‖L i x‖ ^ 2) hX hY,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => hA i]
    rw [← hRe, ← integral_finsetSum _ fun i _ => hI3 i]
    refine integral_mono (integrable_finsetSum _ fun i _ => hI3 i) hRint fun x => ?_
    have hy := fun i => flux_young (hF0 x) hq hν (gF i x) (p i x) (L i x)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hy i
    simp only [Finset.sum_add_distrib] at hs
    have hFq0 : 0 ≤ F x ^ q := Real.rpow_nonneg (hF0 x) _
    have hp' : ∑ i, F x ^ q * ‖p i x‖ ^ 2 / 2 ≤ cp / 2 * F x ^ q := by
      have : ∑ i, F x ^ q * ‖p i x‖ ^ 2 / 2 = F x ^ q * (∑ i, ‖p i x‖ ^ 2) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left (hcp x) hFq0]
    have e1 : ∑ i, ν * (q - 1) * F x ^ (q - 2) * ‖gF i x‖ ^ 2 / 2 =
        ν * (q - 1) / 2 * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (q - 1) * F x ^ (q - 2) * ‖L i x‖ ^ 2 / (2 * ν) +
        ∑ i, F x ^ (q - 2) * ‖L i x‖ ^ 2 / 2 = c₁ * ∑ i, F x ^ (q - 2) * ‖L i x‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hc₁]; ring
    show ∑ i, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, L i x⟫ + F x ^ (q - 1) * ⟪p i x, L i x⟫) ≤ _
    rw [Finset.sum_add_distrib]
    linarith
  have h2 : ∫ x, F x ^ q * β x ∂μ ≤ cβ * ∫ x, F x ^ q ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hI2 (hFq.const_mul _) fun x =>
      by nlinarith [mul_le_mul_of_nonneg_left (hβ x) (Real.rpow_nonneg (hF0 x) q)]
  have h4 : ∫ x, F x ^ (q - 1) * S x ∂μ ≤
      ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 1) * (∫ x, |S x| ^ q ∂μ) ^ (1 / q) := by
    refine (integral_mono hI4 (integrable_rpow_sub_one_mul hF0 (fun x => abs_nonneg _) hFm hSm
      (by linarith) hFq hSq) fun x => ?_).trans
      (integral_rpow_sub_one_mul_le hF0 (fun x => abs_nonneg _) hFm hSm (by linarith) hFq hSq)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (hF0 x) _)
  have h1 : 0 ≤ ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hF0 x) _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum : c₁ * ∑ i, ∫ x, F x ^ (q - 2) * ‖L i x‖ ^ 2 ∂μ ≤
      c₁ * ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 2) *
        ∑ i, ((∫ x, ‖L i x‖ ^ q ∂μ) ^ (1 / q)) ^ 2 := by
    calc c₁ * ∑ i, ∫ x, F x ^ (q - 2) * ‖L i x‖ ^ 2 ∂μ
        ≤ c₁ * ∑ i, ((∫ x, F x ^ q ∂μ) ^ (1 / q)) ^ (q - 2) *
          ((∫ x, ‖L i x‖ ^ q ∂μ) ^ (1 / q)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hAle i) hc₁0
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [hMq]
  have hνq : 0 ≤ ν * (q - 1) := mul_nonneg hν.le (by linarith)
  nlinarith

end Absorb

section Scalar

/-- **Dividing by `M^{q−1}`** (the corresponding source passage): if `(1/q) N' = R` with `N = M^q > 0`, then
`M = N^{1/q}` has derivative `R / M^{q−1}`. -/
theorem hasDerivAt_rpow_inv_of_lq {N : ℝ → ℝ} {R s q : ℝ} (hq : 0 < q) (hN : 0 < N s)
    (hd : HasDerivAt N (q * R) s) :
    HasDerivAt (fun s => N s ^ (1 / q)) (R / (N s ^ (1 / q)) ^ (q - 1)) s := by
  have h := hd.rpow_const (p := 1 / q) (Or.inl hN.ne')
  convert h using 1
  rw [← Real.rpow_mul hN.le, div_eq_iff (Real.rpow_pos_of_pos hN _).ne']
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hN]
  have : 1 / q - 1 + 1 / q * (q - 1) = 0 := by field_simp; ring
  rw [this, Real.rpow_zero]; field_simp

theorem div_rpow_sub_one_le {M R c₀ c₁ Λ σ q : ℝ} (hM : 0 < M)
    (h : R ≤ c₀ * M ^ q + c₁ * M ^ (q - 2) * Λ + M ^ (q - 1) * σ) :
    R / M ^ (q - 1) ≤ c₀ * M + c₁ * Λ / M + σ := by
  have hp : 0 < M ^ (q - 1) := Real.rpow_pos_of_pos hM _
  rw [div_le_iff₀ hp]
  have e1 : M ^ q = M * M ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hM, Real.rpow_one]
  have e2 : M ^ (q - 1) = M ^ (q - 2) * M := by
    rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hM, Real.rpow_one]
  rw [e1] at h
  rw [e2] at h hp ⊢
  set A := M ^ (q - 2)
  have : c₁ * A * Λ = c₁ * Λ / M * (A * M) := by field_simp
  rw [this] at h
  nlinarith

/-- The algebra of eq:normineq (the corresponding source passage): with `ℓᵢ ≤ aᵢ + 2bM` (`‖Lᵢ‖_q ≤ ‖Jᵢ‖_{q,k} +
‖Cᵢ‖_{q,k}`, `|Cᵢ| ≤ 2bH_k`), `ν ≤ 1` and `q b² ≤ ν`, the bound of `lq_rhs_le` divided by `M^{q−1}`
is at most `(c₀ + 8k) M + 2(q/ν) ∑ aᵢ²/M + σ`. -/
theorem normineq_algebra {k : ℕ} {M R c₀ q ν b σ : ℝ} (ℓ a : Fin k → ℝ) (hM : 0 < M)
    (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hqb : q * b ^ 2 ≤ ν)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ : ∀ i, ℓ i ≤ a i + 2 * b * M)
    (h : R ≤ c₀ * M ^ q + ((q - 1) / (2 * ν) + 1 / 2) * M ^ (q - 2) * ∑ i, ℓ i ^ 2 +
      M ^ (q - 1) * σ) :
    R / M ^ (q - 1) ≤ (c₀ + 8 * k) * M + 2 * (q / ν) * (∑ i, a i ^ 2) / M + σ := by
  refine (div_rpow_sub_one_le hM h).trans ?_
  set c₁ := (q - 1) / (2 * ν) + 1 / 2 with hc₁def
  have hc₁ : c₁ ≤ q / (2 * ν) := by
    have : 1 / 2 ≤ 1 / (2 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have e : q / (2 * ν) = (q - 1) / (2 * ν) + 1 / (2 * ν) := by field_simp; ring
    rw [hc₁def]; linarith
  have hc₁0 : 0 ≤ c₁ := by
    have : 0 ≤ (q - 1) / (2 * ν) := div_nonneg (by linarith) (by positivity)
    rw [hc₁def]; linarith
  have hΛ : ∑ i, ℓ i ^ 2 ≤ 2 * ∑ i, a i ^ 2 + 8 * k * b ^ 2 * M ^ 2 := by
    have : ∀ i, ℓ i ^ 2 ≤ 2 * a i ^ 2 + 8 * b ^ 2 * M ^ 2 := fun i => by
      have h1 := pow_le_pow_left₀ (hℓ0 i) (hℓ i) 2
      nlinarith [sq_nonneg (a i - 2 * b * M)]
    refine (Finset.sum_le_sum fun i _ => this i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp; ring
  have hΛ0 : 0 ≤ ∑ i, ℓ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : c₁ * ∑ i, ℓ i ^ 2 ≤ 8 * k * M ^ 2 + 2 * (q / ν) * ∑ i, a i ^ 2 := by
    calc c₁ * ∑ i, ℓ i ^ 2 ≤ q / (2 * ν) * (2 * ∑ i, a i ^ 2 + 8 * k * b ^ 2 * M ^ 2) :=
          mul_le_mul hc₁ hΛ hΛ0 (by positivity)
      _ = (q / ν) * ∑ i, a i ^ 2 + 4 * k * (q * b ^ 2 / ν) * M ^ 2 := by field_simp; ring
      _ ≤ 8 * k * M ^ 2 + 2 * (q / ν) * ∑ i, a i ^ 2 := by
          have : q * b ^ 2 / ν ≤ 1 := (div_le_one hν).2 hqb
          have hq0 : 0 ≤ q / ν := by positivity
          have : 4 * k * (q * b ^ 2 / ν) * M ^ 2 ≤ 4 * k * 1 * M ^ 2 := by gcongr
          nlinarith
  have : c₁ * (∑ i, ℓ i ^ 2) / M ≤ 8 * k * M + 2 * (q / ν) * (∑ i, a i ^ 2) / M := by
    rw [div_le_iff₀ hM]
    have e : (8 * k * M + 2 * (q / ν) * (∑ i, a i ^ 2) / M) * M =
        8 * k * M ^ 2 + 2 * (q / ν) * ∑ i, a i ^ 2 := by field_simp
    rw [e]; exact key
  have e2 : c₀ * M + c₁ * (∑ i, ℓ i ^ 2) / M + σ =
      c₀ * M + (c₁ * (∑ i, ℓ i ^ 2) / M) + σ := by ring
  have e3 : (c₀ + 8 * k) * M + 2 * (q / ν) * (∑ i, a i ^ 2) / M + σ =
      c₀ * M + (8 * k * M + 2 * (q / ν) * (∑ i, a i ^ 2) / M) + σ := by ring
  rw [e2, e3]
  linarith

end Scalar

section Assembly

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- **eq:normineq from the weighted `L^q` identity** (the corresponding source passage), at a fixed time `s`.
`F = e^φ H_k ≥ 0` with `N(s) = ∫ F^q > 0`, and the identity
`(1/q) N'(s) = −ν(q−1)∫F^{q−2}|∇_V F|² + ∫F^q β + ∑ᵢ ∫[(q−1)F^{q−2}∇_{vᵢ}F + ∇_{vᵢ}φ F^{q−1}]·Lᵢ
    + ∫F^{q−1} S`
(`Lᵢ = e^φ(Jᵢ + Cᵢ)`, `S = e^φ(S₁ + S₂ + S₃)`) is the hypothesis `hd`.  With the weight bracket
`β ≤ c_β`, `|∇_V φ|² ≤ c_p`, `‖Lᵢ‖_q ≤ aᵢ + 2bM` (`aᵢ ≥ ‖Jᵢ‖_{q,k}`, `|Cᵢ| ≤ 2bH_k`),
`‖S‖_q ≤ σ`, `ν ≤ 1` and `q b² ≤ ν`, the norm `M = N^{1/q} = M_k` is differentiable at `s` with
`M_k' ≤ (c_β + c_p/2 + 8k) M_k + 2(q/ν) ∑ᵢ aᵢ² / M_k + σ`. -/
theorem norm_ineq_of_lq_identity {F : α → ℝ} {gF p L : Fin k → α → V} {β S : α → ℝ}
    {q ν cβ cp b σ : ℝ} (a : Fin k → ℝ) {N : ℝ → ℝ} {s : ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFm : AEStronglyMeasurable F μ) (hq : 2 < q) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hqb : q * b ^ 2 ≤ ν)
    (hFq : Integrable (fun x => F x ^ q) μ) (hβ : ∀ x, β x ≤ cβ)
    (hcp : ∀ x, ∑ i, ‖p i x‖ ^ 2 ≤ cp)
    (hLm : ∀ i, AEStronglyMeasurable (fun x => ‖L i x‖) μ)
    (hLq : ∀ i, Integrable (fun x => ‖L i x‖ ^ q) μ)
    (hSm : AEStronglyMeasurable (fun x => |S x|) μ) (hSq : Integrable (fun x => |S x| ^ q) μ)
    (hI1 : Integrable (fun x => F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) μ)
    (hI2 : Integrable (fun x => F x ^ q * β x) μ)
    (hI3 : ∀ i, Integrable (fun x => (q - 1) * F x ^ (q - 2) * ⟪gF i x, L i x⟫ +
      F x ^ (q - 1) * ⟪p i x, L i x⟫) μ)
    (hI4 : Integrable (fun x => F x ^ (q - 1) * S x) μ)
    (hNs : N s = ∫ x, F x ^ q ∂μ) (hN0 : 0 < N s)
    (hd : HasDerivAt N (q * (-(ν * (q - 1)) * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ +
        ∫ x, F x ^ q * β x ∂μ +
        ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, L i x⟫ +
          F x ^ (q - 1) * ⟪p i x, L i x⟫) ∂μ + ∫ x, F x ^ (q - 1) * S x ∂μ)) s)
    (hℓ : ∀ i, (∫ x, ‖L i x‖ ^ q ∂μ) ^ (1 / q) ≤ a i + 2 * b * N s ^ (1 / q))
    (hσ : (∫ x, |S x| ^ q ∂μ) ^ (1 / q) ≤ σ) :
    ∃ M' : ℝ, HasDerivAt (fun s => N s ^ (1 / q)) M' s ∧
      M' ≤ (cβ + cp / 2 + 8 * k) * N s ^ (1 / q) +
        2 * (q / ν) * (∑ i, a i ^ 2) / N s ^ (1 / q) + σ := by
  have h := lq_rhs_le (gF := gF) (p := p) (L := L) (β := β) (S := S) hF0 hFm hq hν hFq hβ hcp
    hLm hLq hSm hSq hI1 hI2 hI3 hI4
  rw [← hNs] at h
  set M := N s ^ (1 / q)
  have hM : 0 < M := Real.rpow_pos_of_pos hN0 _
  refine ⟨_, hasDerivAt_rpow_inv_of_lq (by linarith) hN0 hd, ?_⟩
  have hσ' : M ^ (q - 1) * (∫ x, |S x| ^ q ∂μ) ^ (1 / q) ≤ M ^ (q - 1) * σ :=
    mul_le_mul_of_nonneg_left hσ (Real.rpow_nonneg hM.le _)
  refine normineq_algebra (fun i => (∫ x, ‖L i x‖ ^ q ∂μ) ^ (1 / q)) a hM hq.le hν hν1 hqb
    (fun i => Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)
    hℓ ?_
  linarith

/-- **eq:normineq, diagonal form** (the corresponding source passage): the bound of `norm_ineq_of_lq_identity` with the
weight-calculus constants `c_β = (8(2 + M_E²) + 64ν) k` (`weightBracket_le`), `c_p = 64k`
(`sum_norm_sq_velGrad_logWeight_le`), `ν ≤ 1`, and a uniform flux bound `aᵢ ≤ A`
(`A = C κ M_{k+1}` from `eq:allflux`):
`M' ≤ (8(2 + M_E²) + 104) k M + 2k (q/ν) A² / M + σ`. -/
theorem normineq_diag {M M' ME ν q A σ : ℝ} (a : Fin k → ℝ) (hM : 0 < M) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hq : 0 ≤ q) (ha0 : ∀ i, 0 ≤ a i) (haA : ∀ i, a i ≤ A)
    (h : M' ≤ ((8 * (2 + ME ^ 2) + 64 * ν) * k + 64 * k / 2 + 8 * k) * M +
      2 * (q / ν) * (∑ i, a i ^ 2) / M + σ) :
    M' ≤ (8 * (2 + ME ^ 2) + 104) * k * M + 2 * k * (q / ν) * A ^ 2 / M + σ := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ((8 * (2 + ME ^ 2) + 64 * ν) * k + 64 * k / 2 + 8 * k) * M ≤
      (8 * (2 + ME ^ 2) + 104) * k * M := by
    have : (8 * (2 + ME ^ 2) + 64 * ν) * k + 64 * k / 2 + 8 * k ≤ (8 * (2 + ME ^ 2) + 104) * k := by
      nlinarith
    exact mul_le_mul_of_nonneg_right this hM.le
  have h2 : 2 * (q / ν) * (∑ i, a i ^ 2) / M ≤ 2 * k * (q / ν) * A ^ 2 / M := by
    have hs : ∑ i, a i ^ 2 ≤ k * A ^ 2 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        pow_le_pow_left₀ (ha0 i) (haA i) 2
      simpa using this
    rw [div_le_div_iff_of_pos_right hM]
    have : 0 ≤ 2 * (q / ν) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs this]
  linarith

end Assembly

end TerminalFieldCoulomb.Hierarchy
