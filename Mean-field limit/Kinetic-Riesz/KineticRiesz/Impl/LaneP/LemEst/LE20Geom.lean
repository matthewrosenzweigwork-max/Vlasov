module

public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Impl.LaneF.DyadicBounds
public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Impl.LaneA.ThClassPairMoment
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# lem:est LE-20 (lane P, helper S3), geometry and localized dyadic integral (generic, no 17b/14c content)

* `gridDist_triangle`, `gridDist_le_two_mul`, `gridDist_loc`: `D` satisfies the triangle inequality and `D(a,b) ≤ 2 |a - b|`
  (via the staged `gridVec` Euclidean representation), so `D(X_u, X'_u) ≤ 2b` forces `D(x,x') ≤ 2b + 2|X_u-x| + 2|X'_u-x'|`.
* `norm_pos_sub_le`: along a comparison flow the position moves at most `Rv * u` in time `u` if the speeds are `≤ Rv`
  (mean value inequality from `flow_ode`).
* `lintegral_rpow_neg_loc_le`: the localized form of the dyadic estimate `∫_{D ≤ ρ} D^{-b} dμ ≲ ρ^{p-b}` from a
  small-ball bound `μ{D ≤ r} ≤ A r^p` for `r ≤ ρ` (scaling reduction to the staged `ThClass.lintegral_rpow_neg_le`).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

theorem gridVec_add {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (a b c : Pos d) :
    gridVec q hq (a, c) = gridVec q hq (a, b) + gridVec q hq (b, c) := by
  ext k
  rcases k with j | c'
  · simp only [gridVec, PiLp.add_apply, Sum.elim_inl, PiLp.toLp_apply]; ring
  · simp only [gridVec, PiLp.add_apply, Sum.elim_inr, PiLp.toLp_apply]
    split_ifs <;> ring

theorem gridDist_triangle {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (a b c : Pos d) :
    gridDist q hq a c ≤ gridDist q hq a b + gridDist q hq b c := by
  rw [gridDist_eq_norm q hq (a, c), gridDist_eq_norm q hq (a, b), gridDist_eq_norm q hq (b, c),
    gridVec_add q hq a b c]
  exact norm_add_le _ _

theorem gridVec_self {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (b : Pos d) : gridVec q hq (b, b) = 0 := by
  ext k
  rcases k with j | c'
  · simp [gridVec]
  · simp only [gridVec, Sum.elim_inr, PiLp.toLp_apply, PiLp.zero_apply]
    split_ifs <;> simp

theorem gridDist_le_two_mul {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (a b : Pos d) :
    gridDist q hq a b ≤ 2 * ‖a - b‖ := by
  have h := norm_gridVec_sub_sq_le q hq (a, b) (b, b)
  have hz : gridVec q hq (a, b) - gridVec q hq (b, b) = gridVec q hq (a, b) := by
    rw [gridVec_self, sub_zero]
  rw [hz] at h
  simp only [sub_self, norm_zero] at h
  rw [← gridDist_eq_norm q hq (a, b)] at h
  refine (pow_le_pow_iff_left₀ (gridDist_nonneg q hq a b) (by positivity) two_ne_zero).1 ?_
  nlinarith [sq_nonneg ‖a - b‖]

theorem gridDist_loc {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (a a' X X' : Pos d) :
    gridDist q hq a a' ≤ gridDist q hq X X' + 2 * ‖X - a‖ + 2 * ‖X' - a'‖ := by
  have h1 := gridDist_triangle q hq a X a'
  have h2 := gridDist_triangle q hq X X' a'
  have h3 := gridDist_le_two_mul q hq a X
  have h4 := gridDist_le_two_mul q hq X' a'
  rw [norm_sub_rev] at h3
  have h5 : gridDist q hq X a' ≤ gridDist q hq X X' + gridDist q hq X' a' := h2
  linarith

/-- Mean value inequality for the position along a comparison flow: speeds `≤ Rv` move the position by at most `Rv u`. -/
theorem norm_pos_sub_le {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (z : Phase d)
    {u Rv : ℝ} (hu : 0 ≤ u) (htu : t + u ≤ Tst)
    (hR : ∀ τ ∈ Icc t (t + u), ‖(Ψ i t τ z).2‖ ≤ Rv) :
    ‖(Ψ i t (t + u) z).1 - z.1‖ ≤ Rv * u := by
  have hsub : Icc t (t + u) ⊆ Icc (0 : ℝ) Tst := fun τ hτ => ⟨ht.1.trans hτ.1, hτ.2.trans htu⟩
  have hder : ∀ τ ∈ Icc t (t + u), HasDerivWithinAt (fun τ' => (Ψ i t τ' z).1) (Ψ i t τ z).2
      (Icc t (t + u)) τ := fun τ hτ =>
    HasDerivWithinAt.mono ((hΨ.flow_ode i z t ht τ (hsub hτ)).fst) hsub
  have hmv := (convex_Icc t (t + u)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hR
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  have hid : Ψ i t t z = z := by rw [hΨ.flow_id i t ht]; rfl
  rw [hid] at hmv
  have : ‖t + u - t‖ = u := by rw [add_sub_cancel_left, Real.norm_of_nonneg hu]
  rw [this] at hmv
  exact hmv

/-- Localized dyadic estimate: `∫_{D ≤ ρ} D^{-b} dμ ≤ A' ρ^{p-b}`. -/
theorem lintegral_rpow_neg_loc_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {D : X → ℝ}
    (hD : Measurable D) (hD0 : ∀ x, 0 ≤ D x) {A p b ρ : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hbp : b < p)
    (hρ : 0 < ρ)
    (hvol : ∀ r : ℝ, 0 ≤ r → r ≤ ρ → μ {x | D x ≤ r} ≤ ENNReal.ofReal (A * r ^ p)) :
    ∫⁻ x in {x | D x ≤ ρ}, ENNReal.ofReal (D x ^ (-b)) ∂μ ≤
      ENNReal.ofReal (A * (1 + 2 ^ b / (1 - (2 : ℝ) ^ (b - p))) * ρ ^ (p - b)) := by
  have hp0 : 0 < p := lt_of_le_of_lt hb hbp
  set μ' : Measure X := μ.restrict {x | D x ≤ ρ} with hμ'
  have hS : MeasurableSet {x | D x ≤ ρ} := measurableSet_le hD measurable_const
  have hD' : Measurable (fun x => D x / ρ) := hD.div_const ρ
  have hD'0 : ∀ x, 0 ≤ D x / ρ := fun x => div_nonneg (hD0 x) hρ.le
  have hvol' : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      μ' {x | D x / ρ ≤ r} ≤ ENNReal.ofReal (A * ρ ^ p * r ^ p) := by
    intro r hr0 hr1
    have hsub : {x | D x / ρ ≤ r} = {x | D x ≤ r * ρ} := by
      ext x; simp only [mem_ofPred_eq]; rw [div_le_iff₀ hρ]
    rw [hμ', Measure.restrict_apply (measurableSet_le hD' measurable_const), hsub]
    refine (measure_mono inter_subset_left).trans ((hvol (r * ρ) (by positivity)
      (by nlinarith)).trans (le_of_eq ?_))
    rw [Real.mul_rpow hr0 hρ.le]; congr 1; ring
  have hmain := KineticRiesz.Impl.LaneA.ThClass.lintegral_rpow_neg_le μ' hD' hD'0
    (A := A * ρ ^ p) (p := p) (b := b) (by positivity) hb hbp hvol'
  have hμ'univ : μ' univ ≤ ENNReal.ofReal (A * ρ ^ p) := by
    rw [hμ', Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (hvol ρ hρ.le le_rfl)
  have hpt : ∀ x, ENNReal.ofReal (D x ^ (-b)) = ENNReal.ofReal (ρ ^ (-b)) *
      ENNReal.ofReal ((D x / ρ) ^ (-b)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
    congr 1
    rw [← Real.mul_rpow hρ.le (hD'0 x)]
    congr 1
    field_simp
  calc ∫⁻ x in {x | D x ≤ ρ}, ENNReal.ofReal (D x ^ (-b)) ∂μ
      = ENNReal.ofReal (ρ ^ (-b)) * ∫⁻ x, ENNReal.ofReal ((D x / ρ) ^ (-b)) ∂μ' := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x => hpt x
    _ ≤ ENNReal.ofReal (ρ ^ (-b)) * (ENNReal.ofReal (A * ρ ^ p) +
          ENNReal.ofReal (A * ρ ^ p * 2 ^ b / (1 - (2 : ℝ) ^ (b - p)))) :=
        mul_le_mul' le_rfl (hmain.trans (add_le_add hμ'univ le_rfl))
    _ = ENNReal.ofReal (A * (1 + 2 ^ b / (1 - (2 : ℝ) ^ (b - p))) * ρ ^ (p - b)) := by
        have hθ : (1 : ℝ) - (2 : ℝ) ^ (b - p) ≠ 0 := by
          have := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2) (show b - p < 0 by linarith)
          linarith
        have hθ0 : 0 ≤ 1 - (2 : ℝ) ^ (b - p) := by
          have := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2) (show b - p < 0 by linarith)
          linarith
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
        congr 1
        rw [Real.rpow_sub hρ, Real.rpow_neg hρ.le]
        field_simp

end KineticRiesz.Impl.LaneP.LemEst
