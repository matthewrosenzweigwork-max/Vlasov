module

public import KineticRiesz.Impl.LaneG.FailEntSchur

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] part (e): the elimination bound at both endpoints `σ = ±1` (lane F)

Source l.6510-6511 ("Reversal of time and orthogonal changes give the other case") and l.6666-6690. The staged
`schur_tide_lower` is the outgoing case (time `+h`): `∂Y(h) ≈ −(h³/3) c T`, `∂Y'(h) ≈ −h² c T`, `Λ ≈ h I`, with
`T = D²K₀(D)[·, w]`. At the incoming endpoint (time `s = −h`) the leading terms are `−(s³/3) c T = +(h³/3) c T`,
`−s² c T` and `Λ ≈ s I` (this is the σ-form of [5e-TIDE]). The σ = −1 case reduces to the staged lemma with
`w ↦ −w`, `Q ↦ −Q`, `Λ ↦ −Λ` (`T` is linear in `w`, and `(−Λ)(−Q) = ΛQ`, so the eliminated block is unchanged).
UNCONDITIONAL. Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `D²K₀(x)[·, w]` is linear in `w`: negation. -/
theorem tideCLM_neg_right (x w : E) : tideCLM x (-w) = -tideCLM x w := by
  ext ξ
  rw [tideCLM_apply, neg_apply, tideCLM_apply]
  simp only [tideVec, inner_neg_right, inner_neg_left]
  module

/-- **Elimination bound at the endpoint `σ h`, `σ = ±1`.** Same conclusion as `schur_tide_lower`, with the leading terms
written at the signed time `s = σ h`: `∂Y ≈ −(s³/3) c T`, `∂Y' ≈ −s² c T`, `Λ ≈ s I`. -/
theorem schur_tide_lower_sign {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : U →L[ℝ] X) (B : E →L[ℝ] X) (R : U →L[ℝ] E) (Ainv : X →L[ℝ] U)
    (hleft : ∀ u, Ainv (A u) = u) (P Q G' : E →L[ℝ] E) {D w : E} {σ c h δ ρ e₁ e₂ e₃ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) (hh : 0 < h) (hδ : 0 < δ) (hD : δ < ‖D‖) (hDρ : ‖D‖ ≤ ρ)
    (hDw : δ < |⟪D, w⟫|)
    (hP : ‖P + ((σ * h) ^ 3 / 3) • (c • tideCLM D w)‖ ≤ e₁)
    (hQ : ‖Q + (σ * h) ^ 2 • (c • tideCLM D w)‖ ≤ e₂)
    (hG : ‖G' - (σ * h) • ContinuousLinearMap.id ℝ E‖ ≤ h * e₃)
    (hsmall : e₁ + ‖G'‖ * e₂ + h ^ 3 * e₃ * ‖c • tideCLM D w‖ + ‖R‖ * ‖Ainv‖ * ‖B‖ ≤
      2 / 3 * h ^ 3 * c * δ / ρ ^ 4) (u : U) (v : E) :
    ‖u‖ + ‖v‖ ≤ schurConst ‖Ainv‖ ‖B‖ ‖R‖ (2 / 3 * h ^ 3 * c * δ / ρ ^ 4) *
      (‖A u + B v‖ + ‖R u + (P - G'.comp Q) v‖) := by
  rcases hσ with rfl | rfl
  · rw [one_mul] at hP hQ hG
    exact schur_tide_lower A B R Ainv hleft P Q G' hc hh hδ hD hDρ hDw hP hQ hG hsmall u v
  · have hT := tideCLM_neg_right D w
    have hcomp : (-G').comp (-Q) = G'.comp Q := by
      ext ξ
      simp
    have hDw' : δ < |⟪D, -w⟫| := by rwa [inner_neg_right, abs_neg]
    have hP' : ‖P + (h ^ 3 / 3) • (c • tideCLM D (-w))‖ ≤ e₁ := by
      have : P + (h ^ 3 / 3) • (c • tideCLM D (-w)) = P + ((-1 * h) ^ 3 / 3) • (c • tideCLM D w) := by
        rw [hT]
        module
      rw [this]
      exact hP
    have hQ' : ‖-Q + h ^ 2 • (c • tideCLM D (-w))‖ ≤ e₂ := by
      have : -Q + h ^ 2 • (c • tideCLM D (-w)) = -(Q + (-1 * h) ^ 2 • (c • tideCLM D w)) := by
        rw [hT]
        module
      rw [this, norm_neg]
      exact hQ
    have hG' : ‖-G' - h • ContinuousLinearMap.id ℝ E‖ ≤ h * e₃ := by
      have : -G' - h • ContinuousLinearMap.id ℝ E = -(G' - (-1 * h) • ContinuousLinearMap.id ℝ E) := by
        module
      rw [this, norm_neg]
      exact hG
    have hsmall' : e₁ + ‖-G'‖ * e₂ + h ^ 3 * e₃ * ‖c • tideCLM D (-w)‖ + ‖R‖ * ‖Ainv‖ * ‖B‖ ≤
        2 / 3 * h ^ 3 * c * δ / ρ ^ 4 := by
      rw [norm_neg, hT, smul_neg, norm_neg]
      exact hsmall
    have := schur_tide_lower A B R Ainv hleft P (-Q) (-G') hc hh hδ hD hDρ hDw' hP' hQ' hG' hsmall' u v
    rwa [hcomp] at this

end KineticRiesz.Impl.LaneG.FailEnt
