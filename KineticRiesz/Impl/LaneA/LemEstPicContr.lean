module

public import KineticRiesz.Impl.LaneA.LemEstPicMap
public import KineticRiesz.Impl.LaneA.LemEstPicPrem

/-!
# lem:est LE-8h-2h (author A): the Picard map contracts (conditional on 8g)

For two fields `F, F'` whose full fields `picG ζ S F`, `picG ζ S F'` have flows (`PicFlowSpec`), a global Lipschitz bound
`Cg` for `picG ζ S F`, and support radius `R` for both densities, a gap `‖F_u - F'_u‖ ≤ A e^{bu}` on `[0,T]` gives
`‖𝒯F_t - 𝒯F'_t‖ ≤ W Λ fc(R) e^{(1+Cg)T} A e^{bt}/b` on `[0,T]`, with `W = Σ|ω_j|`. This is 8g (`le8g_contract`, premise
until AH's proof is staged) applied to `G = picG ζ S F`, `G' = picG ζ S F'` (gap `= ‖F - F'‖`, since `ζ S_i` cancels).
Constants (C-2): `Λ`, `Cg`, `R` come before `b`, and the contraction factor is `κ = W Λ fc(R) e^{(1+Cg)T}/b`.
-/

set_option autoImplicit false

public section

open Set MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicContr

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstPicClass
  KineticRiesz.Impl.LaneA.LemEstPicMap KineticRiesz.Impl.LaneA.LemEstPicPrem

variable {d n : ℕ}

/-- **LE-8h-2h (conditional on 8g).** Weighted contraction of the Picard map. -/
theorem pic_contr_of_helpers (h8g : le8g_contract) (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} (hf₀m : Measurable f₀) {Af : ℝ} (hAf : ∀ z, |f₀ z| ≤ Af) {Λ : ℝ≥0}
    (hΛ : LipschitzWith Λ f₀) (ω : Fin n → ℝ) {ζ : Pos d → ℝ} {S : Fin n → Pos d → Pos d} {T Cg R A b : ℝ}
    (hCg : 0 ≤ Cg) (hA : 0 ≤ A) (hb : 0 < b) {F F' : ℝ → Pos d → Pos d}
    (hY : PicFlowSpec T (picG ζ S F) (picY T (picG ζ S F)))
    (hY' : PicFlowSpec T (picG ζ S F') (picY T (picG ζ S F')))
    (hlip : ∀ i r x x', ‖picG ζ S F i r x - picG ζ S F i r x'‖ ≤ Cg * ‖x - x'‖)
    (hsupp : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (picY T (picG ζ S F) i t 0 y) ≠ 0 → ‖y‖ ≤ R)
    (hsupp' : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (picY T (picG ζ S F') i t 0 y) ≠ 0 → ‖y‖ ≤ R)
    (hgap : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖F u x - F' u x‖ ≤ A * Real.exp (b * u)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖picT s f₀ ω ζ S T F t x - picT s f₀ ω ζ S T F' t x‖ ≤
      (∑ j, |ω j|) * ((Λ * fieldConst d s R) * (Real.exp ((1 + Cg) * T) * (A * Real.exp (b * t) / b))) := by
  intro t ht x
  unfold le8g_contract at h8g
  have hL : ∀ i, ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith ⟨Cg, hCg⟩ (picG ζ S F i u) := fun i u _ =>
    LipschitzWith.of_dist_le_mul fun y y' => by
      rw [dist_eq_norm, dist_eq_norm]; exact hlip i u y y'
  have hG : ∀ i, ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖picG ζ S F i u y - picG ζ S F' i u y‖ ≤ A * Real.exp (b * u) :=
    fun i u hu y => by
      simp only [picG, add_sub_add_left_eq_sub]
      exact hgap u hu y
  have h := h8g d n s hd hs0 hsd f₀ ω (picG ζ S F) (picG ζ S F') (picY T (picG ζ S F)) (picY T (picG ζ S F'))
    T ⟨Cg, hCg⟩ Λ Af R A b hA hb hf₀m hAf hΛ hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY'.1 hY'.2.1 hY'.2.2.1 hY'.2.2.2.1
    hL hG hsupp hsupp' t ht x
  simp only [picT, clampT_of_mem ht]
  exact h

end KineticRiesz.Impl.LaneA.LemEstPicContr
