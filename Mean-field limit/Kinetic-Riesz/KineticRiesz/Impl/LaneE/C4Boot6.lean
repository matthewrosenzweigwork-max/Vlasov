module

public import KineticRiesz.Impl.LaneE.C4Boot4

/-!
# th:main approximation chain, C4.2 node H2.boot B3: remainder smallness and the margin `δ₀` (source l.5368-5373; Q4 C3)

`remainder_le`: the remainder of C4Boot5.gap_slice_flow (omitted part with `V = P δ²`, `b₁ = K_b/δ`; mass `|m⁻¹ - 1| ≤ D δ²`)
is `≤ remConst · δ` for `0 < δ ≤ 1`. `exists_delta0`: a margin `δ₀ ∈ (0,1]` with `Q δ X ≤ 1/2`, depending only on `Q`, `X`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

/-- The constant `Q` of `remainder_le`. -/
noncomputable def remConst (Kρ C₁ M₀ M₁ Λ Kb D P : ℝ) : ℝ :=
  Kρ * M₀ * P + D * C₁ * M₀ + Kρ * M₁ * Λ * P + Kρ * M₀ * Kb * Λ * P + D * C₁ * M₁ * Λ + D * C₁ * M₀ * Kb * Λ

/-- H2.boot B3, remainder (source l.5368-5373: omitted part `O(δ)`, mass `1 - m_B = O(δ⁴)`): for `0 < δ ≤ 1`, the remainder `c`
of `gap_slice_flow` with `V = P δ²`, `b₁ = Kb/δ`, `|m⁻¹ - 1| ≤ D δ²` is `≤ remConst · δ`. -/
theorem remainder_le {Kρ C₁ M₀ M₁ Λ Kb D P δ a : ℝ} (hKρ : 0 ≤ Kρ) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hΛ : 0 ≤ Λ) (hKb : 0 ≤ Kb) (hD : 0 ≤ D) (hP : 0 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : |a| ≤ D * δ ^ 2) :
    (Kρ * (M₀ * (P * δ ^ 2)) + |a| * (C₁ * M₀)) +
        (Kρ * ((1 * (M₁ * Λ) + M₀ * (Kb / δ * Λ)) * (P * δ ^ 2)) + |a| * (C₁ * (1 * (M₁ * Λ) + M₀ * (Kb / δ * Λ)))) ≤
      remConst Kρ C₁ M₀ M₁ Λ Kb D P * δ := by
  have hδ0 := hδ.le
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have e1 : (1 * (M₁ * Λ) + M₀ * (Kb / δ * Λ)) * (P * δ ^ 2) = M₁ * Λ * P * δ ^ 2 + M₀ * Kb * Λ * P * δ := by
    field_simp
  have e2 : |a| * (C₁ * (1 * (M₁ * Λ) + M₀ * (Kb / δ * Λ))) = |a| * (C₁ * M₁ * Λ) + (|a| / δ) * (C₁ * M₀ * Kb * Λ) := by
    field_simp
  have had : |a| / δ ≤ D * δ := by
    rw [div_le_iff₀ hδ]; nlinarith
  have ha1 : |a| ≤ D * δ := ha.trans (mul_le_mul_of_nonneg_left hδ2 hD)
  rw [e1, e2]
  have t1 : Kρ * (M₀ * (P * δ ^ 2)) ≤ Kρ * M₀ * P * δ := by
    have := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ Kρ * M₀ * P); nlinarith
  have t2 : |a| * (C₁ * M₀) ≤ D * C₁ * M₀ * δ := by
    have := mul_le_mul_of_nonneg_right ha1 (by positivity : 0 ≤ C₁ * M₀); nlinarith
  have t3 : Kρ * (M₁ * Λ * P * δ ^ 2 + M₀ * Kb * Λ * P * δ) ≤ Kρ * M₁ * Λ * P * δ + Kρ * M₀ * Kb * Λ * P * δ := by
    have := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ Kρ * M₁ * Λ * P); nlinarith
  have t4 : |a| * (C₁ * M₁ * Λ) ≤ D * C₁ * M₁ * Λ * δ := by
    have := mul_le_mul_of_nonneg_right ha1 (by positivity : 0 ≤ C₁ * M₁ * Λ); nlinarith
  have t5 : |a| / δ * (C₁ * M₀ * Kb * Λ) ≤ D * C₁ * M₀ * Kb * Λ * δ := by
    have := mul_le_mul_of_nonneg_right had (by positivity : 0 ≤ C₁ * M₀ * Kb * Λ); nlinarith
  simp only [remConst]
  nlinarith [t1, t2, t3, t4, t5]

/-- H2.boot B3 margin (Q4 condition C3): for `Q, X ≥ 0` there is `δ₀ ∈ (0,1]`, depending only on `Q` and `X`, with
`Q δ X ≤ 1/2` for all `0 < δ ≤ δ₀`. (Instantiated with `Q = remConst`, `X = e^{AT}`, both independent of the step `ρ` and of `g`.) -/
theorem exists_delta0 {Q X : ℝ} (hQ : 0 ≤ Q) (hX : 0 ≤ X) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → Q * δ * X ≤ 1 / 2 := by
  refine ⟨1 / (2 * (Q * X) + 1), by positivity, ?_, fun δ hδ hδ₀ => ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith [mul_nonneg hQ hX]
  · have hQX : 0 ≤ Q * X := mul_nonneg hQ hX
    have h1 : Q * δ * X = (Q * X) * δ := by ring
    rw [h1]
    calc Q * X * δ ≤ Q * X * (1 / (2 * (Q * X) + 1)) := mul_le_mul_of_nonneg_left hδ₀ hQX
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith

end KineticRiesz.Impl.LaneE.C4
