module

public import KineticRiesz.Impl.LaneC.LemFieldderRepeatSum

/-!
# lem:fieldder, node eq:repeat: exponent algebra per scale (l.2226-2250)

With one `b ∈ (max(2e,0), min(1,α-1))` and `θ = 1 - b/α`, every scale-`L` term at lag `σ ∈ (0,1]`
is `≤ 2 L^{d-2α+b} σ^{-b}`:
- position and matrix: `(σL^{-α-1} + HL^{-α}) L^d (L+σ)^{-α}`;
- velocity cutoff: `L^{-α}δ_L^{-1}(L^dδ_L^d + B₁^θB₂^{1-θ})`, using `δ_L ≤ 1`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

/-- Position and matrix terms of one scale. -/
theorem pos_alg {d : ℕ} {L σ H α b : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hH0 : 0 ≤ H) (hH1 : H ≤ 1)
    (hb : 0 ≤ b) (hbα : b ≤ α - 1) :
    (σ * L ^ (-α - 1) + H * L ^ (-α)) * (L ^ d * (L + σ) ^ (-α)) ≤
      2 * (L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b)) := by
  have hLσ : 0 < L + σ := by linarith
  have hσs : σ * (L + σ) ^ (-(1 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hLσ]; linarith
  have h1 := rpow_sum_neg_le hL hσ hb (a := α - 1) hbα
  have h2 := rpow_sum_neg_le hL hσ hb (a := α) (by linarith)
  have hsplit : (L + σ) ^ (-α) = (L + σ) ^ (-(α - 1)) * (L + σ) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hLσ]; ring_nf
  have eL1 : L ^ (-α - 1) * L ^ d * L ^ (-(α - 1 - b)) = L ^ ((d : ℝ) - 2 * α + b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL, ← Real.rpow_add hL]; ring_nf
  have eL2 : L ^ (-α) * L ^ d * L ^ (-(α - b)) = L ^ ((d : ℝ) - 2 * α + b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL, ← Real.rpow_add hL]; ring_nf
  have hA : 0 ≤ L ^ (-α - 1) * L ^ d := by positivity
  have hB : 0 ≤ L ^ (-α) * L ^ d := by positivity
  have hc0 : 0 ≤ L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b) := by positivity
  have t1 : σ * L ^ (-α - 1) * (L ^ d * (L + σ) ^ (-α)) ≤
      L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b) := by
    calc σ * L ^ (-α - 1) * (L ^ d * (L + σ) ^ (-α))
        = L ^ (-α - 1) * L ^ d * (σ * (L + σ) ^ (-(1 : ℝ))) * (L + σ) ^ (-(α - 1)) := by
          rw [hsplit]; ring
      _ ≤ L ^ (-α - 1) * L ^ d * 1 * (L + σ) ^ (-(α - 1)) := by gcongr
      _ ≤ L ^ (-α - 1) * L ^ d * 1 * (L ^ (-(α - 1 - b)) * σ ^ (-b)) := by gcongr
      _ = _ := by rw [← eL1]; ring
  have t2 : H * L ^ (-α) * (L ^ d * (L + σ) ^ (-α)) ≤ L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b) := by
    calc H * L ^ (-α) * (L ^ d * (L + σ) ^ (-α))
        ≤ 1 * L ^ (-α) * (L ^ d * (L ^ (-(α - b)) * σ ^ (-b))) := by gcongr
      _ = _ := by rw [← eL2]; ring
  nlinarith

/-- Velocity cutoff term of one scale (`θ = 1 - b/α`, `δ_L ∈ (0,1]`). -/
theorem band_alg {d : ℕ} {L δ σ α b : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hα : 0 < α) (hb : 0 ≤ b) (hbα : b ≤ α) (hbd : b + 1 ≤ d) :
    L ^ (-α) * δ⁻¹ * (L ^ d * δ ^ d + (L ^ d * L ^ (-α) * δ ^ d) ^ (1 - b / α) *
      (L ^ d * (δ ^ d * δ ^ (-α) * σ ^ (-α))) ^ (1 - (1 - b / α))) ≤
      2 * (L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b)) := by
  have hσb : 1 ≤ σ ^ (-b) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ hσ1 (by linarith)
  have hc0 : 0 ≤ L ^ ((d : ℝ) - 2 * α + b) := by positivity
  have partA : L ^ (-α) * δ⁻¹ * (L ^ d * δ ^ d) ≤ L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b) := by
    have e : L ^ (-α) * δ⁻¹ * (L ^ d * δ ^ d) = L ^ ((d : ℝ) - α) * δ ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_natCast L, ← Real.rpow_natCast δ, ← Real.rpow_neg_one δ]
      rw [show L ^ (-α) * δ ^ (-1 : ℝ) * (L ^ (d : ℝ) * δ ^ (d : ℝ)) =
        (L ^ (-α) * L ^ (d : ℝ)) * (δ ^ (-1 : ℝ) * δ ^ (d : ℝ)) by ring,
        ← Real.rpow_add hL, ← Real.rpow_add hδ]; ring_nf
    rw [e]
    have h1 : δ ^ ((d : ℝ) - 1) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
    have h2 : L ^ ((d : ℝ) - α) ≤ L ^ ((d : ℝ) - 2 * α + b) :=
      Real.rpow_le_rpow_of_exponent_ge hL hL1 (by linarith)
    calc L ^ ((d : ℝ) - α) * δ ^ ((d : ℝ) - 1) ≤ L ^ ((d : ℝ) - 2 * α + b) * 1 := by
          gcongr
      _ ≤ _ := by gcongr
  have partB : L ^ (-α) * δ⁻¹ * ((L ^ d * L ^ (-α) * δ ^ d) ^ (1 - b / α) *
      (L ^ d * (δ ^ d * δ ^ (-α) * σ ^ (-α))) ^ (1 - (1 - b / α))) =
      L ^ ((d : ℝ) - 2 * α + b) * δ ^ ((d : ℝ) - 1 - b) * σ ^ (-b) := by
    rw [← Real.rpow_natCast L, ← Real.rpow_natCast δ, ← Real.rpow_neg_one δ]
    simp only [Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hδ, Real.rpow_def_of_pos hσ,
      ← Real.exp_add, ← Real.exp_mul]
    congr 1
    field_simp
    ring
  have h3 : δ ^ ((d : ℝ) - 1 - b) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hB : L ^ ((d : ℝ) - 2 * α + b) * δ ^ ((d : ℝ) - 1 - b) * σ ^ (-b) ≤
      L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b) := by
    have : 0 ≤ L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b) := by positivity
    calc L ^ ((d : ℝ) - 2 * α + b) * δ ^ ((d : ℝ) - 1 - b) * σ ^ (-b)
        = (L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b)) * δ ^ ((d : ℝ) - 1 - b) := by ring
      _ ≤ (L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b)) * 1 := by gcongr
      _ = _ := by ring
  rw [mul_add]
  linarith [partA, partB ▸ hB]

end KineticRiesz.Impl.LaneC.LemFieldderAux
