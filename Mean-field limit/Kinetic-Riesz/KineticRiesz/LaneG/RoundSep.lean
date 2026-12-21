module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# th:round, node TR10a (part): the separation and grid-face exclusions (source l.6961-6975)

"Next require all four distances between distinct pairs to exceed `8B` at all times on the broken
lines. The speeds are bounded. Thus a violation for two pairs requires a separation less than `9B`
at one of `O(1+h/B)` mesh points. Integrating in the center of the new pair and summing over
previously inserted pairs bounds this additional exclusion probability by
`C N (1+h/B) B^d ≤ C N h B^{d-1} = C N^{1-a-c(d-1)} = o(1)`."
Exports: `exists_mesh_close` (mesh reduction), `measure_biUnion_ball_le` (union bound for a law of
density at most `K`), `tendsto_sep_rate` (the rate, from TR7's `1 - a - c(d-1) < 0` and `a < c`).
Also the grid-face rate (l.6963-6966): `tendsto_grid_rate`, `h E_N / D_x + E_N / D_v → 0` from
`h E_N = o(B)` (TR7, eq:resolution) and `b < c`, using `h D_v ≍ D_x`.
Consumer: TR10a. Mathlib-only, unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Union bound for a law with density at most `K` over balls of radius `r` around finitely many
points (source l.6971-6973: "integrating in the center of the new pair and summing"). -/
theorem measure_biUnion_ball_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) {K : ℝ≥0∞}
    (hμ : μ ≤ K • (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (P : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    μ (⋃ p ∈ P, Metric.ball p r) ≤
      P.card * (K * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) := by
  calc μ (⋃ p ∈ P, Metric.ball p r) ≤ ∑ p ∈ P, μ (Metric.ball p r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ P, K * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
      refine Finset.sum_le_sum fun p _ => ?_
      calc μ (Metric.ball p r) ≤ (K • (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Metric.ball p r) :=
            hμ _
        _ = K * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
          rw [Measure.smul_apply, smul_eq_mul, Measure.addHaar_ball_center]
    _ = P.card * (K * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Mesh reduction (source l.6969-6970: "the speeds are bounded. Thus a violation ... requires a
separation less than `9B` at one of `O(1 + h/B)` mesh points"). If a relative position `γ` moves at
speed at most `V` and is within `8B` of `0` at some `t ∈ [-h, h]`, then it is within `9B` of `0` at a
point `k B / V` of the mesh of spacing `B / V` with `|k| ≤ h V / B + 1`. -/
theorem exists_mesh_close {E : Type*} [NormedAddCommGroup E] (γ : ℝ → E) {V B h t : ℝ}
    (hV : 0 < V) (hB : 0 < B) (hγ : ∀ u v, ‖γ u - γ v‖ ≤ V * |u - v|) (ht : t ∈ Icc (-h) h)
    (hclose : ‖γ t‖ < 8 * B) :
    ∃ k : ℤ, |(k : ℝ)| ≤ h * V / B + 1 ∧ ‖γ (k * (B / V))‖ < 9 * B := by
  have hBV : 0 < B / V := div_pos hB hV
  refine ⟨round (t / (B / V)), ?_, ?_⟩
  · have h1 : |(round (t / (B / V)) : ℝ) - t / (B / V)| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have h2 : |t / (B / V)| ≤ h * V / B := by
      rw [abs_div, abs_of_pos hBV, div_le_iff₀ hBV]
      have : |t| ≤ h := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      calc |t| ≤ h := this
        _ = h * V / B * (B / V) := by field_simp
    calc |(round (t / (B / V)) : ℝ)| ≤ |(round (t / (B / V)) : ℝ) - t / (B / V)| + |t / (B / V)| := by
          simpa using abs_add_le ((round (t / (B / V)) : ℝ) - t / (B / V)) (t / (B / V))
      _ ≤ 1 / 2 + h * V / B := add_le_add h1 h2
      _ ≤ h * V / B + 1 := by linarith
  · have h1 : |(round (t / (B / V)) : ℝ) - t / (B / V)| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have h3 : |(round (t / (B / V)) : ℝ) * (B / V) - t| ≤ B / V / 2 := by
      have : (round (t / (B / V)) : ℝ) * (B / V) - t =
          ((round (t / (B / V)) : ℝ) - t / (B / V)) * (B / V) := by field_simp
      rw [this, abs_mul, abs_of_pos hBV]
      nlinarith
    have h4 : ‖γ ((round (t / (B / V)) : ℝ) * (B / V)) - γ t‖ ≤ B / 2 := by
      calc ‖γ ((round (t / (B / V)) : ℝ) * (B / V)) - γ t‖
          ≤ V * |(round (t / (B / V)) : ℝ) * (B / V) - t| := hγ _ _
        _ ≤ V * (B / V / 2) := mul_le_mul_of_nonneg_left h3 hV.le
        _ = B / 2 := by field_simp
    calc ‖γ ((round (t / (B / V)) : ℝ) * (B / V))‖
        ≤ ‖γ ((round (t / (B / V)) : ℝ) * (B / V)) - γ t‖ + ‖γ t‖ := norm_le_norm_sub_add _ _
      _ < B / 2 + 8 * B := by linarith
      _ ≤ 9 * B := by linarith


/-- Rate of the separation exclusion (source l.6973-6975): with `h = N^{-a}`, `B = N^{-c}`, `a < c`
and `1 - a - c(d-1) < 0` (TR7), `N (1 + h/B) B^d = N^{1-cd} + N^{1-a-c(d-1)} → 0`. -/
theorem tendsto_sep_rate {d : ℕ} {a c : ℝ} (hac : a < c) (he : 1 - a - c * ((d : ℝ) - 1) < 0) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 + (N : ℝ) ^ (-a) / (N : ℝ) ^ (-c)) * ((N : ℝ) ^ (-c)) ^ d)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - c * d) + (N : ℝ) ^ (1 - a - c * ((d : ℝ) - 1)))
      atTop (𝓝 0) := by
    have e1 : 1 - c * (d : ℝ) < 0 := by nlinarith
    simpa using ((tendsto_rpow_neg_atTop (y := -(1 - c * d)) (by linarith)).comp
        tendsto_natCast_atTop_atTop |>.congr (fun N => by simp)).add
      ((tendsto_rpow_neg_atTop (y := -(1 - a - c * ((d : ℝ) - 1))) (by linarith)).comp
        tendsto_natCast_atTop_atTop |>.congr (fun N => by simp))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast ((N : ℝ) ^ (-c)) d, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
  have e1 : (N : ℝ) ^ (1 - c * d) = N * (N : ℝ) ^ (-c * d) := by
    rw [show 1 - c * (d : ℝ) = 1 + -c * d by ring, Real.rpow_add hx, Real.rpow_one]
  have e2 : (N : ℝ) ^ (1 - a - c * ((d : ℝ) - 1)) = N * (N : ℝ) ^ (-a - -c) * (N : ℝ) ^ (-c * d) := by
    rw [show 1 - a - c * ((d : ℝ) - 1) = 1 + (-a - -c) + -c * d by ring, Real.rpow_add hx,
      Real.rpow_add hx, Real.rpow_one]
  rw [e1, e2]
  ring


/-- Rate of the grid-face exclusion (source l.6963-6966): with `h = N^{-a}`, `B = N^{-c}`,
`D_x = C_x N^{-b}`, `D_v = C_v N^{a-b}` (so `h D_v ≍ D_x`) and `b < c`, if `h E_N = o(B)` then
`h E_N / D_x + E_N / D_v → 0`. -/
theorem tendsto_grid_rate {a b c Cx Cv : ℝ} (hbc : b < c) (hCx : 0 < Cx) (hCv : 0 < Cv)
    {E : ℕ → ℝ} (hE : Tendsto (fun N : ℕ => (N : ℝ) ^ (-a) * E N / (N : ℝ) ^ (-c)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-a) * E N / (Cx * (N : ℝ) ^ (-b)) +
      E N / (Cv * (N : ℝ) ^ (a - b))) atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ (b - c)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := -(b - c)) (by linarith)).comp
      tendsto_natCast_atTop_atTop |>.congr (fun N => by simp)
  have hlim := (hE.mul hp).mul_const (1 / Cx + 1 / Cv)
  rw [zero_mul, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := Real.rpow_pos_of_pos hx (-a)
  have hb := Real.rpow_pos_of_pos hx (-b)
  have hc := Real.rpow_pos_of_pos hx (-c)
  have e1 : (N : ℝ) ^ (b - c) = (N : ℝ) ^ (-c) / (N : ℝ) ^ (-b) := by
    rw [← Real.rpow_sub hx]; ring_nf
  have e2 : (N : ℝ) ^ (a - b) = (N : ℝ) ^ (-b) / (N : ℝ) ^ (-a) := by
    rw [← Real.rpow_sub hx]; ring_nf
  rw [e1, e2]
  field_simp

end KineticRiesz.Impl.LaneG.Round
