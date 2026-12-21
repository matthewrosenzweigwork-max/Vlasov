module

public import KineticRiesz.Impl.LaneG.I1C2Deriv

/-!
# I1-C2, node C2-4 (bounds): uniform bounds on the normalized profile (lane F)

Uniformly in `b ∈ [b₁, b₂]` and `|u₀| ≤ U`, for every unit log pair `(Y, Y')`, `R = |Y|`,
`L = log(2 + |u|)` (source l.5971-5974: "use `|u-u₀||Y'| ≤ CR` and `|u-u₀|²|Y''| ≤ CR` in the
position derivatives"):
`(1+|u|)√L ≤ M R`, `|Y'|² ≤ M L`, `|u-u₀| ≤ M R`, `|u-u₀||Y'| ≤ M R`, `|u-u₀|² ≤ M R²`.
Inputs: G's staged eq:logbounds `logOrbit_bounds` and the energy identity `speed_sq`
(`|Y'|² = b² + 2 log R`), provenance G.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

theorem profile_bounds {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) {U : ℝ} (hU : 0 ≤ U) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b ∈ Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
      ∀ u u₀ : ℝ, |u₀| ≤ U →
        (1 + |u|) * Real.sqrt (Real.log (2 + |u|)) ≤ M * ‖Y u‖ ∧
        ‖Y' u‖ ^ 2 ≤ M * Real.log (2 + |u|) ∧
        |u - u₀| ≤ M * ‖Y u‖ ∧
        |u - u₀| * ‖Y' u‖ ≤ M * ‖Y u‖ ∧
        |u - u₀| ^ 2 ≤ M * ‖Y u‖ ^ 2 := by
  obtain ⟨⟨c, C, hc, hcC⟩, -⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsl2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hl2
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hlC : 0 ≤ Real.log C' := Real.log_nonneg hC'1
  set K := (b₂ ^ 2 + 2 * Real.log C') / Real.log 2 + 3 with hK
  have hK0 : 0 ≤ K := by positivity
  set M := 1 + 1 / c + K + (1 + U) * Real.sqrt K / c + (1 + U) / (c * Real.sqrt (Real.log 2)) +
    (1 + U) ^ 2 / (c ^ 2 * Real.log 2) with hM
  have t1 : 0 ≤ 1 / c := by positivity
  have t3 : 0 ≤ (1 + U) * Real.sqrt K / c := by positivity
  have t4 : 0 ≤ (1 + U) / (c * Real.sqrt (Real.log 2)) := by positivity
  have t5 : 0 ≤ (1 + U) ^ 2 / (c ^ 2 * Real.log 2) := by positivity
  refine ⟨M, by linarith, fun b hb Y Y' h u u₀ hu₀ => ?_⟩
  obtain ⟨hlo, hup⟩ := hcC b hb Y Y' h u
  set R := ‖Y u‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  set L := Real.log (2 + |u|) with hL
  have hLl2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith [abs_nonneg u])
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hLl2
  have hsL : Real.sqrt (Real.log 2) ≤ Real.sqrt L := Real.sqrt_le_sqrt hLl2
  set Λ := (1 + |u|) * Real.sqrt L with hΛ
  have hu1 : 0 < 1 + |u| := by positivity
  have hΛR : Λ ≤ R / c := by rw [le_div_iff₀ hc]; linarith
  -- (1) `Λ ≤ M R`
  have h1 : Λ ≤ M * R := by
    calc Λ ≤ R / c := hΛR
      _ = 1 / c * R := by ring
      _ ≤ M * R := mul_le_mul_of_nonneg_right (by linarith) hR0
  -- `1 + |u| ≤ R / (c √log 2)`
  have h1u : 1 + |u| ≤ R / (c * Real.sqrt (Real.log 2)) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 + |u|) * Real.sqrt (Real.log 2) ≤ Λ := mul_le_mul_of_nonneg_left hsL hu1.le
    nlinarith
  -- (2) speed
  have hRpos : 0 < R := norm_pos_iff.2 (h.ne u)
  have hlogR : Real.log R ≤ Real.log C' + L + L / 2 := by
    have hΛpos : 0 < Λ := mul_pos hu1 (Real.sqrt_pos.2 hL0)
    have hRC : R ≤ C' * Λ := hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΛpos.le)
    have e1 : Real.log (C' * Λ) = Real.log C' + Real.log (1 + |u|) + Real.log L / 2 := by
      rw [Real.log_mul (by positivity) hΛpos.ne', hΛ, Real.log_mul hu1.ne' (Real.sqrt_pos.2 hL0).ne',
        Real.log_sqrt hL0.le]
      ring
    have e2 : Real.log (1 + |u|) ≤ L := Real.log_le_log hu1 (by linarith)
    have e3 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
    calc Real.log R ≤ Real.log (C' * Λ) := Real.log_le_log hRpos hRC
      _ ≤ _ := by rw [e1]; linarith
  have hbb : b ^ 2 ≤ b₂ ^ 2 := by
    have := hb.1; have := hb.2
    nlinarith
  have h2 : ‖Y' u‖ ^ 2 ≤ K * L := by
    rw [PairAngle.IsLogPair.speed_sq h u]
    have hq : b₂ ^ 2 + 2 * Real.log C' ≤ (b₂ ^ 2 + 2 * Real.log C') / Real.log 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hLl2 (by positivity)
    rw [hK]
    nlinarith
  have h2' : ‖Y' u‖ ^ 2 ≤ M * L := h2.trans (mul_le_mul_of_nonneg_right (by linarith) hL0.le)
  have hY'le : ‖Y' u‖ ≤ Real.sqrt K * Real.sqrt L := by
    rw [← Real.sqrt_mul hK0]
    exact Real.le_sqrt_of_sq_le h2
  -- (3)
  have hdu : |u - u₀| ≤ (1 + U) * (1 + |u|) := by
    have := abs_sub u u₀
    nlinarith [abs_nonneg u]
  have h3 : |u - u₀| ≤ (1 + U) / (c * Real.sqrt (Real.log 2)) * R := by
    calc |u - u₀| ≤ (1 + U) * (1 + |u|) := hdu
      _ ≤ (1 + U) * (R / (c * Real.sqrt (Real.log 2))) :=
        mul_le_mul_of_nonneg_left h1u (by linarith)
      _ = _ := by ring
  have h3' : |u - u₀| ≤ M * R := h3.trans (mul_le_mul_of_nonneg_right (by linarith) hR0)
  -- (4)
  have h4 : |u - u₀| * ‖Y' u‖ ≤ M * R := by
    calc |u - u₀| * ‖Y' u‖ ≤ (1 + U) * (1 + |u|) * (Real.sqrt K * Real.sqrt L) :=
          mul_le_mul hdu hY'le (norm_nonneg _) (by positivity)
      _ = (1 + U) * Real.sqrt K * Λ := by rw [hΛ]; ring
      _ ≤ (1 + U) * Real.sqrt K * (R / c) := mul_le_mul_of_nonneg_left hΛR (by positivity)
      _ = (1 + U) * Real.sqrt K / c * R := by ring
      _ ≤ M * R := mul_le_mul_of_nonneg_right (by linarith) hR0
  -- (5)
  have h5 : |u - u₀| ^ 2 ≤ M * R ^ 2 := by
    have ha : 0 ≤ |u - u₀| := abs_nonneg _
    calc |u - u₀| ^ 2 ≤ ((1 + U) / (c * Real.sqrt (Real.log 2)) * R) ^ 2 :=
          pow_le_pow_left₀ ha h3 2
      _ = (1 + U) ^ 2 / (c ^ 2 * Real.log 2) * R ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hl2.le]
      _ ≤ M * R ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact ⟨h1, h2', h3', h4, h5⟩

end KineticRiesz.Impl.LaneG.I1C2
