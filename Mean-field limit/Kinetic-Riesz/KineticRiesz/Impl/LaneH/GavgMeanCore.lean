module

public import KineticRiesz.Impl.LaneH.GavgMean
public import KineticRiesz.Impl.LaneH.GavgPush

/-! # Lane H checked helper: lem:gavg chain, node G7 (the mean), part 2: the deterministic core
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`mean_core`: the center-average of the ideal component density at a phase point `z` is at most
`((c(x) + ω_c)/Z_c) ∫ G₀(w) (p(v - U_∞(w)) + ω_p)/Z_p dw`, where `Z_c, Z_p` are the restriction normalizers
("remove both restrictions at the reciprocal probability cost", l.7817-7818), `ω_c` bounds the shift of `c` by
`ℓ(u(v - U(u)) + Y(u))` and `ω_p` the replacement of `U(u)` by its limit (l.7829-7833). Combines the Jacobian-one
change of variables (`lintegral_ideal_avg`) with the transport of the packet law (`lintegral_sol_comp_flow`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem mean_core (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {A u : ℝ} (hA : 0 < A) (hu : u ∈ Icc (-A) A) (hGu : Measurable (G u)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {cf pf c p : Pos d → ℝ} (hcf : Measurable cf) (hpf : Measurable pf) {Zc Zp : ℝ} (hZc : 0 < Zc) (hZp : 0 < Zp)
    (hcle : ∀ x, cf x ≤ c x / Zc) (hple : ∀ x, pf x ≤ p x / Zp)
    {Uinf : Phase d → Pos d} {z : Phase d} {ωc ωp : ℝ}
    (hωc : ∀ w ∈ tsupport (G 0), c (z.1 - ℓ • (u • (z.2 - (Φ u w).2) + (Φ u w).1)) ≤ c z.1 + ωc)
    (hωp : ∀ w ∈ tsupport (G 0), p (z.2 - (Φ u w).2) ≤ p (z.2 - Uinf w) + ωp) :
    ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (cf q.1) * ENNReal.ofReal (pf q.2) *
        ENNReal.ofReal ((ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - q.1) - u • q.2, z.2 - q.2))
          ∂((volume : Measure (Pos d)).prod volume) ≤
      ENNReal.ofReal ((c z.1 + ωc) / Zc) *
        ∫⁻ w, ENNReal.ofReal (G 0 w) * ENNReal.ofReal ((p (z.2 - Uinf w) + ωp) / Zp) := by
  rw [lintegral_ideal_avg hℓ hGu hcf hpf z]
  have hpush := lintegral_sol_comp_flow (Or.inl hs) (a := -A) (b := A) (by linarith) (by linarith)
    hA.le (hG (-A) A (by linarith) hA.le).1.1 (hG (-A) A (by linarith) hA.le).2 hu
    (fun w => ENNReal.ofReal (cf (z.1 - ℓ • (u • (z.2 - w.2) + w.1))) *
      ENNReal.ofReal (pf (z.2 - w.2)))
  have e1 : (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume := rfl
  rw [← e1]
  simp only [mul_assoc] at hpush ⊢
  rw [hpush, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ tsupport (G 0)
  · rw [mul_left_comm]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal ?_))
    · exact (hcle _).trans (div_le_div_of_nonneg_right (hωc w hw) hZc.le)
    · exact (hple _).trans (div_le_div_of_nonneg_right (hωp w hw) hZp.le)
  · have h0 : G 0 w = 0 := image_eq_zero_of_notMem_tsupport hw
    simp [h0]

end KineticRiesz.Impl.LaneH
