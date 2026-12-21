module

public import KineticRiesz.Impl.LaneD.FieldQuant

/-! # Lane H checked helper: lem:packet P7 (field bound from a C^m bound on a density of fixed support)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P7 (source l.7332-7340: "Putting the derivatives on the
density near the origin gives ‖E_u‖_{C^{m-1}} ≤ C‖χ g_s‖_{L¹}‖ρ_u‖_{C^m} + C‖∇((1-χ)g_s)‖_{C^{m-1}}‖ρ_u‖_{L¹}").
* `field_bound_of_support`: one constant `K` (depending on `d, s`) such that, whenever the density `ρ_φ` vanishes
  outside `closedBall 0 R` and `‖D^{k+1} ρ_φ‖ ≤ M`, `‖D^k F_φ‖ ≤ K (1+R)^{d+2} M`.
Reuse: staged `LaneD.FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le` (weighted form), specialised to fixed support.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz

variable {d : ℕ}

theorem field_bound_of_support {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) →
      ∀ (R : ℝ), 0 ≤ R → (∀ y : Pos d, R < ‖y‖ → spatialDensity φ y = 0) →
      ∀ (k : ℕ) (M : ℝ), (∀ y, ‖iteratedFDeriv ℝ (k + 1) (spatialDensity φ) y‖ ≤ M) →
        ∀ x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s φ) x‖ ≤ K * ((1 + R) ^ ((d : ℝ) + 2) * M) := by
  obtain ⟨K, hK0, hK⟩ := KineticRiesz.Impl.LaneD.FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le hs
  refine ⟨K, hK0, fun φ hφ hdec R hR hsupp k M hM => hK φ hφ hdec k _ (fun y => ?_)⟩
  set e : ℝ := (d : ℝ) + 2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rcases le_or_gt ‖y‖ R with hy | hy
  · have h1 : 0 < 1 + ‖y‖ := by positivity
    have h2 : (1 + ‖y‖) ^ e ≤ (1 + R) ^ e := Real.rpow_le_rpow h1.le (by linarith) (by positivity)
    have h3 : 1 ≤ (1 + R) ^ e * (1 + ‖y‖) ^ (-e) := by
      rw [Real.rpow_neg h1.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos h1 _)]
      exact h2
    calc ‖iteratedFDeriv ℝ (k + 1) (spatialDensity φ) y‖ ≤ M := hM y
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * ((1 + R) ^ e * (1 + ‖y‖) ^ (-e)) := mul_le_mul_of_nonneg_left h3 hM0
      _ = (1 + R) ^ e * M * (1 + ‖y‖) ^ (-e) := by ring
  · have hev : spatialDensity φ =ᶠ[𝓝 y] (0 : Pos d → ℝ) := by
      have hopen : IsOpen {w : Pos d | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hy] with w hw
      exact hsupp w hw
    rw [(hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    have : 0 ≤ (1 + R) ^ e := by positivity
    have : 0 ≤ (1 + ‖y‖) ^ (-e) := by positivity
    positivity

end KineticRiesz.Impl.LaneH.Packet
