module

public import KineticRiesz.Impl.LaneH.GavgMeanAvg

/-! # Lane H checked helpers: lem:gavg chain, node G7 (the mean), part 4: the moduli
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
The three small quantities of the mean (l.7817-7834):
* `restrictDensity_le_div`: `c_η ≤ c / Z_η` (removing a restriction costs the reciprocal normalizer);
* `omega_p_eventually`: `p(v - U(t)) ≤ p(v - U_∞) + ε'` uniformly once `t` is far out (uniform scattering and
  uniform continuity of `p`);
* `omega_c_small`: `c(x - Δ) ≤ c(x) + ε'` for every shift `‖Δ‖ ≤ ρ` with `ρ` small (uniform continuity of `c`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

theorem restrictDensity_le_div {r : ℝ} {q : Pos d → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hZ : 0 < restrictNorm r q) (x : Pos d) : restrictDensity r q x ≤ q x / restrictNorm r q := by
  rw [restrictDensity_eq]
  exact div_le_div_of_nonneg_right (indicator_le_self' (fun y _ => hq y) x) hZ.le

/-- A uniformly continuous `q` moves by at most `ε'` under shifts of size `≤ ρ`, for `ρ` small. -/
theorem omega_c_small {q : Pos d → ℝ} (hq : UniformContinuous q) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ρ > 0, ∀ x Δ : Pos d, ‖Δ‖ ≤ ρ → q (x - Δ) ≤ q x + ε' := by
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuous_iff.1 hq ε' hε'
  refine ⟨ρ / 2, by linarith, fun x Δ hΔ => ?_⟩
  have hd : dist (x - Δ) x < ρ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
  have := h hd
  rw [Real.dist_eq] at this
  linarith [(abs_lt.1 this).2]

/-- Uniform scattering plus uniform continuity: `p(v - U(t)) ≤ p(v - U_∞) + ε'` for `t` far out. -/
theorem omega_p_eventually {l : Filter ℝ} {q : Pos d → ℝ} (hq : UniformContinuous q)
    {Φ : ℝ → Phase d → Phase d} {Uinf : Phase d → Pos d} {T : Set (Phase d)}
    (hU : TendstoUniformlyOn (fun t z => (Φ t z).2) Uinf l T) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ t in l, ∀ w ∈ T, ∀ v : Pos d, q (v - (Φ t w).2) ≤ q (v - Uinf w) + ε' := by
  obtain ⟨ρ, hρ, h⟩ := omega_c_small hq hε'
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ρ hρ] with t ht w hw v
  have hΔ : ‖(Φ t w).2 - Uinf w‖ ≤ ρ := by
    have := ht w hw; rw [dist_comm, dist_eq_norm] at this; exact this.le
  have e : v - (Φ t w).2 = (v - Uinf w) - ((Φ t w).2 - Uinf w) := by abel
  rw [e]
  exact h _ _ hΔ

end KineticRiesz.Impl.LaneH
