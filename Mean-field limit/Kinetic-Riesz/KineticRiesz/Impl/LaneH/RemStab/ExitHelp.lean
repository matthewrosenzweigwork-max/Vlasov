module

public import KineticRiesz.Impl.LaneH.RemStab.ExitWq
public import KineticRiesz.Impl.LaneH.RemStab.WinField

/-! # Lane H checked helper: rem:stability node RS5, fork step F6e-1 (density closeness and low norms at one time)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b, condition R14b-4).
Source: rem:stability l.9858-9882; design Workers/H/notes/RS5_F6_plan.txt.
* `density_close`: a weighted phase bound `|g - f| ≤ δ ⟨z⟩^{-2(d+1)}` gives `|ρ_g - ρ_f| ≤ δ ∫ ⟨v⟩^{-(d+1)}`;
* `iteratedFDeriv_density_eq_zero`: if `g` vanishes off the ball of radius `R`, every derivative of `ρ_g` vanishes at `‖x‖ > R`;
* `wq_close_time`: for two phase functions vanishing off the `R`-ball, `D^m(ρ_g - ρ_f)` of sup norm `≤ ε` and a weighted bound of
  `D^m ρ_f`, `wq (d+2) m ρ_g ≤ wq (d+2) m ρ_f + d^m (1+R)^{d+2} ε` (F6c `wq_le_add`).
Pure analysis; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Function
open KineticRiesz KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.CoordExp

variable {d : ℕ}

/-- F6e-1a. Density closeness from a weighted phase bound. -/
theorem density_close {g f : Phase d → ℝ} {δ : ℝ} (hg : ∀ x, Integrable (fun v => g (x, v)))
    (hf : ∀ x, Integrable (fun v => f (x, v)))
    (h : ∀ z, |g z - f z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) (x : Pos d) :
    |spatialDensity g x - spatialDensity f x| ≤ δ * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
  have hδ : 0 ≤ δ := by
    have := (abs_nonneg _).trans (h 0)
    have hp : 0 < ((1 + ‖(0 : Phase d)‖) ^ (2 * (d + 1)))⁻¹ := by positivity
    exact nonneg_of_mul_nonneg_left this hp
  have hpt : ∀ v : Pos d, ‖g (x, v) - f (x, v)‖ ≤ δ * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := fun v => by
    rw [Real.norm_eq_abs]
    refine (h (x, v)).trans (mul_le_mul_of_nonneg_left ?_ hδ)
    have hv : ‖v‖ ≤ ‖((x, v) : Phase d)‖ := norm_snd_le ((x, v) : Phase d)
    have e : (1 + ‖v‖) ^ (-((d : ℝ) + 1)) = ((1 + ‖v‖) ^ (d + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]; push_cast; ring_nf
    rw [e]
    have h1 : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
    have h2 : (1 + ‖v‖) ^ (d + 1) ≤ (1 + ‖((x, v) : Phase d)‖) ^ (2 * (d + 1)) :=
      calc (1 + ‖v‖) ^ (d + 1) ≤ (1 + ‖v‖) ^ (2 * (d + 1)) := pow_le_pow_right₀ h1 (by omega)
        _ ≤ (1 + ‖((x, v) : Phase d)‖) ^ (2 * (d + 1)) := pow_le_pow_left₀ (by positivity) (by linarith) _
    exact inv_anti₀ (by positivity) h2
  have hI := norm_integral_le_of_norm_le
    (KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight.const_mul δ) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_sub (hg x) (hf x), Real.norm_eq_abs] at hI
  simpa only [spatialDensity] using hI

/-- F6e-1b. The derivatives of the density vanish off the ball containing the support. -/
theorem iteratedFDeriv_density_eq_zero {g : Phase d → ℝ} {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) (m : ℕ)
    {x : Pos d} (hx : R < ‖x‖) : iteratedFDeriv ℝ m (spatialDensity g) x = 0 := by
  have hsupp : support (spatialDensity g) ⊆ Metric.closedBall 0 R := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hy'
    apply hy
    have h0 : (fun v => g (y, v)) = fun _ => 0 := funext fun v => by
      by_contra hne
      exact hy' ((norm_fst_le ((y, v) : Phase d)).trans (hR _ hne))
    simp only [spatialDensity, h0, integral_zero]
  have hts : tsupport (spatialDensity g) ⊆ Metric.closedBall 0 R :=
    closure_minimal hsupp Metric.isClosed_closedBall
  have hxn : x ∉ tsupport (spatialDensity g) := fun h => by
    have := hts h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  exact notMem_support.1 fun h => hxn (support_iteratedFDeriv_subset m h)

/-- F6e-1c. The low norm at one time, from closeness of the density derivative and the common support ball. -/
theorem wq_close_time {g f : Phase d → ℝ} {R ε Cf : ℝ} {m : ℕ} (hR0 : 0 ≤ R)
    (hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity g))
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity f))
    (hgR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) (hfR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R)
    (hCf : ∀ x, ‖iteratedFDeriv ℝ m (spatialDensity f) x‖ ≤ Cf * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))))
    (hε : ∀ x, ‖iteratedFDeriv ℝ m (fun y => spatialDensity g y - spatialDensity f y) x‖ ≤ ε) :
    wq ((d + 2 : ℕ) : ℝ) m (spatialDensity g) ≤
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity f) + (d : ℝ) ^ m * ((1 + R) ^ (((d + 2 : ℕ) : ℝ)) * ε) := by
  have hk : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  refine wq_le_add (C := Cf) (Nat.cast_nonneg _) hR0 (fun I x => (abs_apply_eb_le m _ I).trans (hCf x))
    (fun x => ?_) (fun x hx => ?_)
  · have h := hε x
    rwa [show (fun y => spatialDensity g y - spatialDensity f y) = spatialDensity g - spatialDensity f from rfl,
      iteratedFDeriv_sub_apply (hgs.contDiffAt.of_le hk) (hfs.contDiffAt.of_le hk)] at h
  · rw [iteratedFDeriv_density_eq_zero hgR m hx, iteratedFDeriv_density_eq_zero hfR m hx]

end KineticRiesz.Impl.LaneH.RemStab
