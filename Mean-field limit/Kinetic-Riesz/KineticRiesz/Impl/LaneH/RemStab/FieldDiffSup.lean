module

public import KineticRiesz.Impl.LaneA.LocalUniqStep
public import KineticRiesz.Impl.LaneD.FieldQuant

/-! # Lane H checked helper: rem:stability node RS5, fork step F4b (sup bound of the field difference)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b.
* `le_sqrt_mul_weight`: a quantity bounded by `ε` and by `K w²` (`K ≥ 0`) is bounded by `√(ε K) w` (turns the unweighted smallness of
  `∇(ρ_g - ρ_f)` from `Interp.interp_eventually` plus the uniform decay into the weighted bound needed below);
* `spatialDensity_sub`, `rieszFieldSmooth_sub`: the density and the field of `g - f` (A's `field_sub` for the field);
* `field_diff_bound`: `‖F[g] x - F[f] x‖ ≤ KF B` when `‖∇(ρ_g - ρ_f)(y)‖ ≤ B ⟨y⟩^{-(d+2)}` (lane D's staged
  `FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le` at order `0`, applied to `g - f`); `KF` depends only on `s, d`.
Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- `a ≤ ε` and `a ≤ K w²` give `a ≤ √(ε K) w`. -/
theorem le_sqrt_mul_weight {a ε K w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (hK : 0 ≤ K) (h1 : a ≤ ε) (h2 : a ≤ K * w ^ 2) :
    a ≤ Real.sqrt (ε * K) * w := by
  have hsq : a ^ 2 ≤ (ε * K) * w ^ 2 := by
    have := mul_le_mul h1 h2 ha (ha.trans h1)
    nlinarith
  have hεK : 0 ≤ ε * K := mul_nonneg (ha.trans h1) hK
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt ((ε * K) * w ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (ε * K) * w := by rw [Real.sqrt_mul hεK, Real.sqrt_sq hw]

theorem spatialDensity_sub {g f : Phase d → ℝ} (hg : ∀ x, Integrable (fun v => g (x, v)))
    (hf : ∀ x, Integrable (fun v => f (x, v))) :
    spatialDensity (fun z => g z - f z) = fun x => spatialDensity g x - spatialDensity f x := by
  funext x
  simp only [spatialDensity]
  exact integral_sub (hg x) (hf x)

theorem rieszFieldSmooth_sub {s : ℝ} {g f : Phase d → ℝ} (hg : ∀ x, Integrable (fun v => g (x, v)))
    (hf : ∀ x, Integrable (fun v => f (x, v))) (hdg : Differentiable ℝ (spatialDensity g))
    (hdf : Differentiable ℝ (spatialDensity f))
    (hig : ∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity g) (p - y)))
    (hif : ∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity f) (p - y))) (x : Pos d) :
    rieszFieldSmooth s g x - rieszFieldSmooth s f x = rieszFieldSmooth s (fun z => g z - f z) x := by
  rw [field_sub hdg hdf (hig x) (hif x)]
  simp only [rieszFieldSmooth, spatialDensity_sub hg hf]

/-- F4b. Sup bound of the field difference by the weighted gradient of the density difference. -/
theorem field_diff_bound {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ KF : ℝ, 0 ≤ KF ∧ ∀ {g f : Phase d → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      (∀ x, Integrable (fun v => g (x, v))) → (∀ x, Integrable (fun v => f (x, v))) →
      Differentiable ℝ (spatialDensity g) → Differentiable ℝ (spatialDensity f) →
      (∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity g) (p - y))) →
      (∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity f) (p - y))) →
      ∀ B : ℝ, (∀ y, ‖fderiv ℝ (fun x => spatialDensity g x - spatialDensity f x) y‖ ≤
        B * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) →
      ∀ x, ‖rieszFieldSmooth s g x - rieszFieldSmooth s f x‖ ≤ KF * B := by
  obtain ⟨KF, hKF, h⟩ := KineticRiesz.Impl.LaneD.FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le (d := d) hs
  refine ⟨KF, hKF, fun {g f} hg hf hgd hfd hig' hif' hdg hdf hig hif B hB x => ?_⟩
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => g z - f z) := hg.sub hf
  have hφd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fun z => g z - f z) z‖ ≤ C :=
    fun k L => by
      obtain ⟨C1, hC1⟩ := hgd k L
      obtain ⟨C2, hC2⟩ := hfd k L
      refine ⟨C1 + C2, fun z => ?_⟩
      have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      rw [show (fun z => g z - f z) = g - f from rfl,
        iteratedFDeriv_sub_apply (hg.contDiffAt.of_le hk) (hf.contDiffAt.of_le hk)]
      calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k f z‖
          ≤ ‖z‖ ^ L * (‖iteratedFDeriv ℝ k g z‖ + ‖iteratedFDeriv ℝ k f z‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ C1 + C2 := by rw [mul_add]; exact add_le_add (hC1 z) (hC2 z)
  have h0 := h _ hφ hφd 0 B (fun y => by
    rw [norm_iteratedFDeriv_one, spatialDensity_sub hig' hif']
    exact hB y) x
  rw [norm_iteratedFDeriv_zero] at h0
  rw [rieszFieldSmooth_sub hig' hif' hdg hdf hig hif x]
  exact h0

end KineticRiesz.Impl.LaneH.RemStab
