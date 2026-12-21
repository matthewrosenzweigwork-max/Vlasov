module

public import KineticRiesz.Impl.LaneH.RemStab.FieldDiffN
public import KineticRiesz.Impl.LaneH.RemStab.FamBounds
public import KineticRiesz.Impl.LaneH.RemStab.Interp

/-! # Lane H checked helper: rem:stability node RS5, fork step F5d-2a (field difference from a density bound)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b (design: Workers/H/notes/RS5_F5d_plan.txt).
* `weight_all`: Schwartz-type decay uniform on `[a, b]` (the `decay` field of the solution classes) gives weighted bounds of
  every order in the RS4 `stab_bounds` form (used for the reference solution `f`);
* `field_diff_of_density`: for phase functions with weighted bounds `A` and `Af`, a sup bound `ε0` of the density difference gives
  `‖F[g] - F[f]‖ ≤ KF (2 ε0 / η + M2 η)^θ K1^{1-θ}`, `θ = 1/(2(d+2))`, for every `η > 0` (Landau interpolation, `Interp`, then
  `field_diff_small`, F5e). The constants `KF, M2, K1` depend only on `(s, d, A, Af)`. All premises of `field_diff_small`
  (Differentiable densities, gradient bounds) are discharged here from smoothness, decay and the weighted bounds (R14b-6).
Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory
open KineticRiesz
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-- Decay uniform on `[a, b]` gives weighted bounds of every order (RS4 `stab_bounds` form). -/
theorem weight_all {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C) :
    ∃ Af : ℕ → ℝ, ∀ t ∈ Icc a b, ∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i (f t) z‖ ≤
      Af i * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
  have key : ∀ i : ℕ, ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ z, ‖iteratedFDeriv ℝ i (f t) z‖ ≤
      K * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
    intro i
    obtain ⟨C0, hC0⟩ := hdec i 0
    obtain ⟨CN, hCN⟩ := hdec i (2 * d + 3)
    refine ⟨2 ^ (2 * d + 3) * (|C0| + |CN|), fun t ht z => ?_⟩
    have h0 := hC0 t ht z i le_rfl
    have h1 := hCN t ht z i le_rfl
    rw [pow_zero, one_mul] at h0
    have hp : 0 < (1 + ‖z‖) ^ (2 * d + 3) := by positivity
    have e : (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) = ((1 + ‖z‖) ^ (2 * d + 3))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
      congr 2
      push_cast; ring
    rw [e, ← div_eq_mul_inv, le_div_iff₀ hp]
    have hD := norm_nonneg (iteratedFDeriv ℝ i (f t) z)
    calc ‖iteratedFDeriv ℝ i (f t) z‖ * (1 + ‖z‖) ^ (2 * d + 3)
        ≤ ‖iteratedFDeriv ℝ i (f t) z‖ * (2 ^ (2 * d + 3) * (1 + ‖z‖ ^ (2 * d + 3))) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le (2 * d + 3) (norm_nonneg z)) hD
      _ = 2 ^ (2 * d + 3) * (‖iteratedFDeriv ℝ i (f t) z‖ +
            ‖z‖ ^ (2 * d + 3) * ‖iteratedFDeriv ℝ i (f t) z‖) := by ring
      _ ≤ 2 ^ (2 * d + 3) * (|C0| + |CN|) := by
          gcongr
          · exact h0.trans (le_abs_self _)
          · exact h1.trans (le_abs_self _)
  choose Af hAf using key
  exact ⟨Af, fun t ht i z => hAf i t ht z⟩

/-- The density of a Schwartz-type phase function is differentiable. -/
theorem differentiable_density {g : Phase d → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity g) :=
  ((decayAll_spatialDensity (ι := Unit) (fun _ => hg)
    (fun k L => by obtain ⟨C, hC⟩ := hgd k L; exact ⟨C, fun _ z => hC z⟩) 0).single ()).1

/-- The weight `⟨y⟩^{-(d+2)}` is at most `1`. -/
theorem dweight_le_one (y : Pos d) : (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ))) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by
    have : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)

/-- The `k`-th derivative of a difference of densities, bounded by the two uniform class constants. -/
theorem density_sub_deriv_le {g f : Phase d → ℝ} (hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity g))
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity f)) {k : ℕ} {C1 C2 : ℝ}
    (h1 : ∀ x, ‖iteratedFDeriv ℝ k (spatialDensity g) x‖ ≤ C1 * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))))
    (h2 : ∀ x, ‖iteratedFDeriv ℝ k (spatialDensity f) x‖ ≤ C2 * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))))
    (y : Pos d) :
    ‖iteratedFDeriv ℝ k (fun x => spatialDensity g x - spatialDensity f x) y‖ ≤
      (|C1| + |C2|) * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [show (fun x => spatialDensity g x - spatialDensity f x) = spatialDensity g - spatialDensity f from rfl,
    iteratedFDeriv_sub_apply (hgs.contDiffAt.of_le hk) (hfs.contDiffAt.of_le hk)]
  have hw : 0 ≤ (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by positivity
  have a1 := (h1 y).trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hw)
  have a2 := (h2 y).trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hw)
  calc ‖iteratedFDeriv ℝ k (spatialDensity g) y - iteratedFDeriv ℝ k (spatialDensity f) y‖
      ≤ ‖iteratedFDeriv ℝ k (spatialDensity g) y‖ + ‖iteratedFDeriv ℝ k (spatialDensity f) y‖ := norm_sub_le _ _
    _ ≤ (|C1| + |C2|) * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by linarith

/-- F5d-2a. The field difference from a sup bound of the density difference, with constants uniform over the classes
`A` (member) and `Af` (reference). -/
theorem field_diff_of_density {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (A Af : ℕ → ℝ) :
    ∃ KF M2 K1 : ℝ, 0 ≤ M2 ∧ 0 ≤ K1 ∧ ∀ {g f : Phase d → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      (∀ x, Integrable (fun v => g (x, v))) → (∀ x, Integrable (fun v => f (x, v))) →
      (∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity g) (p - y))) →
      (∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity f) (p - y))) →
      (∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ A i * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ Af i * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      ∀ ε0 η : ℝ, 0 < η → (∀ y, |spatialDensity g y - spatialDensity f y| ≤ ε0) →
      ∀ x, ‖rieszFieldSmooth s g x - rieszFieldSmooth s f x‖ ≤
        KF * ((2 * ε0 / η + M2 * η) ^ (1 / (2 * ((d : ℝ) + 2))) * K1 ^ (1 - 1 / (2 * ((d : ℝ) + 2)))) := by
  obtain ⟨KF, -, hKF⟩ := field_diff_small (d := d) hs
  obtain ⟨Cg1, hCg1⟩ := density_deriv_unif (d := d) A 1
  obtain ⟨Cf1, hCf1⟩ := density_deriv_unif (d := d) Af 1
  obtain ⟨Cg2, hCg2⟩ := density_deriv_unif (d := d) A 2
  obtain ⟨Cf2, hCf2⟩ := density_deriv_unif (d := d) Af 2
  refine ⟨KF, |Cg2| + |Cf2|, |Cg1| + |Cf1|, by positivity, by positivity,
    fun {g f} hg hf hgd hfd hig hif hFg hFf hAg hAf ε0 η hη hε x => ?_⟩
  have hgs := differentiable_density hg hgd
  have hfs := differentiable_density hf hfd
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => spatialDensity g y - spatialDensity f y) := hgs.sub hfs
  have hd2 : ∀ y, ‖iteratedFDeriv ℝ 2 (fun y => spatialDensity g y - spatialDensity f y) y‖ ≤ |Cg2| + |Cf2| :=
    fun y => (density_sub_deriv_le hgs hfs (hCg2 g hg hAg) (hCf2 f hf hAf) y).trans
      (mul_le_of_le_one_right (by positivity) (dweight_le_one y))
  have hd0 : ∀ y, ‖iteratedFDeriv ℝ 0 (fun y => spatialDensity g y - spatialDensity f y) y‖ ≤ ε0 :=
    fun y => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hε y
  have hgrad : ∀ y, ‖fderiv ℝ (fun x => spatialDensity g x - spatialDensity f x) y‖ ≤ 2 * ε0 / η + (|Cg2| + |Cf2|) * η :=
    fun y => by
      rw [← norm_iteratedFDeriv_one]
      exact norm_iteratedFDeriv_succ_le_interp hρ 0 hη (by positivity) hd0 hd2 y
  have hgradw : ∀ y, ‖fderiv ℝ (fun x => spatialDensity g x - spatialDensity f x) y‖ ≤
      (|Cg1| + |Cf1|) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := fun y => by
    rw [← norm_iteratedFDeriv_one]
    have h := density_sub_deriv_le hgs hfs (hCg1 g hg hAg) (hCf1 f hf hAf) y
    have e : (((d + 2 : ℕ) : ℝ)) = (d : ℝ) + 2 := by push_cast; ring
    rw [e] at h
    exact h
  exact hKF hg hf hgd hfd hig hif (hgs.differentiable (by simp)) (hfs.differentiable (by simp)) hFg hFf
    _ _ (by positivity) hgrad hgradw x

end KineticRiesz.Impl.LaneH.RemStab
