module

public import KineticRiesz.LaneG.FailureFcirc
public import KineticRiesz.LaneG.FailureDataAdm
public import KineticRiesz.LaneG.FCircInvariance
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity

/-!
# th:failure, F20-main (CondB-0): `f° = failF δ s` for admissible pair data (`d ≥ 2`)

F5d proved the `f₀` conjuncts for the concrete `pairBundle`. The assembly
`th_failure_pairs_of_subchains` is stated for every `δ` with `IsFailData d s δ`, so here the same
facts are proved from `IsFailData` alone:
* `isCcProbDensity_failF`: `failF δ s` is a `C_c^∞` probability density;
* `failF_invariant`: invariance under linear isometries fixing `e_d` (C10).

The radial profiles of `δ` are only constrained on `[0, ∞)`; they enter `fcircDens` only through
`r ‖·‖`, so we pass to `r |·|` (`fcircDens_abs`) to meet the hypotheses of F5d's generic lemmas.
Proof-internal helpers; unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

theorem fcircDens_abs (rC rP : ℝ → ℝ) (h : Pos d → ℝ) :
    fcircDens (fun r => rC |r|) (fun r => rP |r|) h = fcircDens rC rP h := by
  funext z
  simp only [fcircDens, abs_norm]

theorem radial_nonneg {r : ℝ → ℝ} {ρ : ℝ} (hpos : ∀ x : Pos d, ‖x‖ < ρ → 0 < r ‖x‖)
    (hzero : ∀ x : Pos d, ρ ≤ ‖x‖ → r ‖x‖ = 0) (x : Pos d) : 0 ≤ r ‖x‖ := by
  rcases lt_or_ge ‖x‖ ρ with h | h
  · exact (hpos x h).le
  · exact (hzero x h).ge

theorem abs_eq_norm_smul_single (hd : 1 ≤ d) (t : ℝ) :
    |t| = ‖t • (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Pos d)‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  simp

theorem continuous_abs_profile {r : ℝ → ℝ} (hd : 1 ≤ d)
    (hr : Continuous fun x : Pos d => r ‖x‖) : Continuous fun t : ℝ => r |t| := by
  have e : (fun t : ℝ => r |t|) = (fun x : Pos d => r ‖x‖) ∘
      (fun t : ℝ => t • (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Pos d)) := by
    funext t
    simp only [Function.comp]
    rw [abs_eq_norm_smul_single hd t]
  rw [e]
  exact hr.comp (continuous_id.smul continuous_const)

theorem abs_profile_nonneg {r : ℝ → ℝ} {ρ : ℝ} (hd : 1 ≤ d)
    (hpos : ∀ x : Pos d, ‖x‖ < ρ → 0 < r ‖x‖) (hzero : ∀ x : Pos d, ρ ≤ ‖x‖ → r ‖x‖ = 0)
    (t : ℝ) : 0 ≤ r |t| := by
  rw [abs_eq_norm_smul_single hd t]
  exact radial_nonneg hpos hzero _

theorem hasCompactSupport_abs_profile {r : ℝ → ℝ} {ρ : ℝ} (hd : 1 ≤ d)
    (hzero : ∀ x : Pos d, ρ ≤ ‖x‖ → r ‖x‖ = 0) : HasCompactSupport fun t : ℝ => r |t| := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) ρ) fun t ht => ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
  show r |t| = 0
  rw [abs_eq_norm_smul_single hd t] at ht ⊢
  exact hzero _ ht.le

theorem hasCompactSupport_radial {r : ℝ → ℝ} {ρ : ℝ}
    (hzero : ∀ x : Pos d, ρ ≤ ‖x‖ → r ‖x‖ = 0) : HasCompactSupport fun x : Pos d => r ‖x‖ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) ρ) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hzero x hx.le

section Generic

variable {rC rP π : ℝ → ℝ} {g : Pos d → ℝ} {ρC ρP : ℝ}

theorem contDiff_abs_radial (hrCs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => rC ‖x‖) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => (fun r => rC |r|) ‖x‖ := by
  simpa only [abs_norm] using hrCs

theorem hasCompactSupport_abs_radial (hrC0 : ∀ x : Pos d, ρC ≤ ‖x‖ → rC ‖x‖ = 0) :
    HasCompactSupport fun x : Pos d => (fun r => rC |r|) ‖x‖ := by
  simpa only [abs_norm] using hasCompactSupport_radial hrC0

theorem integral_abs_radial (hrC1 : ∫ x : Pos d, rC ‖x‖ = 1) :
    ∫ x : Pos d, (fun r => rC |r|) ‖x‖ = 1 := by
  simpa only [abs_norm] using hrC1

theorem contDiff_fcircDens_of_abs
    (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fcircDens (fun r => rC |r|) (fun r => rP |r|) (pairVelDens π g))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fcircDens rC rP (pairVelDens π g)) := by
  rw [fcircDens_abs] at h; exact h

theorem lintegral_fcircDens_abs (hd1 : 1 ≤ d)
    (hrCs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => rC ‖x‖)
    (hrPs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => rP ‖x‖)
    (hrCpos : ∀ x : Pos d, ‖x‖ < ρC → 0 < rC ‖x‖) (hrC0 : ∀ x : Pos d, ρC ≤ ‖x‖ → rC ‖x‖ = 0)
    (hrPpos : ∀ x : Pos d, ‖x‖ < ρP → 0 < rP ‖x‖) (hrP0 : ∀ x : Pos d, ρP ≤ ‖x‖ → rP ‖x‖ = 0)
    (hrC1 : ∫ x : Pos d, rC ‖x‖ = 1) (hrP1 : ∫ x : Pos d, rP ‖x‖ = 1)
    (hπc : Continuous π) (hπcs : HasCompactSupport π) (hπ0 : ∀ r, 0 ≤ π r)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hπ1 : ∫ r, π r = 1)
    (hgc : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    ∫⁻ z, ENNReal.ofReal (fcircDens rC rP (pairVelDens π g) z) = 1 := by
  have h1 : ∫⁻ z, ENNReal.ofReal
      (fcircDens (fun r => rC |r|) (fun r => rP |r|) (pairVelDens π g) z) = 1 :=
    lintegral_fcircDens hd1 (continuous_abs_profile hd1 hrCs.continuous)
      (continuous_abs_profile hd1 hrPs.continuous) (hasCompactSupport_abs_profile hd1 hrP0)
      (hasCompactSupport_abs_radial hrC0) (hasCompactSupport_abs_radial hrP0)
      (abs_profile_nonneg hd1 hrCpos hrC0) (abs_profile_nonneg hd1 hrPpos hrP0)
      (integral_abs_radial hrC1) (integral_abs_radial hrP1) hπc hπcs hπ0 hπpos hπ1 hgc hg0 hg1
  rw [fcircDens_abs] at h1; exact h1

theorem fcircDens_nonneg_radial (hd1 : 1 ≤ d)
    (hrCpos : ∀ x : Pos d, ‖x‖ < ρC → 0 < rC ‖x‖) (hrC0 : ∀ x : Pos d, ρC ≤ ‖x‖ → rC ‖x‖ = 0)
    (hrPpos : ∀ x : Pos d, ‖x‖ < ρP → 0 < rP ‖x‖) (hrP0 : ∀ x : Pos d, ρP ≤ ‖x‖ → rP ‖x‖ = 0)
    (hπ0 : ∀ r, 0 ≤ π r) (hg0 : ∀ x, 0 ≤ g x) (z : Phase d) :
    0 ≤ fcircDens rC rP (pairVelDens π g) z := by
  have h := fcircDens_nonneg (abs_profile_nonneg hd1 hrCpos hrC0)
    (abs_profile_nonneg hd1 hrPpos hrP0) hπ0 hg0 z
  rwa [fcircDens_abs] at h

theorem isCcProbDensity_of_lintegral {f : Phase d → ℝ}
    (hcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hcs : HasCompactSupport f)
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∫⁻ z, ENNReal.ofReal (f z) = 1) : IsCcProbDensity f := by
  refine ⟨hcont, hcs, h0, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    hcont.continuous.aestronglyMeasurable]
  exact (congrArg ENNReal.toReal h1).trans ENNReal.toReal_one

/-- Generic: `fcircDens rC rP (pairVelDens π g)` is a `C_c^∞` probability density when the radial
profiles are smooth, positive on their open balls, zero outside, of mass one, and `π, g` are as in
`IsFailData`. -/
theorem isCcProbDensity_fcircDens (hd1 : 1 ≤ d)
    (hrCs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => rC ‖x‖)
    (hrPs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => rP ‖x‖)
    (hrCpos : ∀ x : Pos d, ‖x‖ < ρC → 0 < rC ‖x‖) (hrC0 : ∀ x : Pos d, ρC ≤ ‖x‖ → rC ‖x‖ = 0)
    (hrPpos : ∀ x : Pos d, ‖x‖ < ρP → 0 < rP ‖x‖) (hrP0 : ∀ x : Pos d, ρP ≤ ‖x‖ → rP ‖x‖ = 0)
    (hrC1 : ∫ x : Pos d, rC ‖x‖ = 1) (hrP1 : ∫ x : Pos d, rP ‖x‖ = 1)
    (hπc : Continuous π) (hπcs : HasCompactSupport π) (hπ0 : ∀ r, 0 ≤ π r)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hπ1 : ∫ r, π r = 1)
    (hgc : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    IsCcProbDensity (fcircDens rC rP (pairVelDens π g)) :=
  isCcProbDensity_of_lintegral
    (contDiff_fcircDens_of_abs (contDiff_fcircDens hd1 (contDiff_abs_radial hrCs)
      (contDiff_abs_radial hrPs) (hasCompactSupport_abs_radial hrP0) hπc hπcs hπ0 hgc hg0))
    (hasCompactSupport_fcircDens (hasCompactSupport_radial hrC0) (hasCompactSupport_radial hrP0) hπcs)
    (fcircDens_nonneg_radial hd1 hrCpos hrC0 hrPpos hrP0 hπ0 hg0) (lintegral_fcircDens_abs hd1 hrCs hrPs hrCpos hrC0 hrPpos
      hrP0 hrC1 hrP1 hπc hπcs hπ0 hπpos hπ1 hgc hg0 hg1)

end Generic

/-- `failF δ s` is a `C_c^∞` probability density for admissible pair data. -/
theorem isCcProbDensity_failF (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    IsCcProbDensity (failF δ s) := by
  obtain ⟨-, -, hrCs, hrPs, hrCpos, hrC0, hrPpos, hrP0, hrC1, hrP1, hpair, -⟩ := hδ
  obtain ⟨hπd, hπ0, hπ1, hπcs, hπsupp, -, -, -, -, ε, hcap⟩ := hpair hd
  rw [failF_of_two_le δ s hd]
  exact isCcProbDensity_fcircDens (by omega) hrCs hrPs hrCpos hrC0 hrPpos hrP0 hrC1 hrP1
    hπd.continuous hπcs hπ0
    (fun r hr => hπsupp (subset_tsupport _ (Function.mem_support.2 hr))) hπ1
    hcap.2.2.2.1.continuous hcap.2.2.2.2.1 hcap.2.2.2.2.2.2.1

/-- C10 for `failF δ s`: invariance under linear isometries fixing `e_d`. -/
theorem failF_invariant (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ)
    (A : Pos d ≃ₗᵢ[ℝ] Pos d)
    (hA : A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
      EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) (x v : Pos d) :
    failF δ s (A x, A v) = failF δ s (x, v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, ε, hcap⟩ := hpair hd
  rw [failF_of_two_le δ s hd]
  exact fcirc_invariant_src hd hcap δ.rC δ.rP δ.π A hA (x, v)

end KineticRiesz.Impl.LaneG.Failure
