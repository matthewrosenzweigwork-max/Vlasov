module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# th:class TC-17a layer 1 (author A): Cauchy estimates for iterated derivatives in several complex variables

This is the step "Cauchy's inequalities on the polydisc in `u,v`" of eq:strip (l.4670-4675). If `f` is smooth over `ℂ` near a
closed ball of radius `ρ` and is bounded by `M` there, then `‖D^n f(ζ)‖ ≤ M (n/ρ)^n`. The proof is an induction with nested
balls of radii `ρ n/(n+1)`. Each step is the one-variable Cauchy estimate `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
along `t ↦ ζ + t w`. The factor `n^n ≤ e^n n!` is absorbed into `C^{j₀+1} j₀!` by the consumer.
Mathlib-only.
-/

set_option autoImplicit false

public section

open Metric Set

namespace KineticRiesz.Impl.LaneA.ThClassStrip

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- One step: a first-derivative Cauchy bound for `g` at `ζ`, from a bound on `g` over the sphere of radius `r`
around `ζ` (all directions). -/
theorem norm_fderiv_le_of_sphere {g : E → F} {ζ : E} {r K : ℝ} (hr : 0 < r)
    (hg : ∀ ξ ∈ closedBall ζ r, DifferentiableAt ℂ g ξ) (hK : ∀ ξ ∈ closedBall ζ r, ‖g ξ‖ ≤ K) :
    ‖fderiv ℂ g ζ‖ ≤ K / r := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK ζ (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  set R : ℝ := r / ‖w‖ with hR
  have hR0 : 0 < R := div_pos hr hw'
  set h : ℂ → F := fun t => g (ζ + t • w) with hh
  have hmem : ∀ t : ℂ, ‖t‖ ≤ R → ζ + t • w ∈ closedBall ζ r := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖w‖ ≤ R * ‖w‖ := by gcongr
      _ = r := by rw [hR]; field_simp
  have hdiff : ∀ t : ℂ, ‖t‖ ≤ R → HasDerivAt h (fderiv ℂ g (ζ + t • w) w) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℂ => ζ + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add ζ
    exact (hg _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1
  have hdc : DiffContOnCl ℂ h (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hR0.ne']
    intro t ht
    have : ‖t‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using ht
    exact (hdiff t this).differentiableAt.differentiableWithinAt
  have hC : ∀ t ∈ sphere (0 : ℂ) R, ‖h t‖ ≤ K := by
    intro t ht
    have : ‖t‖ = R := by simpa using ht
    exact hK _ (hmem t this.le)
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc hC
  have hd0 : deriv h 0 = fderiv ℂ g ζ w := by
    have := (hdiff 0 (by simp [hR0.le])).deriv
    simpa using this
  rw [hd0] at key
  calc ‖fderiv ℂ g ζ w‖ ≤ K / R := key
    _ = K / r * ‖w‖ := by rw [hR]; field_simp

/-- Cauchy estimate for `iteratedFDeriv` in several complex variables: if `f` is `C^∞` over `ℂ` at every point of
`closedBall ζ ρ` and `‖f‖ ≤ M` there, then `‖D^n f(ζ)‖ ≤ M (n/ρ)^n`. -/
theorem norm_iteratedFDeriv_le_of_closedBall {f : E → F} {M : ℝ} :
    ∀ (n : ℕ) (ζ : E) (ρ : ℝ), 0 < ρ →
      (∀ ξ ∈ closedBall ζ ρ, ContDiffAt ℂ (⊤ : ℕ∞) f ξ) → (∀ ξ ∈ closedBall ζ ρ, ‖f ξ‖ ≤ M) →
      ‖iteratedFDeriv ℂ n f ζ‖ ≤ M * ((n : ℝ) / ρ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro ζ ρ hρ _ hM
    simpa [norm_iteratedFDeriv_zero] using hM ζ (mem_closedBall_self hρ.le)
  | succ n ih =>
    intro ζ ρ hρ hf hM
    rw [← norm_fderiv_iteratedFDeriv]
    set r : ℝ := ρ / (n + 1) with hr
    have hr0 : 0 < r := by positivity
    have hsub : ∀ ξ ∈ closedBall ζ r, closedBall ξ (ρ - r) ⊆ closedBall ζ ρ := by
      intro ξ hξ
      exact closedBall_subset_closedBall' (by rw [mem_closedBall] at hξ; linarith)
    have hrρ : r ≤ ρ := by
      rw [hr, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hball : closedBall ζ r ⊆ closedBall ζ ρ := closedBall_subset_closedBall hrρ
    have hdiff : ∀ ξ ∈ closedBall ζ r, DifferentiableAt ℂ (iteratedFDeriv ℂ n f) ξ := by
      intro ξ hξ
      exact (hf ξ (hball hξ)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top n)
    have hbound : ∀ ξ ∈ closedBall ζ r, ‖iteratedFDeriv ℂ n f ξ‖ ≤ M * (((n : ℝ) + 1) / ρ) ^ n := by
      intro ξ hξ
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [norm_iteratedFDeriv_zero] using hM ξ (hball hξ)
      have hρr : 0 < ρ - r := by
        have : r < ρ := by
          rw [hr, div_lt_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        linarith
      have h1 := ih ξ (ρ - r) hρr (fun η hη => hf η (hsub ξ hξ hη)) (fun η hη => hM η (hsub ξ hξ hη))
      have h2 : (n : ℝ) / (ρ - r) = ((n : ℝ) + 1) / ρ := by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have hρne : ρ ≠ 0 := hρ.ne'
        have hrn : r * ((n : ℝ) + 1) = ρ := by rw [hr]; field_simp
        rw [div_eq_div_iff hρr.ne' hρne]; linear_combination hrn
      rwa [h2] at h1
    have := norm_fderiv_le_of_sphere hr0 hdiff hbound
    have hρne : ρ ≠ 0 := hρ.ne'
    calc ‖fderiv ℂ (iteratedFDeriv ℂ n f) ζ‖ ≤ M * (((n : ℝ) + 1) / ρ) ^ n / r := this
      _ = M * (((n + 1 : ℕ) : ℝ) / ρ) ^ (n + 1) := by
        rw [hr]; push_cast; field_simp
        rw [pow_succ]; field_simp

end KineticRiesz.Impl.LaneA.ThClassStrip
