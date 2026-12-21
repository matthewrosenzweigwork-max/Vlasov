module
public import KineticRiesz.Pro.MainCTailKernel
public import Mathlib.Algebra.BigOperators.Intervals

/-! Finite dyadic telescoping of the exact projected log-density kernel.
The tail retains the given value K(0), so even diagonal configurations are covered. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow KineticRiesz.Impl.LaneC.ShiftsAux

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {T : ℝ}

theorem near_integrable (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (r : ℝ) (x : Pos d) :
    Integrable (fun y : Phase d => f t y • near K χ r (x-y.1)) := by
  let g := fun y : Phase d => χ (r⁻¹ • (x - y.1))
  have hc : Continuous g := hχ.1.continuous.comp (by fun_prop)
  have hI := hsol.force_integrable t ht x
  have he : (fun y : Phase d => f t y • near K χ r (x-y.1)) =
      fun y : Phase d => g y • (f t y • K (x-y.1)) := by
    funext y; exact smul_comm _ _ _
  rw [he]
  refine hI.mono (hc.aestronglyMeasurable.smul hI.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  have h : g y ∈ Icc (0 : ℝ) 1 := radialCutoff_mem_Icc hχ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

theorem ustat_fluct_sub {A B : Pos d → Pos d} {g : Phase d → ℝ}
    (hA : ∀ x, Integrable (fun y : Phase d => g y • A (x-y.1)))
    (hB : ∀ x, Integrable (fun y : Phase d => g y • B (x-y.1))) (Z : Config d N) :
    ustat (fluct (A-B) g) Z = ustat (fluct A g) Z - ustat (fluct B g) Z := by
  have hF (x : Pos d) : vlasovForce (A-B) g x = vlasovForce A g x - vlasovForce B g x := by
    unfold vlasovForce
    simp only [Pi.sub_apply, smul_sub]
    exact integral_sub (hA x) (hB x)
  have hk (z y : Phase d) : fluct (A-B) g z y = fluct A g z y - fluct B g z y := by
    rw [fluct, fluct, fluct, Pi.sub_apply, hF, ← sub_div, ← map_sub]
    congr 2
    ext1
    · simp
    · simp only [Prod.snd_sub]
      abel
  simp only [ustat, hk, Finset.sum_sub_distrib, mul_sub]

theorem near_step (K : Pos d → Pos d) (χ : Pos d → ℝ) (m : ℕ) :
    Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) = near K χ ((2 : ℝ) ^ (-(m : ℝ))) -
      near K χ ((2 : ℝ) ^ (-((m+1 : ℕ) : ℝ))) := by
  funext y
  rw [Kr, Pi.sub_apply, near, near]
  split_ifs with hy
  · subst y; simp
  rw [two_div_dyadic, sub_smul]

theorem dyadic_identity (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {i k : ℕ} (hi : i ≤ k) (Z : Config d N) :
    ustat (fluct K (f t)) Z =
      ustat (fluct (Kfar K χ ((2 : ℝ) ^ (-(i : ℝ)))) (f t)) Z +
      (∑ j ∈ Finset.Ico i k, ustat (fluct (Kr K χ ((2 : ℝ) ^ (-(j : ℝ)))) (f t)) Z) +
      ustat (fluct (near K χ ((2 : ℝ) ^ (-(k : ℝ)))) (f t)) Z := by
  induction k, hi using Nat.le_induction with
  | base =>
    have he : Kfar K χ ((2 : ℝ) ^ (-(i : ℝ))) = K - near K χ ((2 : ℝ) ^ (-(i : ℝ))) := by
      funext y
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (near_add_far K hχ _ y))
    rw [he, ustat_fluct_sub (hsol.force_integrable t ht) (near_integrable hsol hχ ht _)]
    simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, near_step K χ k,
      ustat_fluct_sub (near_integrable hsol hχ ht _) (near_integrable hsol hχ ht _)]
    linarith

#print axioms dyadic_identity
end KineticRiesz.Pro.MainC
