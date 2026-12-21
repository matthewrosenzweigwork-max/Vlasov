module

public import KineticRiesz.Impl.LaneA.LocalSupport

/-! # Lane H checked helper: rem:stability node RS5, fork step F6b (uniform support radius along a bounded flow)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9881-9882 ("This excludes exit by either the norms or the support"); design Workers/H/notes/RS5_F6_plan.txt.
Provenance: the estimate in lane A's `LocalSupport.lemLocal_support` (velocity bound, then position bound), stated for any flow `Y`
of a kinetic field `(v, Fl)` with `‖Fl‖ ≤ BF` and a function `g` constant along the curves of `Y` (as `member_pkg` provides for the
perturbed members, with `BF` uniform over the members).
* `flow_support`: `g t z ≠ 0 → ‖z‖ ≤ R0 + (R0 + BF T + BF) T` for `t ∈ [a', b'] ∋ 0`, `|t| ≤ T`, when `g 0 = f₀` vanishes off the
  ball of radius `R0`.
Pure analysis; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory
open KineticRiesz KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

/-- F6b. Uniform support radius along a flow with a bounded force. -/
theorem flow_support {BF T R0 a' b' : ℝ} {Fl : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d}
    {g : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ}
    (hFc : Continuous (fun p : ℝ × Pos d => Fl p.1 p.2)) (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hB : ∀ σ x, ‖Fl σ x‖ ≤ BF)
    (hgY : ∀ w, ∀ u ∈ Icc a' b', ∀ u' ∈ Icc a' b', g u (Y u w) = g u' (Y u' w))
    (h0 : (0 : ℝ) ∈ Icc a' b') (hg0 : g 0 = f₀) (hR0 : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R0)
    (hT : ∀ t ∈ Icc a' b', |t| ≤ T) :
    ∀ t ∈ Icc a' b', ∀ z, g t z ≠ 0 → ‖z‖ ≤ R0 + (R0 + BF * T + BF) * T := by
  intro t ht z hz
  have hB0 : 0 ≤ BF := (norm_nonneg _).trans (hB 0 0)
  have htT : |t| ≤ T := hT t ht
  have hT0 : 0 ≤ T := (abs_nonneg t).trans htT
  set H : ℝ → Phase d → Phase d := fun u p => (p.2, Fl u p.1) with hHdef
  have hcurv : ∀ w, Continuous (fun u => H u (Y u w)) := fun w => by
    have hcY : Continuous (fun u => Y u w) := hYc.comp (continuous_id.prodMk continuous_const)
    exact (continuous_snd.comp hcY).prodMk (hFc.comp (continuous_id.prodMk (continuous_fst.comp hcY)))
  have hint : ∀ w s', IntervalIntegrable (fun u => H u (Y u w)) volume 0 s' := fun w s' =>
    (hcurv w).intervalIntegrable 0 s'
  have hv : ∀ w u, (Y u w).2 = w.2 + ∫ r in (0 : ℝ)..u, Fl r (Y r w).1 := fun w u => by
    have h := congrArg (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (hYeq u w)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint w u)] at h
    simpa [H] using h
  have hvb : ∀ w u, ‖(Y u w).2‖ ≤ ‖w‖ + BF * |u| := fun w u => by
    rw [hv w u]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := BF)
      (f := fun r => Fl r (Y r w).1) (fun r _ => hB _ _)
    rw [sub_zero] at h1
    exact (norm_add_le _ _).trans (add_le_add (norm_snd_le w) h1)
  set w := Yi t z
  have hzw : Y t w = z := hinv t z
  have hY0 : Y 0 w = w := by rw [hYeq 0 w, intervalIntegral.integral_same, add_zero]
  have hval : g t z = f₀ w := by rw [← hzw, hgY w t ht 0 h0, hY0, hg0]
  have hw : ‖w‖ ≤ R0 := hR0 w (by rw [← hval]; exact hz)
  have hR00 : 0 ≤ R0 := (norm_nonneg _).trans hw
  have hpos : ‖z - w‖ ≤ (R0 + BF * T + BF) * |t| := by
    rw [← hzw, hYeq t w, add_sub_cancel_left]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := R0 + BF * T + BF) (f := fun u => H u (Y u w)) (fun u hu => by
        have hu' : |u| ≤ T := (KineticRiesz.LaneA.LocalUniq.abs_le_of_mem_uIoc' hu).trans htT
        refine norm_prod_le_iff.2 ⟨?_, ?_⟩
        · show ‖(Y u w).2‖ ≤ _
          have h1 := hvb w u
          have h2 : BF * |u| ≤ BF * T := mul_le_mul_of_nonneg_left hu' hB0
          linarith
        · show ‖Fl u (Y u w).1‖ ≤ _
          have h3 : 0 ≤ BF * T := mul_nonneg hB0 hT0
          linarith [hB u (Y u w).1])
    rwa [sub_zero] at this
  have hV : 0 ≤ R0 + BF * T + BF := by have := mul_nonneg hB0 hT0; linarith
  calc ‖z‖ = ‖w + (z - w)‖ := by congr 1; abel
    _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ R0 + (R0 + BF * T + BF) * T := add_le_add hw (hpos.trans (mul_le_mul_of_nonneg_left htT hV))

end KineticRiesz.Impl.LaneH.RemStab
