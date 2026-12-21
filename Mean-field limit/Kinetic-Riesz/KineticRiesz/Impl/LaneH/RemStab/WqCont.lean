module

public import KineticRiesz.Impl.LaneH.RemStab.WinStep

/-! # Lane H checked helper: rem:stability node RS5, fork step F6d (continuity in time of the low norms of a member)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b, condition R14b-3).
Source: rem:stability l.9858-9882 (exit time); design Workers/H/notes/RS5_F6_plan.txt.
Provenance: the set-up of the staged `WinStep.win_step` (`perturbed_member`, then `ext_setup`).
* `wq_cont_fwd`: for a perturbed solution on `[0, w]` (only `IsPerturbedRieszSol` and the external field data), the low norms
  `t ↦ wq (d+2) m ρ(F t)` are continuous on `[0, w]` (R14b-3: proved from `IsPerturbedRieszSol`, not assumed). The backward half
  is obtained by applying this to the time-reversed member (`WinRev.perturbed_reverse`).
No frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.L4Mol

variable {d : ℕ}

/-- F6d. Continuity of the low norms of a perturbed solution on `[0, w]`. -/
theorem wq_cont_fwd {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {w : ℝ} (hw0 : 0 ≤ w)
    {X : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ X f₀ 0 w F)
    (hXs : ∀ t ∈ Icc 0 w, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t))
    (hXc : ∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc 0 w ×ˢ univ))
    (hXb : ∀ j : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 w, ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ C) (m : ℕ) :
    ContinuousOn (fun r => wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F r))) (Icc 0 w) := by
  obtain ⟨hfes, hfed, hFJ, hXJ, hXb', Φ, Yi, hΦc, hΦ, hinv, hfe⟩ :=
    perturbed_member hs hw0 ⟨le_rfl, hw0⟩ hF hXs hXc hXb
  have hw0' : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw0⟩
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := hF.initial ▸ hF.smooth_space 0 hw0'
  have hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C := fun k L => by
    obtain ⟨C', hC'⟩ := hF.decay k L
    exact ⟨C', fun z => by have := hC' 0 hw0' z k le_rfl; rwa [hF.initial] at this⟩
  obtain ⟨-, -, -, -, -, hwq⟩ := ext_setup hs hw0 hg hgd hfes hfed hFJ hXJ hXb' hΦc hΦ hinv hfe
  exact (hwq m).1.congr fun r hr => by simp only [tclamp_of_mem hr]

end KineticRiesz.Impl.LaneH.RemStab
