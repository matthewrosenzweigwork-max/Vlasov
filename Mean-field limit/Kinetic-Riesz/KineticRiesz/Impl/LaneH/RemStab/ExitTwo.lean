module

public import KineticRiesz.Impl.LaneH.RemStab.ExitFwd

/-! # Lane H checked helper: rem:stability node RS5, fork step F6f (the exit argument, both time directions)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14a/R14b, conditions R14a-1, R14b-3, R14b-4).
Source: rem:stability l.9858-9882; time reversal as in the proof of lem:local (l.9837); design Workers/H/notes/RS5_F6_plan.txt.
* `exit_two`: members `F j` on `[aj j, bj j]` (`a ≤ aj j ≤ 0 ≤ bj j ≤ b`) eventually satisfy the low bounds
  `wq (d+2) m ρ(F j t) ≤ M` (`m = 1, 2, 3`) on all of `[aj j, bj j]`: F6e `exit_fwd` on `[0, bj j]`, and on the time-reversed
  data (`perturbed_reverse`, lane A's `isSmoothRieszSol_rev`) on `[0, -aj j]`; the low norms are invariant under `vflip`.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneD.L4Mol

variable {d : ℕ}

/-- F6f. The exit argument on the two-sided windows `[aj j, bj j]`. -/
theorem exit_two {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) (hcpt : HasCompactSupport f₀)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ∀ m, 1 ≤ m → m ≤ 3 → wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (f t)) + 1 ≤ M)
    (aj bj : ℕ → ℝ) (hab : ∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b)
    (X : ℕ → ℝ → Pos d → Pos d) (F : ℕ → ℝ → Phase d → ℝ)
    (hF : ∀ᶠ j in atTop, IsPerturbedRieszSol s κ (X j) f₀ (aj j) (bj j) (F j))
    (hXs : ∀ j, ∀ t ∈ Icc (aj j) (bj j), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X j t))
    (hXc : ∀ j, ∀ k : ℕ,
      ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ k (X j p.1) p.2) (Icc (aj j) (bj j) ×ˢ univ))
    (hXb : ∀ j, ∀ k : ℕ, ∀ t ∈ Icc (aj j) (bj j), ∀ x, ‖iteratedFDeriv ℝ k (X j t) x‖ ≤ CXf k)
    (hX0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ x, ‖X j t x‖ ≤ ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M := by
  -- forward half on `[0, bj j]`
  have hsubF : ∀ j, Icc 0 (bj j) ⊆ Icc (aj j) (bj j) := fun j => Icc_subset_Icc (hab j).2.1 le_rfl
  have hfwd := exit_fwd hs ha hb hf hcpt hCXf hM0 hM bj (fun j => ⟨(hab j).2.2.1, (hab j).2.2.2⟩) X F
    (hF.mono fun j hj => perturbed_restrict hj (hab j).2.1 le_rfl)
    (fun j t ht => hXs j t (hsubF j ht))
    (fun j k => (hXc j k).mono (prod_mono (hsubF j) subset_rfl))
    (fun j k t ht x => hXb j k t (hsubF j ht) x)
    (fun ε hε => (hX0 ε hε).mono fun j hj t ht x => hj t (hsubF j ht) x)
  -- backward half: the reversed data on `[0, -aj j]`
  have hm : ∀ j, ∀ u ∈ Icc 0 (-aj j), -u ∈ Icc (aj j) (bj j) := fun j u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1, (hab j).2.2.1]⟩
  have hc : Continuous (fun p : ℝ × Pos d => ((-p.1, p.2) : ℝ × Pos d)) :=
    continuous_fst.neg.prodMk continuous_snd
  have hcptR : HasCompactSupport (fun z => f₀ (vflip z)) :=
    hcpt.comp_homeomorph (vflip (d := d)).toHomeomorph
  have hMR : ∀ t ∈ Icc (-b) (-a), ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fun z => f (-t) (vflip z))) + 1 ≤ M := fun t ht m hm1 hm3 => by
    rw [spatialDensity_vflip]
    exact hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ m hm1 hm3
  have hbwd := exit_fwd (f₀ := fun z => f₀ (vflip z)) hs (by linarith) (by linarith) (isSmoothRieszSol_rev hf) hcptR
    hCXf hM0 hMR (fun j => -aj j) (fun j => ⟨by linarith [(hab j).2.1], by linarith [(hab j).1]⟩)
    (fun j t => X j (-t)) (fun j t => F j (-t) ∘ vflip)
    (hF.mono fun j hj => by
      have hR := perturbed_reverse (perturbed_restrict hj le_rfl (hab j).2.2.1)
      rw [neg_zero] at hR
      exact hR)
    (fun j u hu => hXs j _ (hm j u hu))
    (fun j k => (hXc j k).comp hc.continuousOn fun p hp => ⟨hm j p.1 hp.1, mem_univ _⟩)
    (fun j k u hu x => hXb j k _ (hm j u hu) x)
    (fun ε hε => (hX0 ε hε).mono fun j hj u hu x => hj _ (hm j u hu) x)
  filter_upwards [hfwd, hbwd] with j h1 h2 t ht m hm1 hm3
  rcases le_total 0 t with ht0 | ht0
  · exact h1 t ⟨ht0, ht.2⟩ m hm1 hm3
  · have h := h2 (-t) ⟨by linarith, by linarith [ht.1]⟩ m hm1 hm3
    rwa [neg_neg, spatialDensity_comp_vflip] at h

end KineticRiesz.Impl.LaneH.RemStab
