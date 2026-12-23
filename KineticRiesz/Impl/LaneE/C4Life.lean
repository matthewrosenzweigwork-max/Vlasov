module

public import KineticRiesz.Impl.LaneE.N6Gen
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneA.LemLocal

/-!
# th:main approximation chain, C4.1 node H1.f (part 1): continuation criterion (source l.5337-5348)

"As long as the support stays in the ball, boundedness of the `C¹` norm ... suffices. ... The local construction of
Section `sec:transport` then applies." For smooth compactly supported probability data `f₀`, uniform-in-`b ≤ T` support,
spatial-density and (above Coulomb) field-gradient bounds of every smooth solution on `[0,b]` give `T < lifespan`.
Route = the proof of X5s.x5s_lifespan_of_lemLocal (staged X5sLife) for a single datum, with its conditional hypothesis
discharged by the sealed `Impl.LaneA.lem_local` (clause 5, κ = 1), via N6Top.n6_top_of_facts. Copied pattern, provenance X5sLife.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

variable {d : ℕ}

theorem lifespan_gt_of_facts {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) {f₀ : Phase d → ℝ}
    (hprob : IsProbDensity f₀) (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hμc : HasCompactSupport f₀) {T R Bρ L : ℝ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ Bρ)
    (hfacts : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L)) :
    ENNReal.ofReal T < smoothLifespanFwd s 1 f₀ := by
  have hsd1 : s + 1 < d := by linarith
  have hsr := X5b.lemRange_of hs0 hsd1
  have h5 := ((Impl.LaneA.lem_local s hsr f₀ hprob (Or.inl ⟨hμs, hμc⟩)).2.2.2 hμc 1).1
  by_contra hL
  have hL' := not_lt.1 hL
  apply h5 (lt_of_le_of_lt hL' ENNReal.ofReal_lt_top)
  obtain ⟨B, hB⟩ := N6Top.n6_top_of_facts hs0 hs hR0 hB0 hμs hμc hfacts
  obtain ⟨R1, hR1⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hR1' : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R1 := fun z hz =>
    mem_closedBall_zero_iff.1 (hR1 (subset_tsupport _ hz))
  obtain ⟨C0, -, hC0⟩ := N6Top.exists_bound_upto hμs hμc 6
  refine ⟨max R R1, max B (N6Top.fieldC d s R1 * C0), fun b hbL f hf t ht => ?_⟩
  have hbT : (b : ℝ) ≤ T := by
    have h1 := lt_of_lt_of_le hbL hL'
    rw [← ENNReal.ofReal_coe_nnreal] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.2).1 h1).le
  rcases (b.2 : (0 : ℝ) ≤ b).lt_or_eq with hb0 | hb0
  · obtain ⟨h1, h2⟩ := hB b hb0 hbT f hf t ht
    exact ⟨h1.trans (closedBall_subset_closedBall (le_max_left _ _)),
      fun i hi x => (h2 i hi x).trans (le_max_left _ _)⟩
  · have ht0 : t = 0 := le_antisymm (ht.2.trans hb0.symm.le) ht.1
    have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
    rw [ht0, hf'.initial]
    refine ⟨(closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hR1' z hz))
      isClosed_closedBall).trans (closedBall_subset_closedBall (le_max_right _ _)),
      fun i hi x => ?_⟩
    exact (N6Top.norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hsd1 i hμs hμc hR1' (hC0 i hi) x).trans
      (le_max_right _ _)

end KineticRiesz.Impl.LaneE.C4
