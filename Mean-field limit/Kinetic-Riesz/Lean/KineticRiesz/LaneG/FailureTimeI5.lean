module

public import KineticRiesz.LaneG.FailureTimeGen
public import KineticRiesz.LaneG.FailureCentralTriple

/-!
# th:failure, sub-chain (v), node Fv5d: the I5-T assembly (eq:time for `failLaw`, `s > 0`)

Source l.5777-5806 (eq:time, eq:two with `T = 1`) and l.6418-6427 ("The error in eq:time thus tends
to zero"). `failLaw δ s j lam n` is `eqTwoLaw` over the central law with the exact branch maps at
`∓h`, `h = N^{-H}`; the generic eq:time bound `time_bound_eqTwoLaw` (Fv5b) gives
`∫ φ(x_i(1)) ≤ 1/2 + L h √(2 N G)/N` from central support facts (Fv5c), with `L` the Lipschitz
constant of the `C_c^∞` test `φ`.

* `i5T_of_support`: the I5-T interface (text byte-copied from FAILURE_SPLIT.md / SplitIfaces3) for
  `failLaw δ s` from the central support facts at every coupling and level (`0 < s < d`).
  A generic reduction, not a closure by itself.
* `i5T_failLaw_triple`: `d = 1` (triples), UNCONDITIONAL, from `central_support_triple`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

/-- I5-T for `failLaw δ s` (`0 < s < d`) from the central support facts. -/
theorem i5T_of_support {s : ℝ} (hs : 0 < s) (hsd : s < d) {δ : FailData d}
    (hδ : IsFailData d s δ)
    (hsupp : ∀ lam : ℝ, 0 < lam → ∀ j : ℕ, ∃ G : ℕ → ℝ,
      Tendsto (fun n : ℕ => stepH δ.H (grpSize d * n) *
        (Real.sqrt (2 * ((grpSize d * n : ℕ) : ℝ) * G n) / ((grpSize d * n : ℕ) : ℝ))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)),
        NoCollision Z ∧ groupEnergy s (lam / ((grpSize d * n : ℕ) : ℝ)) Z ≤ G n) :
    (fun (d m : ℕ) (s : ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ φ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x, φ x + φ (srcS d x) ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j lam n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j lam n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j lam n) ≤ 1 / 2 + ε)
      d (grpSize d) s (failLaw δ s) := by
  beta_reduce
  intro lam hlam φ hφs hφc hφb hφS ε hε j
  have hsd' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  obtain ⟨G, hrate, hev⟩ := hsupp lam hlam j
  obtain ⟨L, hL⟩ := hφs.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hrate' := hrate.const_mul (L : ℝ)
  rw [mul_zero] at hrate'
  have hm : 0 < grpSize d := by unfold grpSize; split_ifs <;> norm_num
  filter_upwards [hev, eventually_allowed_ne_zero hsd' hδ j, hrate'.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with n hn hpos hsmall hn0
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw hsd' hδ lam (grpSize d * n)
  have := isProbabilityMeasure_centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)
    (hpos (internalLaw δ s lam (grpSize d * n)))
  obtain ⟨h1, h2, h3⟩ := time_bound_eqTwoLaw (N := grpSize d * n) hs hsd' hlam
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.mul_pos hm hn0) _ hn hφb hφS hL
  unfold failLaw failLawGen
  refine ⟨h1, h2, fun i => (h3 i).trans ?_⟩
  unfold stepH at hsmall
  rw [mul_assoc]
  linarith

/-- **Fv5d, `d = 1` (triples), UNCONDITIONAL**: the I5-T interface for `failLaw δ s`. -/
theorem i5T_failLaw_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) :
    (fun (d m : ℕ) (s : ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ φ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x, φ x + φ (srcS d x) ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j lam n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j lam n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j lam n) ≤ 1 / 2 + ε)
      1 (grpSize 1) s (failLaw δ s) :=
  i5T_of_support hs (by simpa using hs1) hδ fun _ hlam j => central_support_triple hs hs1 hδ hlam j

end KineticRiesz.Impl.LaneG.Failure
