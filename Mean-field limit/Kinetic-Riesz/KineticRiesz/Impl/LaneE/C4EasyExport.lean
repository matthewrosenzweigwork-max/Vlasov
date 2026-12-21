module

public import KineticRiesz.Impl.LaneE.C4Easy
public import KineticRiesz.Impl.LaneE.X5aApprox
public import KineticRiesz.Impl.LaneE.X5sUncond
public import KineticRiesz.Frozen.LaneF.OrbitExcess

/-!
# th:main approximation chain, C4.6 (easy cases `s ≤ d - 2 ∨ q = 0`)

Source l.5284-5292 (route accepted by A, REVIEW_C4_route_and_export.md, condition R1 met by `c4_cut_seq`'s reindexing).
`x5a_approx` gives `(g, u)`; `c4_cut_seq` replaces `u` by the cut and profiled `u'` (same bundle, positive mass and
`BumpForm` for every `j`); `x5_preCutoff` applied to `(g, u')` gives the last clause with `g_j = u'_j`, `a_j = ∫ u'_j`.
The statement is the pr_continuum_approx text (Workers/E/shared/pr_continuum_approx_stmt.lean.txt) with the name
changed and the case hypothesis `hsq` added after `horb`; it is a CONDITIONAL helper for the final case split, never a
closure by itself. `hp` and `horb` are kept verbatim for that split although this case does not use them.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF

/-- C4.6, easy cases: conjunct 4 of pr_continuum when `s ≤ d - 2 ∨ q = 0`. -/
theorem pr_continuum_approx_easy (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4) (hsq : s ≤ (d : ℝ) - 2 ∨ q = 0) :
    ∃ (g : ℕ → Phase d → ℝ) (a : ℕ → ℝ),
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) ∧ HasCompactSupport (g j) ∧
        (∀ α z, g j (phaseRotation q hq α z) = g j z) ∧ (∀ z, 0 ≤ g j z) ∧
        (∀ᵐ z, g j z ≤ f₀ z) ∧ 0 < a j ∧ ∫⁻ z, ENNReal.ofReal (g j z) = ENNReal.ofReal (a j) ∧
        BumpForm q hq (fun z => g j z / a j)) ∧
      Tendsto a atTop (𝓝 1) ∧
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
            ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ (Φj : ℕ → ℝ → Phase d → Phase d)
            (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ)),
            (∀ᶠ j in atTop, IsRieszCharSol s (fun z => g j z / a j) T (Φj j) ∧
              (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => g j z / a j) T Φ' →
                ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φj j t) ∧
              ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
                ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
                ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
                  pushDensity (fun z => g j z / a j) (Φj j) t = densMeas (F t)) ∧
            (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
              Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (fun z => g j z / a j)))
                atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f₀)))) ∧
            ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
              etvDist (pushDensity (fun z => g j z / a j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε := by
  obtain ⟨g, u, hgu⟩ := X5a.x5a_approx hq hf₀
  obtain ⟨u', hgu', hpb⟩ := c4_cut_seq hq hf₀ hsq g u hgu
  obtain ⟨-, hgf, -, -, -, hu', -, hmass, -⟩ := id hgu'
  refine ⟨u', fun j => ∫ z, u' j z, fun j => ⟨(hu' j).1, (hu' j).2.1, (hu' j).2.2.1,
    (hu' j).2.2.2.1, ?_, (hpb j).1, ?_, (hpb j).2⟩, hmass,
    X5s.x5_preCutoff hd hs0 hs hq hf₀ g u' hgu'⟩
  · filter_upwards [hgf] with z hz
    exact hz ▸ (hu' j).2.2.2.2 z
  · exact (ofReal_integral_eq_lintegral_ofReal
      ((hu' j).1.continuous.integrable_of_hasCompactSupport (hu' j).2.1)
      (ae_of_all _ (hu' j).2.2.2.1)).symm

end KineticRiesz.Impl.LaneE.C4
