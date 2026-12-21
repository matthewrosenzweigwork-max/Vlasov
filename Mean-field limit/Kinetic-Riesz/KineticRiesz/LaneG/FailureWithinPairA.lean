module

public import KineticRiesz.LaneG.FailureWithinPair

/-!
# th:failure, sub-chain (v), node Fv1 (pairs, `d ≥ 2`): the accepted statement (A)

Source l.6382-6387. Wrapper of the staged carrier-`2` core `pair_within_endpoint2`
(LaneG.FailureWithinPair, R174) to the group size `grpSize d` of th:failure, with the central phases
`castCfg _ (pairCentral s lam N (q i))`, `N = grpSize d * n`. Statement (A) was accepted by B
(Workers/B/REVIEW_G_Fv1Pairs_Fv5e.md, a2e008d0, EXCESS 0). Burdens B lists: existence of the
collision-free solution behind `exactFlowAt` comes from lem_perturb's pairs clause inside
`pair_within_endpoint2`; `N^{-1/s} ≤ h` comes from `IsFailData` (`H < 1/s`) inside `pair_endpoint_pos`.

* `pair_within_endpoint_m`: the core at a group size `m` with `2 = m` (proved by `subst`);
* `fv1_pairs_within_endpoint`: statement (A).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG

/-- The carrier-`2` core at any group size `m = 2`, phases given by `pairCentral`. -/
theorem pair_within_endpoint_m {d m : ℕ} (hm : 2 = m) (hd : 2 ≤ d) {s : ℝ}
    (hsr : (0 < s ∧ s < d) ∨ s = 0) {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Cc P : Fin n → Pos d) (q : Fin n → ℝ × Pos d × Pos d × ℝ),
        IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ m n Cc P →
        (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (m * n) k w ∧
          w 0 = pairCentral s lam (m * n) (q i)) →
        ∀ t : ℝ, (t = -stepH δ.H (m * n) ∨ t = stepH δ.H (m * n)) →
        ∀ (i : Fin n) (a b : Fin m), a ≠ b →
          c * stepH δ.H (m * n) ≤
            ‖(exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n)) t
                (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ))
                  (castCfg hm (pairCentral s lam (m * n) (q i)))) 0)
                (finProdFinEquiv (a, i))).1 -
              (exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n)) t
                (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ))
                  (castCfg hm (pairCentral s lam (m * n) (q i)))) 0)
                (finProdFinEquiv (b, i))).1‖ ∧
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n)) t
                (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ))
                  (castCfg hm (pairCentral s lam (m * n) (q i)))) 0)
                (finProdFinEquiv (a, i))).1 -
              (exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n)) t
                (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ))
                  (castCfg hm (pairCentral s lam (m * n) (q i)))) 0)
                (finProdFinEquiv (b, i))).1‖ ≤ C * stepH δ.H (m * n) := by
  subst hm
  obtain ⟨c, C, hc, hev⟩ := pair_within_endpoint2 hd hsr hδ hlam hK hKdom
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [hev] with n hn
  intro Cc P q hall hq t ht i a b hab
  exact hn Cc P (fun i => pairCentral s lam (2 * n) (q i)) hall hq t ht i a b hab

/-- **Fv1 pairs** (statement (A), accepted by B, REVIEW_G_Fv1Pairs_Fv5e.md; text byte-copied from
shared/Fv1Pairs_Fv5e_stmt.lean.txt 9e4609cb by tools/mk_fv1A.py): within-group endpoint distances `≍ h`
for the central configuration of th:failure, `d ≥ 2`, `0 < s < d` or `s = 0`. -/
theorem fv1_pairs_within_endpoint :
  ∀ (d : ℕ) (s : ℝ) (δ : FailData d) (hd : 2 ≤ d), ((0 < s ∧ s < d) ∨ s = 0) → IsFailData d s δ →
  ∀ lam : ℝ, 0 < lam →
  ∀ K : Set (PairParam d), IsCompact K → (∀ k ∈ K, IsPairParamDomain s k) →
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (Cc P : Fin n → Pos d) (q : Fin n → ℝ × Pos d × Pos d × ℝ),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n Cc P →
      (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧
        w 0 = pairCentral s lam (grpSize d * n) (q i)) →
      ∀ t : ℝ, (t = -stepH δ.H (grpSize d * n) ∨ t = stepH δ.H (grpSize d * n)) →
      ∀ (i : Fin n) (a b : Fin (grpSize d)), a ≠ b →
        c * stepH δ.H (grpSize d * n) ≤
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ))
                (castCfg (by simp [grpSize, hd]) (pairCentral s lam (grpSize d * n) (q i)))) 0)
              (finProdFinEquiv (a, i))).1 -
            (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ))
                (castCfg (by simp [grpSize, hd]) (pairCentral s lam (grpSize d * n) (q i)))) 0)
              (finProdFinEquiv (b, i))).1‖ ∧
        ‖(exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ))
                (castCfg (by simp [grpSize, hd]) (pairCentral s lam (grpSize d * n) (q i)))) 0)
              (finProdFinEquiv (a, i))).1 -
            (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ))
                (castCfg (by simp [grpSize, hd]) (pairCentral s lam (grpSize d * n) (q i)))) 0)
              (finProdFinEquiv (b, i))).1‖ ≤ C * stepH δ.H (grpSize d * n) := by
  intro d s δ hd hsr hδ lam hlam K hK hKdom
  exact pair_within_endpoint_m (m := grpSize d) (by simp [grpSize, hd]) hd hsr hδ hlam hK hKdom

end KineticRiesz.Impl.LaneG.Failure
