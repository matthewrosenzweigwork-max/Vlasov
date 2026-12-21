module

public import KineticRiesz.LaneG.FailureTimeI5
public import KineticRiesz.LaneG.FailureCentralPair

/-!
# th:failure, sub-chain (v), node Fv5d (pairs, `d ≥ 2`, `0 < s < d`): I5-T for `failLaw`, CONDITIONAL

Source l.5777-5806 (eq:time, eq:two with `T = 1`), l.6418-6427. The generic reduction
`i5T_of_support` (staged, `LaneG.FailureTimeI5`) applied to the pairs support facts
`central_support_pair_of_I1pos` (Fv5c pairs, conditional).

* `i5T_failLaw_pair_of_I1pos`: CONDITIONAL on `hI1` (I1-pos, byte-identical to the premise of the
  staged `klDiv_failLaw_ge_pair_of_I1pos`) and on `hspec` for every coupling `λ > 0` (the same
  a.e. pair-orbit spec body, under `∀ lam : ℝ, 0 < lam →`, since I5-T quantifies over `λ`; this is the
  conclusion of D's planned export `pairCentral_spec_ae` over its binders `lam`, `hlam`, `N`, `hN`).
  Distinct name; never a provider; not counted until sub-chain (i) closes.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

/-- **Fv5d, pairs, CONDITIONAL** on I1-pos and the a.e. pair-orbit spec (all `λ > 0`, `N ≥ 1`). -/
theorem i5T_failLaw_pair_of_I1pos (δ : FailData d) {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hδ : IsFailData d s δ)
    (hI1 :
  2 ≤ d → 0 < s → s < d →
  ∀ (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) (ε : ℝ) (Kp Ku : Set ℝ),
    Measurable π → Measurable ϑ → (∀ x, 0 ≤ π x) → (∀ x, 0 ≤ ϑ x) →
    (∫ x, π x = 1) → (∫ x, ϑ x = 1) → IsCompact Kp → Kp ⊆ Ioi 0 → IsCompact Ku →
    (∀ x, π x ≠ 0 → x ∈ Kp) → (∀ x, ϑ x ≠ 0 → x ∈ Ku) → (∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) →
    Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 → 0 < ε → 2 * ε < 1 →
    (∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 → |inner ℝ a (srcS d b)| ≤ 2 * ε) →
    ∀ lam : ℝ, 0 < lam →
    ∃ ρ₀ : Phase d → ℝ, Measurable ρ₀ ∧ (∃ M, ∀ z, ρ₀ z ∈ Icc 0 M) ∧ HasCompactSupport ρ₀ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
        (∀ᵐ q ∂(((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))),
          ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
            pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = Ψ q) →
        (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))).map
          (fun q => (((N : ℝ) ^ (1 / s)) • (Ψ q 0).1, (Ψ q 0).2)) =
          (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z))
    (hspec : ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q)) :
    (fun (d m : ℕ) (s : ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ φ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x, φ x + φ (srcS d x) ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j lam n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j lam n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j lam n) ≤ 1 / 2 + ε)
      d (grpSize d) s (failLaw δ s) :=
  i5T_of_support hs hsd hδ fun lam hlam j =>
    central_support_pair_of_I1pos δ hd hs hsd hlam hδ hI1 (hspec lam hlam) j

end KineticRiesz.Impl.LaneG.Failure
