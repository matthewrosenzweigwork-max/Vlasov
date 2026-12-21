module

public import KineticRiesz.Impl.LaneG.FailEntInternal
public import KineticRiesz.LaneG.FailureDataAdm

/-!
# th:failure (iv), node Fiv2 (part d2c-3): pair group bound from `IsFailData` (lane F)

Discharges the I1-pos premises on the pair data of `internalGrp_le` from the admissibility
predicate `IsFailData` (G's staged `LaneG.FailureDataAdm`, reviewed by B), and bounds the
centre/boost densities. CONDITIONAL on I1-pos (hypothesis `hI1`, byte-identical to SplitIfaces3).

* `exists_bound_rC_rP`: `IsFailData` bounds `x ↦ rC ‖x‖` and `v ↦ rP ‖v‖`;
* `internalGrp_le_of_isFailData`: `internalGrp_le` with its pair-data premises discharged.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

theorem exists_bound_rC_rP {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    ∃ Mc Mp : ℝ, 0 ≤ Mc ∧ 0 ≤ Mp ∧ (∀ x : Pos d, δ.rC ‖x‖ ≤ Mc) ∧ (∀ v : Pos d, δ.rP ‖v‖ ≤ Mp) := by
  obtain ⟨-, -, hCs, hPs, -, hC0, -, hP0, -⟩ := hδ
  have hb : ∀ (f : ℝ → ℝ) (ρ : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Pos d => f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Pos d, f ‖x‖ ≤ M := by
    intro f ρ hf h0
    have hcs : HasCompactSupport (fun x : Pos d => f ‖x‖) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) ρ) fun x hx => h0 x (by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)
    obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hcs
    exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => (le_abs_self _).trans (hC x)⟩
  obtain ⟨Mc, hMc, hc⟩ := hb δ.rC δ.ρC hCs hC0
  obtain ⟨Mp, hMp, hp⟩ := hb δ.rP δ.ρP hPs hP0
  exact ⟨Mc, Mp, hMc, hMp, hc, hp⟩

/-- Fiv2d2c-3 (CONDITIONAL on I1-pos): `internalGrp_le` under `IsFailData`. -/
theorem internalGrp_le_of_isFailData (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ)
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
          (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)) :
    ∃ ρ₀ : Phase d → ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q) →
      ∀ (cp : Measure (Pos d × Pos d)) [IsFiniteMeasure cp] {U : Set (Phase d)}, MeasurableSet U →
        ∀ {c₁ : ℝ}, 0 ≤ c₁ → (∀ A, MeasurableSet A → cp A ≤ ENNReal.ofReal c₁ * volume (A ∩ U)) →
        ∀ A, MeasurableSet A →
          (cp.prod (internalLaw δ s lam N)).map (grpPhase (groupOrbitOf s (lam / N))) A ≤
            ENNReal.ofReal (c₁ * (M * ((N : ℝ) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) *
              volume (A ∩ castCfg (grpSize_two hd) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
                (pmInv ⁻¹' (U ×ˢ (smulFst ((N : ℝ) ^ (1 / s)) ⁻¹' tsupport ρ₀))))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, hϑs, hϑ0, hϑ1, hϑc, ε, hcapd⟩ := hpair hd
  obtain ⟨-, hε, hε2, hgs, hg0, hgU, hg1, -, hcap⟩ := hcapd
  set e := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)
  have hgc : HasCompactSupport δ.g :=
    HasCompactSupport.intro (isCompact_closedBall e ε) fun x hx => by
      by_contra hne
      exact hx (Metric.ball_subset_closedBall (hgU x hne))
  obtain ⟨Cπ, hCπ⟩ := hπs.continuous.bounded_above_of_compact_support hπc
  obtain ⟨Cϑ, hCϑ⟩ := hϑs.continuous.bounded_above_of_compact_support hϑc
  obtain ⟨Cg, hCg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  exact internalGrp_le δ hd hs hsd hlam hI1 hπs.continuous.measurable hϑs.continuous.measurable
    hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc (fun x hx => subset_tsupport _ hx)
    (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε hε2
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb))

end KineticRiesz.Impl.LaneG.FailEnt
