module

public import KineticRiesz.Impl.LaneG.FailEntAllowed
public import KineticRiesz.LaneG.FailureFcirc
public import KineticRiesz.Impl.LaneG.FailEntInternal

/-!
# th:failure (iv), node Fiv2 (part d4-7): regularity of `f°` and probability of the group laws (pairs)

Source: eq:fixed (`f° = law(C, P + U₋)`), the construction of `Q°_N` (l.6139-6167).

* `failF_pair_isProbDensity`: under `IsFailData` (`2 ≤ d`), `f° = failF δ s` is a continuous,
  compactly supported probability density (G's `failF_pair_regular` is the same statement for the
  fixed bundle `pairBundle`; here for every admissible bundle, via G's generic `fcircDens` lemmas);
* `exists_failF_le`: `f°` is bounded (the `‖f°‖∞` of l.6463);
* `isProbabilityMeasure_cpLaw`, `isProbabilityMeasure_pairParamLaw`,
  `isProbabilityMeasure_internalLaw_pair`: the group data are probability laws (the last one for
  every `N`, with no measurability input: a non-AE-measurable push-forward is a Dirac mass).

The radial profiles `rC, rP` are only constrained on `[0, ∞)` by `IsFailData`; G's
`lintegral_fcircDens` asks for them on all of `ℝ`, so we pass `t ↦ rC |t|` (same `fcircDens`).

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.Deletion
open scoped ENNReal

variable {d : ℕ}

theorem isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [hf1]; exact one_ne_zero)) (ae_of_all _ hf0),
    hf1, ENNReal.ofReal_one]

section Radial

variable (hd : 1 ≤ d)
include hd

private theorem norm_smul_e (t : ℝ) :
    ‖t • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ = |t| := by
  rw [norm_smul, Real.norm_eq_abs]; simp

theorem continuous_rad_abs {q : ℝ → ℝ} (hq : Continuous fun x : Pos d => q ‖x‖) :
    Continuous fun t : ℝ => q |t| := by
  have : (fun t : ℝ => q |t|) = (fun x : Pos d => q ‖x‖) ∘
      fun t : ℝ => t • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) :=
    funext fun t => by simp only [Function.comp_apply, norm_smul_e hd]
  rw [this]
  exact hq.comp (continuous_id.smul continuous_const)

theorem hasCompactSupport_rad_abs {q : ℝ → ℝ} {ρ : ℝ} (h0 : ∀ x : Pos d, ρ ≤ ‖x‖ → q ‖x‖ = 0) :
    HasCompactSupport fun t : ℝ => q |t| :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) ρ) fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    have := h0 (t • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))
    rw [norm_smul_e hd] at this
    exact this ht.le

theorem rad_abs_nonneg {q : ℝ → ℝ} {ρ : ℝ} (hpos : ∀ x : Pos d, ‖x‖ < ρ → 0 < q ‖x‖)
    (h0 : ∀ x : Pos d, ρ ≤ ‖x‖ → q ‖x‖ = 0) (t : ℝ) : 0 ≤ q |t| := by
  have hp := hpos (t • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))
  have hz := h0 (t • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))
  rw [norm_smul_e hd] at hp hz
  rcases lt_or_ge |t| ρ with h | h
  · exact (hp h).le
  · exact (hz h).ge

end Radial

theorem hasCompactSupport_rad_norm {q : ℝ → ℝ} {ρ : ℝ} (h0 : ∀ x : Pos d, ρ ≤ ‖x‖ → q ‖x‖ = 0) :
    HasCompactSupport fun x : Pos d => q ‖x‖ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) ρ) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact h0 x hx.le

/-- `f°` is a continuous, compactly supported probability density for every admissible pair bundle. -/
theorem failF_pair_isProbDensity {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    IsProbDensity (failF δ s) ∧ Continuous (failF δ s) ∧ HasCompactSupport (failF δ s) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨-, -, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, hP1, hpair, -⟩ := hδ
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, -, -, -, -, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, -, hgs, hg0, -, hg1, -, -⟩ := hcapd
  set rC' : ℝ → ℝ := fun t => δ.rC |t| with hrC'
  set rP' : ℝ → ℝ := fun t => δ.rP |t| with hrP'
  have hnC : (fun x : Pos d => rC' ‖x‖) = fun x => δ.rC ‖x‖ := funext fun x => by simp [hrC']
  have hnP : (fun x : Pos d => rP' ‖x‖) = fun x => δ.rP ‖x‖ := funext fun x => by simp [hrP']
  have hF : failF δ s = fcircDens rC' rP' (pairVelDens δ.π δ.g) := by
    rw [failF_of_two_le _ _ hd]; funext z; simp only [fcircDens, hrC', hrP', abs_norm]
  have hCsupp := hasCompactSupport_rad_norm hC0
  have hPsupp := hasCompactSupport_rad_norm hP0
  have hπpos : ∀ r, δ.π r ≠ 0 → 0 < r := fun r hr => hπI (subset_tsupport _ hr)
  have hcont := contDiff_fcircDens hd1 (rC := rC') (rP := rP') (by rw [hnC]; exact hCs)
    (by rw [hnP]; exact hPs) (by rw [hnP]; exact hPsupp) hπs.continuous hπc hπ0 hgs.continuous hg0
  have hcs := hasCompactSupport_fcircDens (rC := rC') (rP := rP') (g := δ.g)
    (by rw [hnC]; exact hCsupp) (by rw [hnP]; exact hPsupp) hπc
  have h1 := lintegral_fcircDens hd1 (continuous_rad_abs hd1 hCs.continuous)
    (continuous_rad_abs hd1 hPs.continuous) (hasCompactSupport_rad_abs hd1 hP0)
    (by rw [hnC]; exact hCsupp) (by rw [hnP]; exact hPsupp)
    (rad_abs_nonneg hd1 hCpos hC0) (rad_abs_nonneg hd1 hPpos hP0)
    (by rw [hnC]; exact hC1) (by rw [hnP]; exact hP1) hπs.continuous hπc hπ0 hπpos hπ1
    hgs.continuous hg0 hg1
  have h0 := fcircDens_nonneg (rad_abs_nonneg hd1 hCpos hC0) (rad_abs_nonneg hd1 hPpos hP0) hπ0 hg0
  rw [hF]
  refine ⟨⟨h0, hcont.continuous.integrable_of_hasCompactSupport hcs, ?_⟩, hcont.continuous, hcs⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    hcont.continuous.aestronglyMeasurable]
  exact (congrArg ENNReal.toReal h1).trans ENNReal.toReal_one

/-- `‖f°‖∞ < ∞` (l.6463). -/
theorem exists_failF_le {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    ∃ M : ℝ, ∀ z, failF δ s z ≤ M := by
  obtain ⟨-, hc, hcs⟩ := failF_pair_isProbDensity hd hδ
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨C, fun z => (le_abs_self _).trans (hC z)⟩

theorem isProbabilityMeasure_cpLaw {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    IsProbabilityMeasure (cpLaw δ j) := by
  have hcp := cpLaw_eq_densLaw hδ j
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, -⟩ := hδ
  obtain ⟨hj1, hj2⟩ := restr_factor j
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  have hZC := integral_ball_pos (d := d) δ.rC (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC)
    (mul_pos (by linarith) hρC) (by nlinarith) hCs.continuous (hnn _ _ hCpos hC0) hCpos
  have hZP := integral_ball_pos (d := d) δ.rP (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP)
    (mul_pos (by linarith) hρP) (by nlinarith) hPs.continuous (hnn _ _ hPpos hP0) hPpos
  have := isProbabilityMeasure_densLaw
    (isProbDens_restrDens δ.rC hCs.continuous (hnn _ _ hCpos hC0) hZC)
  have := isProbabilityMeasure_densLaw
    (isProbDens_restrDens δ.rP hPs.continuous (hnn _ _ hPpos hP0) hZP)
  rw [hcp]
  infer_instance

theorem isProbabilityMeasure_pairParamLaw {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∫ x, π x = 1) (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    IsProbabilityMeasure (pairParamLaw π ϑ g) := by
  have := isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hπ0 hπ1
  have := isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hϑ0 hϑ1
  have hG := isProbabilityMeasure_withDensity_ofReal ((volume : Measure (Pos d)).toSphere)
    (f := fun n => g n) (fun x => hg0 x) hg1
  have hG1 : IsProbabilityMeasure ((((volume : Measure (Pos d)).toSphere).withDensity
      fun n => ENNReal.ofReal (g n)).map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 hG
  have : IsProbabilityMeasure (((((volume : Measure (Pos d)).toSphere).withDensity
      fun n => ENNReal.ofReal (g n)).map Subtype.val).map (srcS d)) :=
    (Measure.isProbabilityMeasure_map_iff (srcS d).continuous.measurable.aemeasurable).2 hG1
  unfold pairParamLaw
  infer_instance

/-- The pair internal law is a probability law for every `N` (no measurability input). -/
theorem isProbabilityMeasure_internalLaw_pair {s lam : ℝ} {δ : FailData d} (hd : 2 ≤ d)
    (hδ : IsFailData d s δ) (N : ℕ) : IsProbabilityMeasure (internalLaw δ s lam N) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -, -⟩ := hcapd
  have hP := isProbabilityMeasure_pairParamLaw hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  simp only [internalLaw, hd, dite_true]
  by_cases hm : AEMeasurable (fun q => castCfg (by simp [grpSize, hd]) (pairCentral s lam N q) :
      ℝ × Pos d × Pos d × ℝ → Config d (grpSize d)) (pairParamLaw δ.π δ.ϑ δ.g)
  · exact (Measure.isProbabilityMeasure_map_iff hm).2 hP
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero _)]
    infer_instance

end KineticRiesz.Impl.LaneG.FailEnt
