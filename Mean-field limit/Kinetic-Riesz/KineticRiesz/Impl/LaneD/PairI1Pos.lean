module

public import KineticRiesz.Impl.LaneD.PairDensity

/-!
# th:failure (i), I1-pos (Fi4 = L1 + L2 + L6): the export

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (session 14, L6); route PRD-55,
binding notes N1-N6.

* `exists_density` (N3): a finite measure on `Phase d` carried by a compact `K` and bounded by
  `C • volume` is `volume.withDensity (ofReal ρ₀)` with `ρ₀ = K.indicator (min (rnDeriv).toReal C)`:
  measurable, values in `Icc 0 C` everywhere, compact support.
* `map_centralOne_eq`: the law of `centralOne` (the `N = 1` central phase) under the parameter law
  has such a density, from the I1-pos premises only (N4: `Q' = qParam '' kSet`, L3/L4 inverse
  Lipschitz, F2/F3, L5).
* `i1pos`: the I1-pos text (statement byte-identical to Workers/G/probes/SplitIfaces3.lean, the
  FAILURE_SPLIT interface; checked by Workers/D/tools/check_I1pos_bytes.py), via the N-scaling
  identity `map_centralScaled_eq` (L1/L2, N1).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairI1Pos

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.PairDensity
open KineticRiesz.Impl.LaneD.PairInverse KineticRiesz.Impl.LaneD.PairMeas
open KineticRiesz.Impl.LaneD.PairScale
open scoped ENNReal

variable {d : ℕ}

/-- **N3.** Bounded compactly supported density of a measure dominated by `C • volume` and carried
by a compact set. -/
theorem exists_density {ν : Measure (Phase d)} {K : Set (Phase d)} (hK : IsCompact K)
    (hνK : ν Kᶜ = 0) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hν : ν ≤ C • (volume : Measure (Phase d))) :
    ∃ ρ₀ : Phase d → ℝ, Measurable ρ₀ ∧ (∃ M, ∀ z, ρ₀ z ∈ Icc 0 M) ∧ HasCompactSupport ρ₀ ∧
      ν = (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
  have hle : ∀ s, ν s ≤ C * volume s := fun s => by
    have := Measure.le_iff'.1 hν s
    rwa [Measure.smul_apply, smul_eq_mul] at this
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [← measure_add_measure_compl hK.isClosed.measurableSet, hνK, add_zero]
    exact (hle K).trans_lt (ENNReal.mul_lt_top hC.lt_top hK.measure_lt_top)⟩
  have hac : ν ≪ volume := Measure.absolutelyContinuous_of_le_smul hν
  have hr_le : ν.rnDeriv volume ≤ᵐ[volume] fun _ => C :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ => by
        rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
        exact hle s
  have hr0 : ∀ᵐ z ∂(volume : Measure (Phase d)), z ∈ Kᶜ → ν.rnDeriv volume z = 0 := by
    have h1 : ∫⁻ z in Kᶜ, ν.rnDeriv volume z = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, hνK]
    rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _), Filter.EventuallyEq,
      ae_restrict_iff' hK.isClosed.measurableSet.compl] at h1
    exact h1
  refine ⟨K.indicator fun z => min (ν.rnDeriv volume z).toReal C.toReal, ?_,
    ⟨C.toReal, fun z => ?_⟩, ?_, ?_⟩
  · exact (((Measure.measurable_rnDeriv _ _).ennreal_toReal).min measurable_const).indicator
      hK.isClosed.measurableSet
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      exact ⟨le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg, min_le_right _ _⟩
    · rw [indicator_of_notMem hz]
      exact ⟨le_rfl, ENNReal.toReal_nonneg⟩
  · exact HasCompactSupport.intro hK fun z hz => indicator_of_notMem hz _
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hr_le, hr0] with z hz1 hz2
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, min_eq_left (ENNReal.toReal_mono hC hz1),
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top hC hz1)]
    · rw [indicator_of_notMem hz, hz2 hz, ENNReal.ofReal_zero]

/-- The law of the `N = 1` central phase has a bounded compactly supported density (I1-pos premises
only; `∫ = 1` conditions and nonnegativity are not needed for the density). -/
theorem map_centralOne_eq {s : ℝ} (hs : 0 < s) {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {ε : ℝ}
    {Kp Ku : Set ℝ} (hπ : Measurable π) (hϑ : Measurable ϑ) (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) (hπK : ∀ x, π x ≠ 0 → x ∈ Kp)
    (hϑK : ∀ x, ϑ x ≠ 0 → x ∈ Ku) (hM : ∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) (hg : Measurable g)
    (hgM : ∃ M, ∀ x, g x ≤ M) (hε : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 →
      |inner ℝ a (srcS d b)| ≤ 2 * ε) {lam : ℝ} (hlam : 0 < lam) :
    ∃ ρ₀ : Phase d → ℝ, Measurable ρ₀ ∧ (∃ M, ∀ z, ρ₀ z ∈ Icc 0 M) ∧ HasCompactSupport ρ₀ ∧
      (pairParamLaw π ϑ g).map (centralOne d s lam) =
        (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
  obtain ⟨M, hMb⟩ := hM
  obtain ⟨Mg, hMg⟩ := hgM
  obtain ⟨a, b, ha, hb, hab⟩ := PairCompact.exists_Icc_pos hs hε
  have hQ := isCompact_Q (d := d) hs hKp hKu ha hb
  have hcont := continuousOn_centralOne (d := d) (lam := lam) hs hlam hKp hKp0 hKu ha hb
  obtain ⟨L, hL⟩ := central_inverse_lip_Q (d := d) (lam := lam) hs hlam hKp hKp0 hKu ha hb
  have hae := PairLaw.ae_mem_Q hs hπ hϑ hKp0 hπK hϑK hg hε hcap hab
  have hle := pairParamLaw_le (π := π) (ϑ := ϑ) (g := g) (fun x => (hMb x).1) (fun x => (hMb x).2)
    hMg
  have hCt : ENNReal.ofReal M * ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) *
      ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) * ENNReal.ofReal M)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
        ENNReal.ofReal_ne_top))
  obtain ⟨C, hC, hmap⟩ := map_le_of_lip_inverse hQ hcont hL hae hCt hle
  have hK := hQ.image_of_continuousOn hcont
  have hνK : (pairParamLaw π ϑ g).map (centralOne d s lam)
      (centralOne d s lam '' (qParam s '' kSet d Kp Ku a b))ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_centralOne hs hlam hKp hKp0 hKu ha hb hae) hK.isClosed.measurableSet.compl]
    exact measure_mono_null (fun q hq hqQ => hq (mem_image_of_mem _ hqQ)) (ae_iff.1 hae)
  exact exists_density hK hνK hC hmap

/-- **I1-pos** (statement byte-identical to the I1-pos text of Workers/G/probes/SplitIfaces3.lean). -/
theorem i1pos (d : ℕ) (s : ℝ) :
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
          (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
  intro _ hs _ π ϑ g ε Kp Ku hπ hϑ _ _ _ _ hKp hKp0 hKu hπK hϑK hM hg _ hgM _ _ hε hcap lam hlam
  obtain ⟨ρ₀, h1, h2, h3, h4⟩ :=
    map_centralOne_eq hs hπ hϑ hKp hKp0 hKu hπK hϑK hM hg hgM hε hcap hlam
  refine ⟨ρ₀, h1, h2, h3, fun N hN Ψ hΨ => ?_⟩
  rw [← h4]
  exact PairScale.map_centralScaled_eq hs hlam hN (pairParamLaw π ϑ g) Ψ hΨ

end KineticRiesz.Impl.LaneD.PairI1Pos
