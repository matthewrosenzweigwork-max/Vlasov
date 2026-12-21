module

public import KineticRiesz.Impl.LaneG.FailEntInternalAdm

/-!
# th:failure (iv), node Fiv2 (part d3c-2): internal positions of a pair at scale `N^{-1/s}` (lane F)

Source: sec:jointentropy, l.6434-6437 ("each group has `m-1` relative positions at scale
`N^{-1/s}`") and l.6443-6445 ("within-group diameters are `o(B)`").

CONDITIONAL helpers (never providers, not counted): they take the interface I1-pos (sub-chain (i),
unproved) as the hypothesis `hI1`, byte-identical to `internalGrp_le` (script-checked).
* `internal_ae_small`: almost surely under `internalLaw`, every member of a pair has internal
  position at most `R N^{-1/s}` (mean zero from `pair_antisymm`, the rescaled law of member `0` has
  the compactly supported density `ρ₀` of I1-pos); this is the hypothesis `hε` of
  `centralLaw_grpSep_compl`;
* `internal_ae_small_of_isFailData`: the same with I1-pos's premises discharged from `IsFailData`.

Provenance: the AEMeasurability argument and the pair-data premise discharge are copied from my
staged `internalGrp_le` / `internalGrp_le_of_isFailData`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- CONDITIONAL on I1-pos: internal positions of a pair are `O(N^{-1/s})` almost surely. -/
theorem internal_ae_small (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hlam : 0 < lam)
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
    {ε : ℝ} {Kp Ku : Set ℝ} (hπm : Measurable δ.π) (hϑm : Measurable δ.ϑ) (hπ0 : ∀ x, 0 ≤ δ.π x)
    (hϑ0 : ∀ x, 0 ≤ δ.ϑ x) (hπ1 : ∫ x, δ.π x = 1) (hϑ1 : ∫ x, δ.ϑ x = 1) (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) (hπK : ∀ x, δ.π x ≠ 0 → x ∈ Kp)
    (hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ Ku) (hπϑ : ∃ M, ∀ x, δ.π x ≤ M ∧ δ.ϑ x ≤ M) (hgm : Measurable δ.g)
    (hg0 : ∀ x, 0 ≤ δ.g x) (hgM : ∃ M, ∀ x, δ.g x ≤ M)
    (hg1 : (∫ x, δ.g x ∂((volume : Measure (Pos d)).toSphere)) = 1) (hε : 0 < ε) (hε2 : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → δ.g a ≠ 0 → δ.g b ≠ 0 →
      |inner ℝ a (srcS d b)| ≤ 2 * ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q) →
      ∀ᵐ X ∂(internalLaw δ s lam N), ∀ a, ‖(X a).1‖ ≤ R / (N : ℝ) ^ (1 / s) := by
  obtain ⟨ρ₀, -, -, hρc, hρ⟩ := hI1 hd hs hsd δ.π δ.ϑ δ.g ε Kp Ku hπm hϑm hπ0 hϑ0 hπ1 hϑ1
    hKp hKp0 hKu hπK hϑK hπϑ hgm hg0 hgM hg1 hε hε2 hcap lam hlam
  obtain ⟨R, hR⟩ := hρc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  refine ⟨max R 0, le_max_right _ _, fun N hN hspec => ?_⟩
  have hm := grpSize_two hd
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  set P := pairParamLaw δ.π δ.ϑ δ.g with hPdef
  have hψ : P.map (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) :=
    hρ N hN (pairCentral s lam N) hspec
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- AEMeasurability of the rescaled central phase (else its law would be a Dirac)
  have hψm : AEMeasurable (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) P := by
    by_contra hne
    by_cases hP : P = 0
    · exact hne (hP ▸ aemeasurable_zero_measure)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hP] at hψ
      have h1 := congrArg (fun μ : Measure (Phase d) => μ {Classical.ofNonempty}) hψ
      rw [Measure.dirac_apply_of_mem (mem_singleton _),
        withDensity_absolutelyContinuous _ _ (measure_singleton _)] at h1
      exact one_ne_zero h1
  have hX0m : AEMeasurable (fun q => pairCentral s lam N q 0) P :=
    ((measurable_smulFst L⁻¹).comp_aemeasurable hψm).congr (ae_of_all _ fun q => by
      simp [smulFst, smul_smul, inv_mul_cancel₀ hL.ne'])
  have hanti : ∀ᵐ q ∂P, pairCentral s lam N q 1 = -pairCentral s lam N q 0 := by
    filter_upwards [hspec] with q hq
    obtain ⟨k, -, -, -, -, -, w, hw, hw0⟩ := hq
    obtain ⟨a1, a2⟩ := pair_antisymm hw 0
    rw [hw0] at a1 a2
    exact Prod.ext a1 a2
  have hpcm : AEMeasurable (pairCentral s lam N) P := by
    refine AEMeasurable.congr (f := fun q => ![pairCentral s lam N q 0, -pairCentral s lam N q 0])
      (AEMeasurable.of_eval fun i => ?_) ?_
    · fin_cases i
      · exact hX0m
      · exact hX0m.neg
    · filter_upwards [hanti] with q hq
      funext i
      fin_cases i <;> simp [hq]
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral s lam N q)) P :=
    (measurable_castCfg _).comp_aemeasurable hpcm
  have hint : internalLaw δ s lam N = P.map fun q => castCfg hm.symm (pairCentral s lam N q) := by
    simp only [internalLaw, hd, dite_true, hPdef]
  -- the rescaled central phase lies in `tsupport ρ₀ ⊆ closedBall 0 R`
  have hTc : MeasurableSet (tsupport ρ₀)ᶜ := (isClosed_tsupport _).measurableSet.compl
  have hnull : (P.map (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)))
      (tsupport ρ₀)ᶜ = 0 := by
    rw [hψ, withDensity_apply _ hTc,
      setLIntegral_congr_fun hTc (g := fun _ => (0 : ℝ≥0∞)) (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport hz, ENNReal.ofReal_zero])]
    exact lintegral_zero
  have hsupp : ∀ᵐ q ∂P, (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2) ∈ tsupport ρ₀ := by
    exact (ae_map_iff hψm hTc.of_compl).1
      ((measure_eq_zero_iff_ae_notMem.1 hnull).mono fun z hz => not_not.1 hz)
  have hsmall : ∀ᵐ q ∂P, ∀ b : Fin 2, ‖(pairCentral s lam N q b).1‖ ≤ max R 0 / L := by
    filter_upwards [hsupp, hanti] with q hq ha
    have h0 : ‖(pairCentral s lam N q 0).1‖ ≤ max R 0 / L := by
      have h1 := mem_closedBall_zero_iff.1 (hR hq)
      have h2 : ‖L • (pairCentral s lam N q 0).1‖ ≤ R := (norm_fst_le _).trans h1
      rw [norm_smul, Real.norm_of_nonneg hL.le] at h2
      rw [le_div_iff₀ hL, mul_comm]
      exact h2.trans (le_max_left _ _)
    intro b
    fin_cases b
    · exact h0
    · simp only [Fin.mk_one, Fin.isValue, ha, Prod.fst_neg, norm_neg]; exact h0
  have hSm : MeasurableSet {X : Config d (grpSize d) | ∀ a, ‖(X a).1‖ ≤ max R 0 / L} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le (measurable_pi_apply a).fst.norm measurable_const
  rw [hint]
  refine (ae_map_iff hφm hSm).2 ?_
  filter_upwards [hsmall] with q hq a
  exact hq _

/-- CONDITIONAL on I1-pos: `internal_ae_small` with I1-pos's premises discharged from `IsFailData`. -/
theorem internal_ae_small_of_isFailData (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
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
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q) →
      ∀ᵐ X ∂(internalLaw δ s lam N), ∀ a, ‖(X a).1‖ ≤ R / (N : ℝ) ^ (1 / s) := by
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
  exact internal_ae_small δ hd hs hsd hlam hI1 hπs.continuous.measurable hϑs.continuous.measurable
    hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc (fun x hx => subset_tsupport _ hx)
    (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε hε2
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb))

end KineticRiesz.Impl.LaneG.FailEnt
